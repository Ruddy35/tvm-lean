#!/usr/bin/env python3
"""contract-map: the behaviour map of a contract from its bytecode, with a theorem that it is complete.

    contract-map <code> [--data SHAPE.lean] [--abi FILE.abi.json] [--name N] [--out DIR] [--only KINDS]
                 [--cut N] [--max-steps N] [--step-heartbeats N] [--max-paths N] [--timeout S]
                 [--wrap CMD] [--progress] [--no-check] [--check N --state BOC... [--message BOC...]]
    contract-map --report MAP.json [--abi FILE.abi.json] [--name N] [--out DIR]

`<code>`: the code as a BOC, a file or any source of `tools/boc2lean` (as `tools/contract-check`). No
invariant is needed. For each kind of run (an external message, an internal message, tick-tock; global version
from 4 and below) the command `contract_map` (TvmLean/Proofs/Check/Map.lean) runs the code from every state
the compute phase may start it from and collects every path to its end: the inductive predicate
`<kind>.Path`, a constructor per path (its variables, its conditions, the exit code, the data `c4` and the
actions `c5` it commits), and the theorem `<kind>.complete`, checked by the kernel: whatever a run commits is an
instance of one. `complete` (all kinds; not with `--only`): every committed run of the compute phase of a
transaction (`Tx.Ran`) is. A loop is a predicate that refers to itself, the state of its head the arguments. A
place the exploration does not go on from is a path of its own, `unmapped`: "the run commits what it commits
from this state"; the page says where. Conditions on the gas are not kept: a path that commits had enough.

`--data`: what is known of the data, as an invariant file of contract-check: a predicate on `Option Cell`
(`-- contract-check: invariant P`, `params`, `hints`); the map is then of the runs from such data. Without it the
data is any ordinary cell, and its words are the bits the code reads.

Writes into `--out` (default `<name>-map`): `<name>.lean` (the module), `<name>.json` (the map for tools: each
condition and outcome in words and as its Lean term, `raw`), `<name>.md` (the page for people,
tools/contract-map/report.py: a row per path, the flags: actions or data changed with no condition on the sender
or a signature, ACCEPT before any, send modes 128 and 32, SETCODE, failures after ACCEPT: heuristics on the words,
not proofs), `<name>.log`. `--abi` (a Tolk `.abi.json`) only renames fields and opcodes in the words.

`--check N`: N concrete runs of the model for each kind of message, from the data `--state` (BOCs, any source of
`tools/boc2lean`, or `bits:0101...`), against the map (`#contract_map_check`, TvmLean/Proofs/Check/MapCheck.lean): random
messages with the opcodes the map compares, sent by strangers and by the addresses of the data, or the external
messages `--message`, as they are and changed a little. Every run that commits must be on exactly one path, with its
exit code, data and actions.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import signal
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
sys.path.insert(0, str(REPO / "tools" / "contract-check"))
sys.path.insert(0, str(HERE))
import contract_check as cc  # noqa: E402
import report  # noqa: E402

# the kinds of runs: the namespace, the inputs, whether external, the condition on the global version
KINDS = [
    ("ext", "msg", "true", "4 ≤ gv", "an external message, global version from 4"),
    ("extOld", "msg", "true", "gv < 4", "an external message, global version below 4"),
    ("int", "msg", "false", "4 ≤ gv", "an internal message, global version from 4"),
    ("intOld", "msg", "false", "gv < 4", "an internal message, global version below 4"),
    ("tt", "tt", "", "4 ≤ gv", "tick-tock, global version from 4"),
    ("ttOld", "tt", "", "gv < 4", "tick-tock, global version below 4"),
]


def bits_boc(bits: str) -> bytes:
    """The BOC of one ordinary cell with the bits `bits` and no reference."""
    n = len(bits)
    padded = bits if n % 8 == 0 else bits + "1" + "0" * (7 - n % 8)
    cell = bytes([0, n // 8 * 2 + (n % 8 != 0)]) + bytes(int(padded[i:i + 8], 2) for i in range(0, len(padded), 8))
    return bytes.fromhex("b5ee9c72") + bytes([1, 1, 1, 1, 0, len(cell), 0]) + cell


def boc_hex(source: str) -> str:
    if source.startswith("bits:"):
        return bits_boc(source[5:]).hex()
    if not re.match(r"^(list|file|b64|hex):", source):
        source = "file:" + source
    return bytes(cc.boc2lean.load_source(source)).hex()


ANY_DATA = "fun data => ∃ c : Cell, data = some c ∧ c.special = false"


def generate(args, json_path: Path) -> tuple[str, str]:
    ns = f"TvmLean.Contracts.Mapped.{args.name}"
    lit, source, _ = cc.cell_literal(args.code, "code", "code")
    imports, body, d = [], "", {}
    if args.data:
        imports, body, d = cc.parse_inv(Path(args.data).read_text())
    params = d.get("params", "")
    pn = cc.binder_names(params)
    if "code" in pn:
        raise SystemExit("contract-map: a parameter may not be named `code`")
    P = d.get("invariant", ANY_DATA)
    hints = d.get("hints", "")
    header = ["import TvmLean.Boc", "import TvmLean.Proofs.Contracts.CellLiteral", "import TvmLean.Proofs.Check.MapReport"]
    header += [i for i in imports if i not in header]
    out = ["\n".join(header) + "\n",
           f"/-!\n# {args.name}: the behaviour map\n\nGenerated by `tools/contract-map` from `{source}`; do not edit, run again.\n-/\n",
           f"namespace {ns}\n\nopen TvmLean\n", lit]
    if body:
        out.append(f"/-! ## The data (`{Path(args.data).name}`) -/\n\n{body}")
    out += [f"/-- What is known of the data at the start of a run. -/\ndef DataShape {params} (data : Option Cell) : Prop :=\n  ({P}) data\n",
            f"end {ns}\n", f"set_option Elab.async false in\nfast_twin {ns}.code\n",
            f"namespace {ns}\n\nopen TvmLean TvmLean.Tx TvmLean.Check\n\nset_option vm.fastFacts true\n"]
    only = set(args.only.split(",")) if args.only else None
    opts = ["maxHeartbeats 0", "maxRecDepth 100000"]
    opts += ["check.progress true"] if args.progress else []
    opts += ["check.debug true"] if args.debug else []
    for v, o in [(args.max_steps, "check.maxSteps"), (args.step_heartbeats, "check.stepHeartbeats"), (args.cut, "check.cut"),
                 (args.max_paths, "map.maxPaths")]:
        if v is not None:
            opts.append(f"{o} {v}")
    opt = "\n".join(f"set_option {o} in" for o in opts)
    pa = "".join(" " + p for p in pn)
    for k, form, ext, gv, desc in KINDS:
        if only and k not in only:
            continue
        if form == "msg":
            inp, stack, keep = ("(bal val : Int) (msg : Cell) (body : Slice) (_hmsg : msg.special = false)",
                                f"(computePhaseStack bal val msg body {ext})", "bal val msg body data c7 gv")
        else:
            inp, stack, keep = "(bal addr tock : Int)", "(tickTockStack bal addr tock)", "bal addr tock data c7 gv"
        out.append(f"""-- the runs of {desc}
{opt}
contract_map {k} [DataShape{", " + hints if hints else ""}] keeping{pa} {keep} :=
  fun {params} {inp}
      (data : Option Cell) (hP : DataShape{pa} data) (c7 : Value) (gl gm gc : Int) (gv : Nat) (hgv : {gv})
      (libs : Array Cell) (mdd : Nat) (mll : Option Nat) (lc : Array (Array UInt8)) (fuel : Nat) =>
    VmState.runWith execInstr fuel
      (start code (data.getD Cell.empty) {stack} c7 gl gm gc gv libs mdd mll lc)
""")
    if not only:
        m, t = "bal val msg body data c7 gv exit c4 c5", "bal addr tock data c7 gv exit c4 c5"
        out.append(f"""/-- **Completeness of the map.** Every committed run of the compute phase of a transaction from data as given
is on a path of the map of its kind, for the balance, the message, `c7`, the version and the exit code of the run. -/
theorem complete {params} : ∀ data c4 c5, DataShape{pa} data → Ran code data c4 c5 →
    ∃ (c7 : Value) (gv : Nat) (exit : Int),
      (∃ bal val msg body,
        (4 ≤ gv ∧ (ext.Path{pa} {m} ∨ int.Path{pa} {m})) ∨
        (gv < 4 ∧ (extOld.Path{pa} {m} ∨ intOld.Path{pa} {m}))) ∨
      ∃ bal addr tock,
        (4 ≤ gv ∧ tt.Path{pa} {t}) ∨ (gv < 4 ∧ ttOld.Path{pa} {t}) :=
  ran_on_map (C := code) (P := DataShape{pa}) (by rfl) (ext.complete{pa}) (extOld.complete{pa}) (int.complete{pa})
    (intOld.complete{pa}) (tt.complete{pa}) (ttOld.complete{pa})

#print axioms complete
""")
    out.append(f"end {ns}\n\nset_option maxHeartbeats 0 in\n#contract_map_json {json.dumps(str(json_path))}\n")
    if args.check:
        spec = {"n": args.check, "seed": args.seed, "data": [boc_hex(x) for x in args.state],
                "messages": [boc_hex(x) for x in args.message], "now": args.now}
        out[0] = out[0].rstrip("\n") + "\nimport TvmLean.Proofs.Check.MapCheck\n"
        out.append(f"set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n#contract_map_check {ns}.code {json.dumps(json.dumps(spec))}\n")
    return "\n".join(out), ns


def errors_of(log: str) -> list[str]:
    out, cur = [], None
    for line in log.splitlines():
        if line.startswith("[check] "):
            continue
        m = re.match(r"^\S+\.lean:(\d+):\d+: (error|warning|info)(?:\([^)]*\))?:? ?(.*)$", line)
        if m:
            cur = [m.group(3)] if m.group(2) == "error" else None
            if cur is not None:
                out.append(cur)
        elif cur is not None and len(cur) < 12:
            cur.append(line)
    return ["\n".join(e) for e in out]


def write_page(args, j, md: Path, source: str) -> list:
    j, fields = report.name_fields(j)
    if args.abi:
        j, fields = report.rename(j, fields, json.loads(Path(args.abi).read_text()))
    text, flags = report.markdown(j, args.name, source, fields)
    md.write_text(text)
    return flags


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("code", nargs="?", help="the code: a BOC file, or a tools/boc2lean source (list:..., b64:..., hex:...)")
    ap.add_argument("--data", help="what is known of the data (as contract-check's Inv.lean); default: any ordinary cell")
    ap.add_argument("--abi", help="a Tolk .abi.json: names of fields and messages for the page")
    ap.add_argument("--name", default="Contract", help="the contract's name (namespace TvmLean.Contracts.Mapped.<name>)")
    ap.add_argument("--out", help="the directory to write into (default <name>-map)")
    ap.add_argument("--only", help="only these kinds (comma-separated: %s): no theorem over all" % ", ".join(k[0] for k in KINDS))
    ap.add_argument("--cut", type=int, help="cut the paths every N steps into nodes (`check.cut`)")
    ap.add_argument("--max-steps", type=int, help="at most this many steps of each kind: the paths not ended then are unmapped")
    ap.add_argument("--step-heartbeats", type=int, help="the heartbeats (thousands) one step may take; a longer one is unmapped")
    ap.add_argument("--max-paths", type=int, help="the most paths the nodes are unfolded into (`map.maxPaths`)")
    ap.add_argument("--timeout", type=int, help="stop after this many seconds")
    ap.add_argument("--wrap", default=os.environ.get("CONTRACT_CHECK_WRAP", ""), help="a command the check runs under")
    ap.add_argument("--progress", action="store_true", help="each step in the log as it goes")
    ap.add_argument("--debug", action="store_true", help="why a step fails, in the log")
    ap.add_argument("--no-check", action="store_true", help="only generate the module")
    ap.add_argument("--check", type=int, metavar="N", help="N concrete runs of each kind of message against the map")
    ap.add_argument("--state", action="append", default=[], metavar="BOC", help="data to run from, for --check (again for more)")
    ap.add_argument("--message", action="append", default=[], metavar="BOC", help="an external message, for --check (again for more)")
    ap.add_argument("--now", action="append", default=[], type=int, help="a time to run at, for --check (again for more)")
    ap.add_argument("--seed", type=int, default=1, help="of the random runs of --check")
    ap.add_argument("--report", metavar="MAP.json", help="only the page, from the JSON of an earlier run")
    args = ap.parse_args()
    out = Path(args.out or f"{args.name}-map").resolve()
    out.mkdir(parents=True, exist_ok=True)
    js, md, log = out / f"{args.name}.json", out / f"{args.name}.md", out / f"{args.name}.log"
    if args.report:
        flags = write_page(args, json.loads(Path(args.report).read_text()), md, args.code or "")
        print(f"{md} ({len(flags)} flags)")
        return
    if not args.code:
        ap.error("the code is needed (or --report)")
    if args.check and not args.state:
        ap.error("--check needs --state: the data to run from")
    text, _ = generate(args, js)
    lean = out / f"{args.name}.lean"
    lean.write_text(text)
    if args.no_check:
        print(f"contract-map: the module: {lean}")
        return
    env = dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS", "2")
    js.unlink(missing_ok=True)
    cmd = (args.wrap.split() if args.wrap else []) + ["lake", "env", "lean", "--tstack=65536", str(lean)]
    t0 = time.time()
    # (appended: the progress lines are written to the standard error by themselves)
    log.write_text("")
    with open(log, "a") as f:
        proc = subprocess.Popen(cmd, cwd=REPO, env=env, stdout=f, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            proc.wait(timeout=args.timeout)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
            print(f"NOT MAPPED ({time.time() - t0:.0f} s): stopped after {args.timeout} s (log: {log})")
            sys.exit(1)
    dt = time.time() - t0
    output = log.read_text(errors="replace")
    errs = errors_of(output)
    if errs or proc.returncode != 0 or not js.exists():
        print(f"NOT MAPPED ({dt:.0f} s) (log: {log})\n\n" + "\n\n".join(e[:2000] for e in errs or [output[-2000:]]))
        sys.exit(1)
    j = json.loads(js.read_text())
    std = {"propext", "Classical.choice", "Quot.sound"}
    axs = set(a for m in j["maps"] for a in m["axioms"])
    ax = re.search(r"'\S*\.complete' depends on axioms: \[(.*?)\]", output, re.S)
    if ax:
        axs |= {a.strip() for a in ax.group(1).split(",")}
    if axs - std:
        print(f"NOT MAPPED ({dt:.0f} s): axioms {sorted(axs - std)}")
        sys.exit(1)
    flags = write_page(args, j, md, args.code)
    n = sum(1 for m in j["maps"] for p in m["paths"] if p["kind"] != "fail")
    holes = [p for m in j["maps"] for p in m["paths"] + [q for l in m["loops"] for q in l["paths"]] if p["kind"] == "unmapped"]
    word = "MAPPED" if not holes else "MAPPED but for %d place(s)" % len(holes)
    thm = "every kind of run" if not args.only else f"only {args.only}"
    print(f"{word} ({dt:.0f} s): {n} paths that commit, {len(flags)} flags; the theorem of completeness: {thm}, axioms: "
          f"{', '.join(sorted(axs))}\n  {md}\n  {js}")
    for line in re.findall(r"^\w+: \d+ runs, .*$", re.sub(r"\n +", " ", output), re.M):
        print("  against the model: " + line)
    for p in holes:
        print(f"  not mapped: {p['constructor'].split('.')[-2]}.{p['constructor'].split('.')[-1]}: {p['why'][:300]}")


if __name__ == "__main__":
    main()
