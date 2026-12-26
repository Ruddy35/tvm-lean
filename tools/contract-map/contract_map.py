#!/usr/bin/env python3
"""contract-map: the behaviour map of a contract from its bytecode, with a theorem that it is complete.

    contract-map <code> [--lang en,ru] [--data SHAPE.lean] [--abi FILE.abi.json] [--name N] [--out DIR] [--only KINDS]
                 [--cut N] [--max-steps N] [--step-heartbeats N] [--max-paths N] [--seconds S] [--timeout S] [--wrap CMD]
                 [--progress] [--no-check] [--check N --state BOC... [--message BOC...] [--body BOC...]
                 [--address BOC...]] [--runs N] [--again]
    contract-map --report MAP.json [--lang en,ru] [--abi FILE.abi.json] [--name N] [--out DIR]

`<code>`: the code as a BOC, a file or any source of `tools/boc2lean` (as `tools/contract-check`). No
invariant is needed. For each kind of run (an external message, an internal message, tick-tock; global version
from 4 and below) the command `contract_map` (TvmLean/Proofs/Check/Map.lean) runs the code from every state
the compute phase may start it from and collects every path to its end: the inductive predicate
`<kind>.Path`, a constructor per path (its variables, its conditions, the exit code, the data `c4` and the
actions `c5` it commits), and the theorem `<kind>.complete`, checked by the kernel: whatever a run commits is an
instance of one. The inputs of a map are the fields of the environment of the run (`Tx.Env`: the message and its header, the
value, the balance, the time, ...). `complete` (all kinds; not with `--only`): every committed run of the compute phase in an
environment (`Tx.RanIn`) is on the map; `Complete.emulate` (TvmLean/Proofs/Check/MapTx.lean): every transaction is. A loop is a predicate that refers to itself, the state of its head the arguments. A
place the exploration does not go on from is a path of its own, `unmapped`: "the run commits what it commits
from this state"; the page says where. `--seconds S` ends the exploration after S seconds in this way (by default three fifths of
`--timeout`): the map of a part, with its theorem. Conditions on the gas are not kept: a path that commits had enough.

`--data`: what is known of the data, as an invariant file of contract-check: a predicate on `Option Cell`
(`-- contract-check: invariant P`, `params`, `hints`); the map is then of the runs from such data. Without it the
data is any ordinary cell, its fields those the code reads.

Writes into `--out` (default `<name>-map`): `<name>.lean` (the module, kept as `<name>.olean`), `<name>.json` (the
map for tools: each condition and outcome as a tree and as its Lean term, TvmLean/Proofs/Check/MapReport.lean),
`<name>.md` (the page for people, tools/contract-map/report.py and words.py, in the languages of `--lang`: the first
as `<name>.md`, the others as `<name>.ru.md`), `<name>.log`. `--abi` (a Tolk `.abi.json`) only names fields and
opcodes in the words. `--again`: the JSON, the checks and the page out of the olean of an earlier run.

`--check N`: N concrete runs of the model for each kind of message, from the data `--state` (BOCs, any source of
`tools/boc2lean`, or `bits:0101...`), against the map (`#contract_map_check`, TvmLean/Proofs/Check/MapCheck.lean): random
messages with the opcodes the map compares, or the bodies `--body`, sent by strangers, by the addresses of the data and by
`--address`, or the external messages `--message`, as they are and changed a little. Every run that commits must be on exactly one path, with its
exit code, data and actions. `--runs N`: N runs for each path, messages and data built out of the conditions of the path
(cases.py: the equations solved, signatures made), and which paths they took: the page says of each path whether a run
takes it.
"""
from __future__ import annotations

import argparse
import contextlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
sys.path.insert(0, str(REPO / "tools" / "contract-check"))
sys.path.insert(0, str(HERE))
import cases  # noqa: E402
import contract_check as cc  # noqa: E402
import report  # noqa: E402

# the kinds of runs: the namespace, the kind of the environment, whether external, the condition on the global version
KINDS = [
    ("ext", "external", "true", "4 ≤ gv", "an external message, global version from 4"),
    ("extOld", "external", "true", "gv < 4", "an external message, global version below 4"),
    ("int", "internal", "false", "4 ≤ gv", "an internal message, global version from 4"),
    ("intOld", "internal", "false", "gv < 4", "an internal message, global version below 4"),
    ("tt", "tick", "", "4 ≤ gv", "tick-tock, global version from 4"),
    ("ttOld", "tick", "", "gv < 4", "tick-tock, global version below 4"),
]


# the fields of the environment of a run (`Tx.Env`, TvmLean/Proofs/Tx/Env.lean), the inputs of a map: the names, their types,
# where the environment has them; the terms of the message's header and of the environment of a kind over them
FIELDS = """(msg : Cell) (ihrDisabled bounce bounced : Bool) (src dest : BitString) (valueHdr : Nat) (extraHdr : Option Cell)
      (canonicalHdr : Bool) (extraFlags fwdFee createdLt createdAt : Nat) (extraFlagsCanonical : Bool) (init : Option Cell) (body : Slice)
      (value : Nat) (valueExtra : Option Cell) (balance : Nat) (balanceExtra : Option Cell) (now blockLt lt : Nat) (addr : BitString)
      (myAddr myAddrExact configRoot : Cell) (prevBlocks : Value) (storageFees duePayment gv : Nat)"""
INFO = """⟨ihrDisabled, bounce, bounced, src, dest, ⟨valueHdr, extraHdr, canonicalHdr⟩, extraFlags, fwdFee, createdLt, createdAt,
      extraFlagsCanonical⟩"""
IN_INFO = {"valueHdr": "value.grams", "extraHdr": "value.extra", "canonicalHdr": "value.gramsCanonical"}
OF_INFO = "ihrDisabled bounce bounced src dest valueHdr extraHdr canonicalHdr extraFlags fwdFee createdLt createdAt extraFlagsCanonical".split()


def names(binders: str) -> list[str]:
    """The names bound by `(a b : T) (c : U)`."""
    return [n for g in re.findall(r"\(([^:()]*):", binders) for n in g.split()]


def env_term(kind: str) -> str:
    return f"""⟨.{kind}, msg, {INFO}, init, body, value, valueExtra, balance, balanceExtra, now, blockLt, lt, addr,
      myAddr, myAddrExact, configRoot, prevBlocks, storageFees, duePayment, gv⟩"""


def of_env(kind: str) -> str:
    """The inputs of the map `kind` in the environment `e`."""
    fs = ["e." + ("info." if n in OF_INFO else "") + IN_INFO.get(n, n) for n in names(FIELDS)]
    return " ".join(fs) + (" (if e.kind = .tock then -1 else 0)" if kind.startswith("tt") else "")


def on_env(k: str, kind: str, pa: str) -> str:
    """The proof that the map `k` over the fields is one over the environment (`RunsMap`)."""
    fs, rest = " ".join(names(FIELDS)), "libs mdd mll lc fuel"
    head = f"  rintro {env_term('_').replace('._', 'kind')} hk hwf hgv data hP params hpar gl gm gc {rest}\n"
    if kind == "tick":
        return head + f"""  rcases hk with hk | hk <;> cases hk
  · exact {k}.complete{pa} {fs} 0 data hP params hpar hgv gl gm gc {rest}
  · exact {k}.complete{pa} {fs} (-1) data hP params (hpar.tick rfl) hgv gl gm gc {rest}
"""
    return head + f"""  cases hk
  obtain ⟨hmsg, hhdr⟩ := hwf.{kind} rfl
  exact {k}.complete{pa} {fs} hmsg hhdr data hP params hpar hgv gl gm gc {rest}
"""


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


# the stack of the threads of Lean, KB (address space, used as needed): the proof of a map of hundreds of steps is deep
STACK = 1048576

ANY_DATA = "fun data => ∃ c : Cell, data = some c ∧ c.special = false"


def generate(args, json_path: Path) -> tuple[str, str]:
    """The module of the maps, and the one that reads them out of it: the JSON, the concrete runs."""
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
    # (the kernel on each node as it is made: the exploration goes on without one it refuses)
    opts = ["maxHeartbeats 0", "maxRecDepth 100000", "Elab.async false"]
    opts += ["check.progress true"] if args.progress else []
    opts += ["check.debug true"] if args.debug else []
    for v, o in [(args.max_steps, "check.maxSteps"), (args.step_heartbeats, "check.stepHeartbeats"), (args.cut, "check.cut"),
                 (args.max_paths, "map.maxPaths")]:
        if v is not None:
            opts.append(f"{o} {v}")
    pa = "".join(" " + p for p in pn)
    # the time to explore in: what `--timeout` leaves besides what is done with the map found
    seconds = args.seconds or (args.timeout and max(1, args.timeout * 3 // 5))
    kinds = [k for k in KINDS if not only or k[0] in only]
    for i, (k, kind, ext, gv, desc) in enumerate(kinds):
        env = env_term(kind)
        opt = "\n".join(f"set_option {o} in" for o in opts + ([f"map.seconds {seconds}", "map.share %d" % max(
            1, sum(x[1] != "tick" for x in kinds[i:]))] if seconds else []))
        if kind == "tick":
            stack = "(tickTockStack (Int.ofNat balance) (bitsToIntSignedTwos addr) tock)"
            more, known = "(tock : Int)", ""
        else:
            stack = f"(computePhaseStack (Int.ofNat balance) (Int.ofNat value) msg body {ext})"
            more = ""
            known = f"\n      (_hmsg : msg.special = false) (_hhdr : {'ExtHeader' if ext == 'true' else 'IntHeader'} msg {INFO})"
        fields = " ".join(names(FIELDS))
        out.append(f"""-- the runs of {desc}
{opt}
contract_map {k} [DataShape{", " + hints if hints else ""}] keeping{pa} {fields}{" tock" if more else ""} data params :=
  fun {params} {FIELDS} {more}{known}
      (data : Option Cell) (hP : DataShape{pa} data) (params : Array Value) (_hpar : Env.Params {env} code params)
      (hgv : {gv}) (gl gm gc : Int) (libs : Array Cell) (mdd : Nat) (mll : Option Nat) (lc : Array (Array UInt8)) (fuel : Nat) =>
    VmState.runWith execInstr fuel
      (start code (data.getD Cell.empty) {stack} (.tuple params) gl gm gc gv libs mdd mll lc)

/-- The runs of {desc}, by the fields of the environment. -/
def {k}.On {params} : MapOf := fun e data params => {k}.Path{pa} {of_env(k)} data params

theorem {k}.onEnv {params} : RunsMap code (DataShape{pa}) {'IsTickTock' if kind == "tick" else f"(· = .{kind})"} ({gv.replace("gv", "·")}) ({k}.On{pa}) := by
{on_env(k, kind, pa)}
""")
    if not only:
        out.append(f"""/-- The map: the six kinds of runs as one predicate of the environment, the data before, the parameters `c7[0]`, the exit
code, the data and the action list committed. -/
def Map {params} : MapOf := OnMap (ext.On{pa}) (extOld.On{pa}) (int.On{pa}) (intOld.On{pa}) (tt.On{pa}) (ttOld.On{pa})

/-- **Completeness of the map.** Every committed run of the compute phase in an environment (`RanIn`: the message, its sender,
its value, the balance, the time, ... of the transaction), from data as given, is on a path of the map. For whole transactions:
`Complete.emulate`, `Complete.tickTock`. -/
theorem complete {params} : Complete code (DataShape{pa}) (Map{pa}) :=
  ran_on_map (by rfl) (ext.onEnv{pa}) (extOld.onEnv{pa}) (int.onEnv{pa}) (intOld.onEnv{pa}) (tt.onEnv{pa}) (ttOld.onEnv{pa})

#print axioms complete
""")
    out.append(f"end {ns}\n")
    rep = ["import TvmLean.Proofs.Check.MapReport", f"import {json_path.stem}\n",
           f"set_option maxHeartbeats 0 in\n#contract_map_json {json.dumps(str(json_path))}\n"]
    if args.check:
        spec = {"n": args.check, "seed": args.seed, "data": [boc_hex(x) for x in args.state],
                "messages": [boc_hex(x) for x in args.message], "now": args.now,
                "bodies": [boc_hex(x) for x in args.body], "addresses": [boc_hex(x) for x in args.address]}
        rep[0] += "\nimport TvmLean.Proofs.Check.MapCheck"
        rep.append(f"set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n#contract_map_check {ns}.code {json.dumps(json.dumps(spec))}\n")
    return "\n".join(out), "\n".join(rep)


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


def runs_of_paths(args, j: dict, out: Path, wrap: list, env: dict, log: Path) -> None:
    """Runs of the model built out of the conditions of the paths (cases.py) against the map: `<name>.runs.json`."""
    made, res = out / f"{args.name}.cases.json", out / f"{args.name}.runs.json"
    res.unlink(missing_ok=True)
    kinds = {}
    for m in j["maps"]:
        k = m["namespace"].split(".")[-1]
        if k in ("ext", "int"):
            kinds[k] = cases.cases(m, k == "ext", args.runs)
    made.write_text(json.dumps(kinds))
    src = out / f"{args.name}.try.lean"
    src.write_text(f"import TvmLean.Proofs.Check.MapCheck\nimport {args.name}\n\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n"
                   f"#contract_map_try TvmLean.Contracts.Mapped.{args.name}.code {json.dumps(str(made))} {json.dumps(str(res))}\n")
    with open(log, "a") as f:
        subprocess.run(wrap + ["lake", "env", "sh", "-c", f'LEAN_PATH="$LEAN_PATH:{out}" exec lean --tstack={STACK} "{src}"'], cwd=REPO, env=env,
                       stdout=f, stderr=subprocess.STDOUT)


def write_page(args, js: Path, md: Path, source: str) -> list:
    """The page in each of the languages (the first as `<name>.md`, the others `<name>.<language>.md`); the flags."""
    abi = json.loads(Path(args.abi).read_text()) if args.abi else None
    runs = js.with_name(js.stem + ".runs.json")
    runs = json.loads(runs.read_text()) if runs.exists() else None
    flags = []
    for i, lang in enumerate(args.lang.split(",")):
        text, flags = report.markdown(json.loads(js.read_text()), args.name, source, lang, abi, args.data and Path(args.data).name, runs)
        (md if i == 0 else md.with_suffix(f".{lang}.md")).write_text(text)
    return flags


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("code", nargs="?", help="the code: a BOC file, or a tools/boc2lean source (list:..., b64:..., hex:...)")
    ap.add_argument("--data", help="what is known of the data (as contract-check's Inv.lean); default: any ordinary cell")
    ap.add_argument("--abi", help="a Tolk .abi.json: names of fields and messages for the page")
    ap.add_argument("--lang", default="en", help="the language of the page: en or ru (several, comma-separated: a page each)")
    ap.add_argument("--name", default="Contract", help="the contract's name (namespace TvmLean.Contracts.Mapped.<name>)")
    ap.add_argument("--out", help="the directory to write into (default <name>-map)")
    ap.add_argument("--only", help="only these kinds (comma-separated: %s): no theorem over all" % ", ".join(k[0] for k in KINDS))
    ap.add_argument("--cut", type=int, help="cut the paths every N steps into nodes (`check.cut`)")
    ap.add_argument("--max-steps", type=int, help="at most this many steps of each kind: the paths not ended then are unmapped")
    ap.add_argument("--step-heartbeats", type=int, help="the heartbeats (thousands) one step may take; a longer one is unmapped")
    ap.add_argument("--max-paths", type=int, help="the most paths the nodes are unfolded into (`map.maxPaths`)")
    ap.add_argument("--timeout", type=int, help="stop after this many seconds: the places open after three fifths of them are unmapped (`--seconds`)")
    ap.add_argument("--seconds", type=int, help="explore for this many seconds: the places open then are unmapped, the map has its theorem")
    ap.add_argument("--wrap", default=os.environ.get("CONTRACT_CHECK_WRAP", ""), help="a command the check runs under")
    ap.add_argument("--progress", action="store_true", help="each step in the log as it goes")
    ap.add_argument("--debug", action="store_true", help="why a step fails, in the log")
    ap.add_argument("--no-native", action="store_true", help="interpret the tactics though they are compiled (`lake build checkNative`)")
    ap.add_argument("--no-check", action="store_true", help="only generate the module")
    ap.add_argument("--check", type=int, metavar="N", help="N concrete runs of each kind of message against the map")
    ap.add_argument("--runs", type=int, metavar="N", help="N runs of the model for each path, built out of its conditions: is it taken?")
    ap.add_argument("--state", action="append", default=[], metavar="BOC", help="data to run from, for --check (again for more)")
    ap.add_argument("--message", action="append", default=[], metavar="BOC", help="an external message, for --check (again for more)")
    ap.add_argument("--body", action="append", default=[], metavar="BOC", help="a body of an internal message, for --check (again for more)")
    ap.add_argument("--address", action="append", default=[], metavar="BOC", help="a sender, a cell of 256 bits, for --check (again for more)")
    ap.add_argument("--now", action="append", default=[], type=int, help="a time to run at, for --check (again for more)")
    ap.add_argument("--seed", type=int, default=1, help="of the random runs of --check")
    ap.add_argument("--again", action="store_true", help="read the map of an earlier run again (its olean): the JSON, --check, the page")
    ap.add_argument("--report", metavar="MAP.json", help="only the page, from the JSON of an earlier run")
    args = ap.parse_args()
    cc.die_with_children()
    if not set(args.lang.split(",")) <= {"en", "ru"}:
        ap.error("--lang: en, ru")
    out = Path(args.out or f"{args.name}-map").resolve()
    out.mkdir(parents=True, exist_ok=True)
    js, md, log = out / f"{args.name}.json", out / f"{args.name}.md", out / f"{args.name}.log"
    if args.report:
        flags = write_page(args, Path(args.report), md, args.code or "")
        print(f"{md} ({len(flags)} flags)")
        return
    if not args.code:
        ap.error("the code is needed (or --report)")
    if args.check and not args.state:
        ap.error("--check needs --state: the data to run from")
    text, rep = generate(args, js)
    lean, rlean = out / f"{args.name}.lean", out / f"{args.name}.report.lean"
    if args.again and (not lean.exists() or lean.read_text() != text or not (out / f"{args.name}.olean").exists()):
        ap.error("--again: there is no map of the same code and arguments in " + str(out))
    lean.write_text(text)
    rlean.write_text(rep)
    if args.no_check:
        print(f"contract-map: the module: {lean}")
        return
    env = dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS", "2")
    js.unlink(missing_ok=True)
    olean = out / f"{args.name}.olean"
    wrap = args.wrap.split() if args.wrap else []
    # the maps, kept as an olean, then what is read out of them
    with contextlib.redirect_stdout(sys.stderr):
        native = None if args.again or args.no_native else cc.native_library("lake")
    cmds = [] if args.again else [["lake", "env", "lean", f"--tstack={STACK}", *([f"--load-dynlib={native}"] if native else []), f"--root={out}", "-o", str(olean), str(lean)]]
    cmds.append(["lake", "env", "sh", "-c", f'LEAN_PATH="$LEAN_PATH:{out}" exec lean --tstack={STACK} "{rlean}"'])
    t0 = time.time()
    # (appended: the progress lines are written to the standard error by themselves)
    if not args.again:
        log.write_text("")
    before = log.stat().st_size
    with open(log, "a") as f:
        for cmd in cmds:
            f.flush()
            proc = subprocess.Popen(wrap + cmd, cwd=REPO, env=env, stdout=f, stderr=subprocess.STDOUT, start_new_session=True)
            try:
                proc.wait(timeout=args.timeout and max(1, args.timeout - (time.time() - t0)))
            except subprocess.TimeoutExpired:
                cc.stop_tree(proc.pid)
                proc.wait()
                print(f"NOT MAPPED ({time.time() - t0:.0f} s): stopped after {args.timeout} s (log: {log})")
                sys.exit(1)
            finally:
                if proc.poll() is None:
                    cc.stop_tree(proc.pid)
            if proc.returncode != 0:
                break
    dt = time.time() - t0
    output = log.read_text(errors="replace")
    # (of an earlier run only the axioms of its theorem)
    now = log.read_bytes()[before:].decode(errors="replace")
    errs = errors_of(now)
    if errs or proc.returncode != 0 or not js.exists():
        print(f"NOT MAPPED ({dt:.0f} s) (log: {log})\n\n" + "\n\n".join(e[:2000] for e in errs or [now[-2000:]]))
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
    if args.runs:
        runs_of_paths(args, j, out, wrap, env, log)
    flags = write_page(args, js, md, args.code)
    n = sum(1 for m in j["maps"] for p in m["paths"] if p["kind"] != "fail")
    holes = [p for m in j["maps"] for p in m["paths"] + [q for l in m["loops"] for q in l["paths"]] if p["kind"] == "unmapped"]
    word = "MAPPED" if not holes else "MAPPED but for %d place(s)" % len(holes)
    thm = "every kind of run" if not args.only else f"only {args.only}"
    print(f"{word} ({dt:.0f} s): {n} paths that commit, {len(flags)} flags; the theorem of completeness: {thm}, axioms: "
          f"{', '.join(sorted(axs))}\n  {md}\n  {js}")
    now = log.read_bytes()[before:].decode(errors="replace")
    for line in re.findall(r"^\S*: ?(?:info: |error: )?(\w+: \d+ runs(?:,| made) .*)$|^(\w+: \d+ runs(?:,| made) .*)$", re.sub(r"\n +", " ", now), re.M):
        line = line[0] or line[1]
        print("  against the model: " + line)
    for p in holes:
        print(f"  not mapped: {p['constructor'].split('.')[-2]}.{p['constructor'].split('.')[-1]}: {p['why'][:300]}")


if __name__ == "__main__":
    main()
