#!/usr/bin/env python3
"""Tests of contract-check itself: what it accepts, refuses and reports.

    python3 tools/contract-check/tests/run.py [--full] [NAME ...]

Without `--full`: the usage errors and the generated text (no Lean), then what the compiled module is
asked (Lean, about a minute each at most, most of it the import of the library): a proof by `sorry`, a
printed line of axioms, names that hide the project's, the data given, a budget. With `--full` also
whole proofs (minutes each): wallet v3 proved, its false invariant not. `NAME`s: only the tests whose
name contains one. Needs the library built (`lake build TvmLean.Proofs.Check.DataHolds ...`).
"""

from __future__ import annotations

import base64
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent.parent
TOOL = REPO / "tools" / "contract-check" / "contract_check.py"
EXAMPLES = REPO / "tools" / "contract-check" / "examples"
CODES = f"list:{REPO}/tools/txoracle/contracts.txt"
WALLET3, SIMPLE = f"{CODES}#wallet3.code", f"{CODES}#simple-wallet.code"

sys.path.insert(0, str(REPO / "tools" / "boc2lean"))
import boc2lean  # noqa: E402

WORK = Path(tempfile.mkdtemp(prefix="contract-check-tests-"))
TESTS: list = []


def test(full: bool = False):
    def add(f):
        TESTS.append((f.__name__, f, full))
        return f
    return add


def check(*args: str, code: int | None = None, want: tuple = (), never: tuple = ()) -> str:
    """Runs contract-check: its exit status and the parts its output must and must not have."""
    out = subprocess.run([sys.executable, str(TOOL), *args], cwd=REPO, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True)
    text = out.stdout
    problems = []
    if code is not None and out.returncode != code:
        problems.append(f"exit status {out.returncode}, not {code}")
    problems += [f"no `{w}`" for w in want if not re.search(w, text)]
    problems += [f"has `{w}`" for w in never if re.search(w, text)]
    if problems:
        raise AssertionError("; ".join(problems) + f"\n--- contract-check {' '.join(args)}\n{text[-3500:]}")
    return text


def inv(name: str, text: str) -> str:
    path = WORK / f"{name}.lean"
    path.write_text(text)
    return str(path)


def boc(*cells: str) -> str:
    """A BOC of ordinary cells with these bits, each with a reference to the next, in base64 as `tools/boc2lean` reads it."""
    body = b""
    for k, bits in enumerate(cells):
        full = bits + ("1" + "0" * (-(len(bits) + 1) % 8) if len(bits) % 8 else "")
        data = bytes(int(full[i:i + 8], 2) for i in range(0, len(full), 8))
        last = k + 1 == len(cells)
        body += bytes([0 if last else 1, len(bits) // 8 + (len(bits) + 7) // 8]) + data + (b"" if last else bytes([k + 1]))
    raw = bytes.fromhex("b5ee9c72") + bytes([0x01, 0x01, len(cells), 1, 0, len(body), 0]) + body
    return "b64:" + base64.b64encode(raw).decode()


def field(v: int, n: int) -> str:
    return format(v, f"0{n}b")


# the invariant of the simple wallet, its parameter's name and what stands before it to be filled in
SIMPLE_INV = """-- contract-check: invariant Inv {p}
-- contract-check: params ({p} : Nat)
-- contract-check: hints Data.encode
{extra}
structure Data where
  seqno : Nat
  publicKey : Nat

def Data.encode (d : Data) : Cell :=
  Cell.mkOrdinary (natToBits d.seqno 32 ++ natToBits d.publicKey 256) #[]

def Inv (key : Nat) (data : Option Cell) : Prop :=
  ∃ d : Data, data = some d.encode ∧ d.seqno < 2 ^ 32 ∧ d.publicKey < 2 ^ 256 ∧ d.publicKey = key
"""

# an Inv file that proves every run by `sorry`
SORRY = """open TvmLean.Check in
macro_rules
  | `(tactic| ran_case [$_args,*] $_l*) => `(tactic| sorry)
"""


# ---- usage and the generated text (no Lean)

@test()
def unknown_kind():
    check(SIMPLE, str(EXAMPLES / "simple-wallet.lean"), "--only", "runs_bogus", code=2,
          want=("no kind of transaction `runs_bogus`", "runs_intOld"), never=("PROVED",))
    check(SIMPLE, str(EXAMPLES / "simple-wallet.lean"), "--only", "runs_ext,runs_itn", code=2, never=("PROVED",))
    check(SIMPLE, str(EXAMPLES / "simple-wallet.lean"), "--only", ",", code=2, never=("PROVED",))


@test()
def unknown_directive():
    f = inv("directive", SIMPLE_INV.format(p="key", extra="-- contract-check: hint Foo"))
    check(SIMPLE, f, "--no-check", code=2, want=("unknown line `-- contract-check: hint`",))


@test()
def reserved_parameter():
    for p in ("code", "gm", "some", "preserves"):
        f = inv("reserved", SIMPLE_INV.format(p=p, extra=""))
        check(SIMPLE, f, "--no-check", code=2, want=(f"may not be named `{p}`",))


@test()
def binders_renamed():
    out = WORK / "Renamed.lean"
    f = inv("renamed", SIMPLE_INV.format(p="h", extra=""))
    check(SIMPLE, f, "--no-check", "--out", str(out), code=0)
    text = out.read_text()
    assert "(h' : TvmLean.Tx.Reachable" in text and "(preserves h) h'" in text, text[-1500:]


@test()
def hash_printed():
    boc_ = boc2lean.load_source(WALLET3)
    cells, roots = boc2lean.parse_boc(boc_)
    h = boc2lean.repr_hash(cells[roots[0]])
    # wallet v3's code hash as explorers show it
    assert h.hex() == "89d964bb4d167d20b7eae8f22b62554fddac30112908d4545ce18ee2c25504f0", h.hex()
    check(WALLET3, str(EXAMPLES / "wallet3.lean"), "--no-check", code=0,
          want=(h.hex(), re.escape(base64.b64encode(h).decode())))


@test()
def module_is_written():
    f = str(EXAMPLES / "simple-wallet.lean")
    check(SIMPLE, f, "--module", "TvmLean.Proofs.Check.Contracts.SimpleWallet", "--out", str(WORK / "Other.lean"),
          "--no-check", code=2, want=("not the module written to",))
    check(SIMPLE, f, "--module", "TvmLean.Proofs.Check.Tactic", "--no-check", code=2, want=("not overwritten",))
    path = REPO / "TvmLean" / "Proofs" / "Check" / "Contracts" / "ContractCheckTest.lean"
    try:
        check(SIMPLE, f, "--module", "TvmLean.Proofs.Check.Contracts.ContractCheckTest", "--no-check", code=0)
        assert "theorem reachable" in path.read_text()
    finally:
        path.unlink(missing_ok=True)


# ---- what the compiled module proves

@test()
def sorry_is_no_proof():
    f = inv("cheat", SIMPLE_INV.format(p="key", extra=SORRY))
    check(SIMPLE, f, "--only", "runs_tt", "--name", "Cheat", code=1, want=("NOT PROVED", "runs_tt: .*sorry"))
    check(SIMPLE, f, "--name", "Cheat", code=1, want=("NOT PROVED", "reachable: .*sorry"))


@test()
def sorry_left_in_the_module():
    # a declaration on `sorry` that no theorem checked uses: in the Inv file, and one of a run left behind
    f = inv("left", SIMPLE_INV.format(p="key", extra="theorem left_open : 1 = 2 := sorry"))
    check(SIMPLE, f, "--only", "runs_tt", "--name", "Left", code=1,
          want=("NOT PROVED", "module: the declaration .*left_open rests on `sorry`"), never=("runs_tt: ",))
    check(SIMPLE, f, "--only", "runs_tt", "--name", "Left", "--split", code=1, want=("NOT PROVED", "module: .*left_open"))


@test()
def a_loop_leaves_no_sorry():
    """A loop is run first to see what its iterations change, the paths out of it admitted: nothing of that run stays,
    no message and no declaration."""
    # SETCP0; s3 PUSH (the message's value); WHILE:<{ DUP 0 GTINT }>DO<{ DEC }>
    code = "".join(field(int(x, 16), 8) for x in "FF 00 23 93 20 C2 00 91 A5 E8".split())
    f, out = inv("loop", SIMPLE_INV.format(p="key", extra="")), WORK / "Loop.lean"
    check(boc(code), f, "--only", "runs_int", "--name", "Loop", "--progress", "--out", str(out), code=0,
          want=("PROVED", r"module: \d+ declarations, none on `sorry`"))
    log = out.with_suffix(".log").read_text()
    assert "its invariant found" in log, "no loop was run to find its invariant:\n" + log[-2000:]
    assert "sorry" not in log, "\n".join(l for l in log.splitlines() if "sorry" in l)[:2000]


@test()
def recheck_sees_every_module():
    # a declaration the kernel refuses, added with its check off: `--recheck` finds it, also in a module beside the
    # one that has the theorems
    f = inv("unchecked", SIMPLE_INV.format(p="key", extra="""set_option debug.skipKernelTC true in
run_meta Lean.addDecl (.thmDecl { name := `cheat, levelParams := [], type := Lean.mkConst ``False, value := Lean.mkConst ``True.intro })
"""))
    for split in ([], ["--split"]):
        check(SIMPLE, f, "--only", "runs_tt", "--name", "Unchecked", *split, "--recheck", code=1,
              want=("NOT PROVED", "kernel: .*cheat"), never=("runs_tt: ", "module: "))


@test()
def kept_proofs_after_a_state_put_back():
    """The proofs that the steps keep of the places of the code name lemmas; when a state is put back (a step that fails, a
    loop run to see what it changes) a name may go to another lemma: the kept proof must not be used then."""
    src = WORK / "KeptProofs.lean"
    src.write_text("""import TvmLean.Proofs.Check.FastStep
open Lean Meta Elab Tactic TvmLean TvmLean.Check
/-- `PUSH 2; INC; DEC` and `PUSH 2; DEC; INC`. -/
def codeA : Cell := Cell.mkOrdinary (natToBits 0x22a4a5 24) #[]
def codeB : Cell := Cell.mkOrdinary (natToBits 0x22a5a4 24) #[]
set_option Elab.async false in
fast_twin codeA
set_option Elab.async false in
fast_twin codeB
set_option vm.fastFacts true
set_option Elab.async false in
theorem kept : True := by
  run_tac
    let facts (cell : Name) (bit : Nat) : MetaM CodeFacts :=
      codeFacts (mkApp3 (mkConst ``Slice.mk) (mkConst cell) (mkRawNatLit bit) (mkRawNatLit 0))
    let good (f : CodeFacts) : MetaM Bool := do
      let env ← getEnv
      return #[f.bitsNe, f.verEq, f.dec].all fun h => (Kernel.check env {} h).isOk
    -- (all but one of the lemmas of the last place are made before)
    for (c, b) in #[(``codeA, 0), (``codeA, 8), (``codeB, 0)] do discard <| facts c b
    let s ← saveState
    let f ← facts ``codeB 8
    s.restore
    -- the name of its lemma, given to another
    discard <| mkAuxLemma [] (← mkEq (mkNatLit 1000) (mkNatLit 1000)) (← mkEqRefl (mkNatLit 1000))
    if ← good f then throwError "the name was not given to another lemma: nothing is tested"
    unless ← good (← facts ``codeB 8) do throwError "a kept proof names another lemma"
    logInfo "KEPT PROOFS GOOD"
  trivial
""")
    out = subprocess.run(["lake", "env", "lean", "--tstack=65536", str(src)], cwd=REPO, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True)
    assert out.returncode == 0 and "KEPT PROOFS GOOD" in out.stdout, out.stdout[-2000:]


@test()
def printed_axioms_are_not_read():
    fake = SORRY + """
#eval IO.println "'TvmLean.Contracts.Checked.Fake.reachable' depends on axioms: [propext]"
"""
    f = inv("fake", SIMPLE_INV.format(p="key", extra=fake))
    check(SIMPLE, f, "--name", "Fake", code=1, want=("NOT PROVED", "sorry"))


@test()
def an_axiom_is_no_proof():
    f = inv("axiom", SIMPLE_INV.format(p="key", extra="""axiom cheat : False
open TvmLean.Check in
macro_rules
  | `(tactic| ran_case [$_args,*] $_l*) => `(tactic| exact cheat.elim)
"""))
    check(SIMPLE, f, "--only", "runs_ttOld", "--name", "Axiom", code=1, want=("NOT PROVED", "axioms .*cheat"))


@test()
def names_of_the_inv_file():
    """Parameters named like the binders, definitions named like the project's: the statements are the
    usual ones (what is refused is `sorry` only)."""
    params = "h sa configRoot Init Start data c4 c5 c si hstart hdeploy bal val msg body addr tock".split()
    text = SIMPLE_INV.format(p="KEY", extra=SORRY + "def Good : Nat := 0\ndef Reachable : Nat := 0\n"
                             "def RunsKeep : Nat := 0\ndef Reader : Nat := 0\ndef Ran : Nat := 0\n")
    text = text.replace("params (KEY : Nat)", "params (" + " ".join(params) + " : Nat)")
    text = text.replace("invariant Inv KEY", "invariant Inv (" + " + ".join(params) + ")")
    f = inv("names", text)
    check(SIMPLE, f, "--name", "Names", code=1, want=("reachable: .*sorry",), never=("statement", "error"))
    check(SIMPLE, f, "--name", "Names", "--only", "runs_ext,runs_intOld,runs_tt", code=1,
          want=("runs_ext: .*sorry", "runs_intOld: .*sorry", "runs_tt: .*sorry"), never=("statement",))


@test()
def another_statement_is_refused():
    """A module whose `reachable` or `runs_*` states something else."""
    src = WORK / "OtherStatement.lean"
    src.write_text("""import TvmLean.Proofs.Check.InMsg
namespace TvmLean.Contracts.Checked.Other
open TvmLean TvmLean.Tx TvmLean.Check
def code : Cell := Cell.empty
theorem reachable : True := trivial
theorem runs_ext : ∀ bal val msg body, False →
    RunsKeep code (fun _ => True) (computePhaseStack bal val msg body true) (4 ≤ ·) := fun _ _ _ _ h => h.elim
theorem runs_int : ∀ bal val msg body, msg.special = false → (4 : Nat) = 5 →
    RunsKeep code (fun _ => True) (computePhaseStack bal val msg body true) (4 ≤ ·) := fun _ _ _ _ _ h => by omega
end TvmLean.Contracts.Checked.Other
""")
    env = "LEAN_PATH=" + str(WORK)
    subprocess.run(["env", env, "lake", "env", "lean", f"--root={WORK}", "-o", str(src.with_suffix(".olean")), str(src)],
                   cwd=REPO, check=True)
    out = subprocess.run(["env", env, "lake", "env", "lean", "--run", str(TOOL.with_name("Verify.lean")), "OtherStatement",
                          "TvmLean.Contracts.Checked.Other", "0", "reachable", "runs_ext", "runs_int", "runs_tt"],
                         cwd=REPO, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    assert out.returncode == 1 and not re.search(r"^ok (?!module )", out.stdout, re.M), out.stdout
    for t in ("bad reachable", "bad runs_ext", "bad runs_int", "bad runs_tt there is no such"):
        assert t in out.stdout, out.stdout


# ---- the data of the account

KEY = 0x82a0b2543d06fec0aac952e9ec738be56ab1b6027fc0c1aa817ae14b4d1ed2fb


@test()
def data_satisfies():
    f = inv("data", SIMPLE_INV.format(p="key", extra=SORRY))
    good = boc(field(7, 32) + field(KEY, 256))
    check(SIMPLE, f, "--only", "runs_tt", "--data", good,
          want=(r"satisfies the invariant \(proved\), with key = \d+ \(0x82a0b2543d",))
    check(SIMPLE, f, "--only", "runs_tt", "--data", boc(field(7, 32) + field(KEY, 256) + "0"),
          want=("NOT SHOWN to satisfy", "289 bits"))
    check(SIMPLE, f, "--only", "runs_tt", "--data", "b64:AAAA", code=2, want=("no bag of cells",))


@test()
def data_does_not_satisfy():
    data = boc(field(5, 32) + field(0, 32) + field(KEY, 256))
    zero = boc(field(0, 32) + field(0, 32) + field(KEY, 256))
    f = str(EXAMPLES / "wallet3-seqno-zero.lean")
    check(WALLET3, f, "--only", "runs_tt", "--data", data, code=1, want=("NOT SHOWN to satisfy", "WARNING"))
    check(WALLET3, f, "--only", "runs_tt", "--data", zero, code=0,
          want=("satisfies the invariant", "runs_tt: axioms: "), never=("WARNING",))


@test()
def data_of_a_layout():
    """An invariant in the vocabulary of layouts: the fields read as the instructions read them."""
    tolk = REPO / "tools" / "contract-check" / "tolk"
    def run(name: str, bits: str, code: int, want: tuple) -> None:
        check(str(tolk / f"{name}.boc"), str(tolk / f"{name}.lean"), "--only", "runs_ttOld", "--timeout", "1", "--data",
              boc(bits), code=code, want=want)
    addr = "100" + field(0xff, 8) + field(KEY, 256)  # workchain -1
    # (the runs are cut short, STOPPED: only the data is looked at)
    run("counter", addr + field(5, 64), 3, (r"satisfies the invariant \(proved\), with owner = .*-1",))
    run("counter", "0" + addr[1:] + field(5, 64), 3, ("NOT SHOWN to satisfy", "no standard address at bit 0"))
    coins = lambda x: field((x.bit_length() + 7) // 8, 4) + (field(x, (x.bit_length() + 7) // 8 * 8) if x else "")
    run("cap", "00" + coins(5) + coins(10 ** 9), 3, (r"satisfies the invariant \(proved\), with cap = 1000000000",))
    run("cap", "00" + coins(7) + coins(6), 3, ("NOT SHOWN to satisfy", "7 ≤ 6"))
    run("settings", addr + "1" + field(1000, 16) + "0", 3, ("NOT SHOWN to satisfy", "285 bits"))


@test()
def data_bounds_a_parameter():
    # wallet v5: the seqno is at least `n`; `n` is the seqno the account has
    f = str(EXAMPLES / "wallet5.lean")
    check(f"{CODES}#wallet5.code", f, "--only", "runs_tt", "--data", f"{CODES}#wallet5.data", code=0,
          want=(r"satisfies the invariant \(proved\), with key = .*, n = 0",), never=("WARNING",))
    data = boc("1" + field(7, 32) + field(5, 32) + field(KEY, 256) + "0")
    check(f"{CODES}#wallet5.code", f, "--only", "runs_tt", "--data", data, code=0,
          want=(r"satisfies the invariant \(proved\), with key = .*wid = 5, n = 7",), never=("WARNING",))


@test()
def data_with_a_dictionary():
    # the extensions of wallet v5, the old queries of the highload wallet v2: well formed, every value empty
    check(f"{CODES}#wallet5.code", str(EXAMPLES / "wallet5.lean"), "--only", "runs_tt", "--data", f"{CODES}#wallet5.data.ext",
          code=0, want=(r"satisfies the invariant \(proved\)",), never=("WARNING",))
    hl = str(EXAMPLES / "highload-wallet-v2.lean")
    check(f"{CODES}#highload2.code", hl, "--only", "runs_tt", "--data", f"{CODES}#highload2.data.seen", code=0,
          want=(r"satisfies the invariant \(proved\)",), never=("WARNING",))
    # a reference that is no dictionary
    check(f"{CODES}#wallet5.code", str(EXAMPLES / "wallet5.lean"), "--only", "runs_tt", "--data",
          boc("1" + field(7, 32) + field(5, 32) + field(KEY, 256) + "1", ""), code=1,
          want=("NOT SHOWN to satisfy", "Dict.WF"))


@test()
def warned_without_data():
    check(WALLET3, str(EXAMPLES / "wallet3.lean"), "--only", "runs_tt", code=0, want=("PROVED", "WARNING: no data"))


# ---- the engine

@test()
def engine_alone():
    check(WALLET3, str(EXAMPLES / "wallet3.lean"), "--only", "runs_tt", "--engine-only", code=0, want=("PROVED",))


@test()
def engine_not_with_single():
    check(WALLET3, str(EXAMPLES / "wallet3.lean"), "--engine", "--single", "--no-check", code=2, want=("--engine is not available with --single",))


@test(full=True)
def engine_wallet3():
    check(WALLET3, str(EXAMPLES / "wallet3.lean"), "--engine-only", code=0, want=("PROVED",))


@test(full=True)
def engine_false_invariant():
    """A false invariant fails at the end of a path run to its end, by the engine alone and with what follows it."""
    for flag in ("--engine-only", "--engine"):
        check(WALLET3, str(EXAMPLES / "wallet3-seqno-zero.lean"), "--only", "runs_ext", flag, code=1,
              want=("NOT PROVED", "the invariant is not shown at the end of this path: a normal exit"),
              never=("no rule takes the next step", "stopped by a budget"))


def corpus(rank: int) -> list[str]:
    """A code of tools/corpus as an argument of contract-check (that of the library, if it is one)."""
    root = REPO / "tools" / "corpus"
    c = next(r for r in map(json.loads, (root / "corpus.jsonl").open()) if r["rank"] == rank)
    libs = {r["hash"]: r["boc"] for r in map(json.loads, (root / "libs.jsonl").open())}
    return ["b64:" + (libs[c["impl"]] if c["library"] else c["code"])]


@test(full=True)
def engine_any_data():
    """Codes whose paths come together again: every path of an internal message to its end, for any data. A jetton wallet with a `TRY`,
    an NFT item (909 states searched, of which 92 are met again)."""
    for rank in (13, 7):
        check(*corpus(rank), str(HERE / "any.lean"), "--only", "runs_int", "--engine-only", code=0, want=("PROVED",),
              never=("no rule takes the next step",))


# ---- budgets

@test()
def step_budget():
    check(WALLET3, str(EXAMPLES / "wallet3.lean"), "--only", "runs_ext", "--step-heartbeats", "20", code=3,
          want=("STOPPED", "stopped by a budget: the step took more than 20 thousand heartbeats",
                r"last step at: cell .*code.*, bit \d+: "), never=("the invariant is not shown",))


@test()
def step_count():
    check(WALLET3, str(EXAMPLES / "wallet3.lean"), "--only", "runs_ext", "--max-steps", "5", code=3,
          want=("stopped by a budget: the 5 steps",), never=("the invariant is not shown",))


@test()
def time_budget():
    t0 = time.time()
    check(WALLET3, str(EXAMPLES / "wallet3.lean"), "--only", "runs_ext", "--timeout", "4", code=3,
          want=("STOPPED", "stopped by a budget: the time of the check is over"))
    assert time.time() - t0 < 120, "it did not stop in time"


@test(full=True)
def an_amount_of_zero():
    # a compiler writes the amount 0 as four constant bits: the length and no bytes of a field `coins`
    check(str(REPO / "tools" / "pipeline" / "examples" / "tab" / "tab.boc"), str(HERE / "tab-form.lean"), "--engine", "--only", "runs_int", "--timeout", "900", code=0, want=("PROVED",),
          never=("the data left is not shown",))


@test()
def a_time_for_each_rule():
    # the tactics alone: what hangs is given up with its state, the bits of an address are not evaluated
    out = subprocess.run(["lake", "env", "lean", "--tstack=65536", str(HERE / "time_limit.lean")], cwd=REPO, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=300)
    assert out.returncode == 0 and "error" not in out.stdout and "PANIC" not in out.stdout, out.stdout[-2000:]


@test(full=True)
def a_rule_out_of_reach():
    # one rule no closer shows takes its own time only; the other is not blamed, and the data (an amount 0 written as four bits) are shown
    out, t0 = WORK / "TabOver.json", time.time()
    check(str(REPO / "tools" / "pipeline" / "examples" / "tab" / "tab-over.boc"), str(HERE / "tab-over.lean"), "--engine", "--rule-seconds", "10", "--timeout", "900", "--grace", "20", "--verdict", str(out),
          code=1, want=("NOT PROVED", "the rule[^\n]*R_overdraw[^\n]* is not shown"), never=("STOPPED", "R_known_senders[^\n]* is not shown", "the data left is not shown"))
    v = json.loads(out.read_text())
    assert v["rules_out_of_time"] == ["R_overdraw"], v["rules_out_of_time"]
    assert time.time() - t0 < 600, "it took %d s" % (time.time() - t0)


@test()
def verdict_for_programs():
    f = WORK / "verdict.json"
    check(WALLET3, str(EXAMPLES / "wallet3.lean"), "--only", "runs_ext", "--max-steps", "5", "--verdict", str(f), code=3)
    v = json.loads(f.read_text())
    assert v["verdict"] == "STOPPED" and v["cause"]["kind"] == "max-steps" and v["only"] == ["runs_ext"], v
    assert v["paths"] and all(p["end"] == "budget" and p["run"] == "runs_extAll" for p in v["paths"]), v
    assert all(p["instr"] and p["bit"] is not None and p["cell"] for p in v["paths"]), v
    bad = inv("bad.lean", "-- contract-check: invariant Inv\ndef Inv (data : Option Cell) : Prop := nonsense data\n")
    check(SIMPLE, bad, "--only", "runs_tt", "--verdict", str(f), code=2, want=("ERROR",))
    v = json.loads(f.read_text())
    assert v["verdict"] == "ERROR" and v["cause"]["kind"] == "inv" and "nonsense" in v["cause"]["text"], v
    check(SIMPLE, bad, "--only", "runs_bogus", "--verdict", str(f), code=2)
    assert json.loads(f.read_text())["cause"]["kind"] == "usage"


# ---- the code a run installs

# a contract that runs the actions its message has: `DROP LDREF DROP c5 POP` and `MYCODE SETCODE`, in the two orders
LAST_SETCODE = "b64:te6ccgEBAQEACwAAEjDUMO1V+Cr7BA=="  # the list, then SETCODE(MYCODE)
FIRST_SETCODE = "b64:te6ccgEBAQEACwAAEjD4KvsE1DDtVQ=="  # SETCODE(MYCODE), then the list in its place


@test()
def the_last_setcode_decides():
    """`code self` of a contract that takes an action list from a message as it is: proved if it appends SETCODE(MYCODE) to
    it, whatever SETCODE the list has, not if the list comes after."""
    f = inv("runs-any-list", """-- contract-check: invariant Inv
-- contract-check: code self
-- contract-check: rule Any
def Any (_ : Tx.Env) (_ _ _ : Cell) : Prop := True
def Inv (data : Option Cell) : Prop := Layout.Starts data []
""")
    check(LAST_SETCODE, f, code=0, want=("PROVED",), never=("NOT PROVED",))
    check(FIRST_SETCODE, f, code=1, want=("NOT PROVED",))


# ---- a code kept in a library

def cell_hash(bits: str, refs: tuple = (), special: bool = False) -> tuple[bytes, int]:
    """The representation hash and the depth of a cell of level 0; `refs`: those of its references."""
    full = bits + ("1" + "0" * (-(len(bits) + 1) % 8) if len(bits) % 8 else "")
    data = bytes(int(full[i:i + 8], 2) for i in range(0, len(full), 8))
    text = bytes([len(refs) + 8 * special, len(bits) // 8 + (len(bits) + 7) // 8]) + data
    text += b"".join(d.to_bytes(2, "big") for _, d in refs) + b"".join(h for h, _ in refs)
    return hashlib.sha256(text).digest(), max([d + 1 for _, d in refs], default=0)


@test()
def as_library_generated():
    out = WORK / "lib.lean"
    check(SIMPLE, str(EXAMPLES / "simple-wallet.lean"), "--as-library", "--no-check", "--out", str(out), code=0)
    text = out.read_text()
    assert "TvmLean.Tx.ReachableWith (TvmLean.Tx.keptInLibrary code)" in text and "code' = some codeCell" in text
    assert "Assumed: in the libraries of every transaction the hash" in " ".join(text.split())
    check(SIMPLE, str(EXAMPLES / "simple-wallet.lean"), "--as-library", "--single", code=2)


@test()
def as_library_false_invariant():
    """A false invariant of an account whose code is a library cell is not proved."""
    f = WORK / "lib-false.json"
    check(WALLET3, str(EXAMPLES / "wallet3-seqno-zero.lean"), "--as-library", "--only", "runs_ext", "--verdict", str(f), code=1,
          want=("NOT PROVED",), never=("\nPROVED",))
    assert json.loads(f.read_text())["verdict"] == "NOT PROVED"


@test()
def as_library_assumption_used():
    """The theorem applied to one transaction with the library and one without it (library.lean): the assumption is of
    collections that occur, and no more is needed."""
    out = WORK / "library-used.lean"
    f = WORK / "library-used.json"
    tolk = HERE.parent / "tolk"
    got = check(str(tolk / "counter.boc"), str(tolk / "counter.lean"), "--name", "LibraryUsed", "--as-library",
                "--out", str(out), "--verdict", str(f), code=0, want=("PROVED", "  assumed: in the libraries of every transaction"))
    v = json.loads(f.read_text())
    assert v["verdict"] == "PROVED" and v["assumed"] and v["code"] in v["assumed"][0] and v["assumed"][0] in got, v
    # the address of the account: the hash of its `StateInit`
    code = cell_hash(field(2, 8) + format(int(v["code"], 16), "0256b"), (), True)
    data = cell_hash("100" + field(0, 8) + field(0x1111, 256) + field(5, 64))
    init, _ = cell_hash("00110", (code, data))
    # a configuration of the mainnet, version 15 (fixtures/replay)
    config = REPO / "fixtures" / "replay" / "cells" / "99fbe9086d88a4a5828aecbc2373987087c8ee8540c9fb8e72b1209ee1f0e0a0.boc"
    text = out.read_text().replace("-- #print axioms", "#print axioms") + (HERE / "library.lean").read_text().replace("ADDRESS", str(int.from_bytes(init, "big"))).replace(
        "CONFIG", str(config))
    mods = ["TvmLean.Proofs.Tx.MsgState", "TvmLean.Proofs.Tx.Example"]
    subprocess.run(["lake", "build", *mods], cwd=REPO, check=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    head = "import TvmLean.Transaction.Emulate\nimport TvmLean.Proofs.Tx.MsgState\nimport TvmLean.Proofs.Tx.Example\nimport TvmLean.Proofs.Check.DataHolds\n"
    src = WORK / "library-used-all.lean"
    src.write_text(head + text)
    r = subprocess.run(["lake", "env", "lean", "--tstack=65536", str(src)], cwd=REPO, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    lines = r.stdout
    assert r.returncode == 0, lines[-3000:]
    assert "with the library: active true, the counter (some 12)" in lines, lines[-2000:]
    assert "without it: active true, the counter (some 5)" in lines or "without it: active false" in lines, lines[-2000:]
    assert "sorryAx" not in lines and lines.count("depends on axioms: [propext, Classical.choice, Quot.sound]") >= 3, lines[-2000:]


# ---- whole proofs

@test(full=True)
def wallet3_proved():
    check(WALLET3, str(EXAMPLES / "wallet3.lean"), "--name", "Wallet3", "--recheck", code=0,
          want=("PROVED", "axioms: propext", "kernel: "), never=("NOT PROVED",))


@test(full=True)
def wallet3_seqno_zero_not_proved():
    check(WALLET3, str(EXAMPLES / "wallet3-seqno-zero.lean"), code=1,
          want=("NOT PROVED", "run to its end, the invariant not shown there", "runs_extAll "), never=("stopped by a budget",))


@test(full=True)
def parameter_named_h():
    text = (EXAMPLES / "simple-wallet.lean").read_text()
    f = inv("simple-h", text.replace("invariant Inv key", "invariant Inv h").replace("params (key : Nat)", "params (h : Nat)"))
    check(SIMPLE, f, "--split", code=0, want=("PROVED",))


# the end of the code of wallet v5r1 that takes an action list from a message (`verify_c5_actions`): the list and a flag on
# the stack; a WHILE over its nodes (SEMPTY; the tag of `action_send_msg` by SDBEGINS, 8 bits and 2 references after it, the
# mode), then POP c5
WALK = ("0221d73930709421c700b38e2d01d72820761e436c20d749c008f2e09320d74ac002f2e09320d71d06c712c2005230b0f2d089d74cd739"
        "3001a4e86c128407bbf2e093d74ac000f2e093ed55")


@test(full=True)
def walk_over_an_action_list():
    """An action list taken from a message is good when the code checks each node; the invariant of the walk is found."""
    f = inv("walk", SIMPLE_INV.format(p="key", extra=""))
    def code(walk: str) -> str:  # SETCP0; DROP; -1 PUSHINT; SWAP; LDREF
        return "".join(field(b, 8) for b in bytes.fromhex("ff00307f01d4")) + walk
    walk = "".join(field(b, 8) for b in bytes.fromhex(WALK))
    check(boc(code(walk)), f, "--only", "runs_int", "--name", "Walk", code=0, want=("PROVED",), never=("NOT PROVED",))
    # the check of another tag, or of none
    tag = field(0x0ec3c86d, 32)
    assert walk.count(tag) == 1
    other = walk.replace(tag, field(0xad4de08e, 32))
    none = "".join(field(b, 8) for b in bytes.fromhex("30ed55"))
    for name, w in (("WalkTag", other), ("WalkNone", none)):
        check(boc(code(w)), f, "--only", "runs_int", "--name", name, code=1,
              want=("NOT PROVED", "the action list is not shown"), never=("kernel",))


@test(full=True)
def loop_invariant_of_the_user():
    """A loop whose invariant bounds a number, which the search for one does not find: `loop k Q`, also with the data."""
    def code(text: str) -> str:
        return boc("".join(field(int(x, 16), 8) for x in text.split()))
    text = """-- contract-check: invariant Inv key
-- contract-check: params (key : Nat)
{line}
/-- The data is a number of at most 10 and the key. -/
def Inv (key : Nat) (data : Option Cell) : Prop :=
  ∃ x, Layout.Is data [.uint 32 x, .uint 256 key] ∧ x ≤ 10

def Small (v : Value) : Prop := ∃ i : Int, v = .int (.num i) ∧ 0 ≤ i ∧ i ≤ 10

def Saved (key : Nat) (v : Value) (data : Cell) : Prop := Small v ∧ Inv key (some data)
"""
    start = "FF 00 ED 44 D0 D3 1F 31 70 93 20 C1 0A "  # SETCP0; the data but its number; 0; WHILE:<{ DUP 10 LESSINT }>
    counted = code(start + "91 A4 E8 C8 CB 1F CE C9 ED 54")  # DO<{ INC }>, then the number and the key saved
    saving = code(start + "9B A4 20 C8 CB 1F 22 CF 16 C9 ED 54 E8")  # DO<{ INC, then the number and the key saved }>
    for name, c, line, rc in (("Bound", counted, "loop 1 Small", 0), ("Unbound", counted, "", 1), ("Saves", saving, "loop 1 Saved key", 0)):
        f = inv("bound" + name, text.format(line="-- contract-check: " + line if line else ""))
        check(c, f, "--name", name, code=rc, want=("PROVED",) if rc == 0 else ("NOT PROVED", "≤ 10"),
              never=("NOT PROVED",) if rc == 0 else ("stopped",))


VAULT = EXAMPLES / "layout" / "vault"


@test(full=True)
def rules_on_the_messages_sent():
    check(str(VAULT / "vault.boc"), str(VAULT / "vault-rules.lean"), "--split", code=0,
          want=("PROVED", "axioms: propext"), never=("NOT PROVED",))


@test(full=True)
def false_rules_on_the_messages_sent():
    # each false rule is named on its own, and none is shown because another fails
    check(str(VAULT / "vault.boc"), str(VAULT / "vault-sent-false.lean"), code=1,
          want=("NOT PROVED", r"the rules?[^\n]*SentBounces", r"the rules?[^\n]*SentLess", r"the rules?[^\n]*SentExternal"))


@test(full=True)
def messages_sent_elsewhere():
    check(str(VAULT / "vaultleak.boc"), str(VAULT / "vaultleak-rules.lean"), code=1,
          want=("NOT PROVED", r"the rule[^\n]*SentToOwner"), never=("the rule[^\\n]*OnlyOwnerSends",))


@test(full=True)
def rules_of_a_code_that_changes():
    check(str(EXAMPLES / "upgradable-wallet.boc"), str(EXAMPLES / "layout" / "upgradable-wallet-rules.lean"), "--split",
          code=0, want=("PROVED", "axioms: propext"), never=("NOT PROVED",))


STANDARD = EXAMPLES / "standard"


def standard(name: str, code: str, large: bool = False) -> dict:
    """`--standard` of a contract: the status of each rule by its topic, and of each field. `large`: the way for large codes
    (standard_large.py), whatever the size."""
    os.environ["STANDARD_LARGE"] = "1" if large else "0"
    try:
        check(code, "--standard", "--name", name, "--out", str(WORK / name / f"{name}.lean"), code=0, want=("PROVED",))
    finally:
        del os.environ["STANDARD_LARGE"]
    r = json.loads((WORK / name / f"{name}.standard.json").read_text())
    part = r["parts"][0]
    assert part["scope"] == "all", r["parts"]
    out = {x["topic"]: x["status"] for x in part["rules"] if x["topic"] != "field"}
    assert all((WORK / name / f"{name}.standard{x}").stat().st_size > 2000 for x in (".md", ".ru.md", ".html")), "the pages"
    return out | {f"field{x['field']}": x["status"] for x in part["rules"] if x["topic"] == "field"} | {"r": part, "answers": r["answers"],
                                                                                                             "gas": [x["status"] for x in r["gas"]]}


ALL_PROVED = {"ton": "proved", "orders": "proved", "owner": "proved", "code": "proved", "replay": "proved"}
# a wallet of one key: a signed message makes it send, and one signed for another account of the key is as good (`Rests.elsewhere`, standard_rests.py)
WALLET = {**ALL_PROVED, "ton": "if", "orders": "if"}
# path by path nothing is gathered of what would lift the conditions
WALLET_PATHS = {**WALLET, "owner": "if"}


def first_screen(name: str, lang: str = "") -> str:
    return (WORK / name / f"{name}.standard{lang}.md").read_text().split("\n---\n")[0]


@test()
def who_a_message_is_of():
    # the rules' "of whom", true and false, on made-up paths (standard_who.lean)
    out = subprocess.run(["lake", "env", "lean", str(HERE / "standard_who.lean")], cwd=REPO, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    assert out.returncode == 0 and "error" not in out.stdout and "sorry" not in out.stdout, out.stdout[:3000]


@test(full=True)
def standard_guarded():
    s = standard("Guarded", str(STANDARD / "guarded.boc"))
    want = {"external": "shown", "replay": "shown", "data": "shown", "field2": "shown", "send": "NOT shown", "back": "shown",
            "within": "shown", "once": "shown", "code": "shown"}
    assert {k: s.get(k) for k in want} == want, s
    assert s["r"]["form"], "the form of the data"
    assert s["answers"] == {**dict.fromkeys(ALL_PROVED, "if"), "replay": "proved", "gas": "open"}, s["answers"]
    assert s["gas"] == ["shown", "shown"], s["gas"]


@test(full=True)
def standard_faulty():
    # the same contract without its checks: nothing is shown that needs one
    s = standard("Faulty", str(STANDARD / "faulty.boc"))
    want = {"external": "NOT shown", "replay": "NOT shown", "data": "NOT shown", "field0": "NOT shown", "field1": "NOT shown",
            "field2": "shown", "field3": "NOT shown", "send": "NOT shown", "back": "NOT shown", "within": "NOT shown",
            "code": "NOT shown"}
    assert {k: s.get(k) for k in want} == want, s
    assert set(s["answers"].values()) == {"open"} and s["gas"] == ["NOT shown"], s["answers"]


@test(full=True)
def standard_large_guarded():
    # who may do what, in one statement (`Tx.Guarded`): the owner, the key, and one operation for everybody, which is named
    s = standard("GuardedLarge", str(STANDARD / "guarded.boc"), large=True)
    want = {"external": "shown", "data": "shown", "field0": "shown", "field1": "shown", "send": "shown", "code": "shown"}
    assert {k: s.get(k) for k in want} == want, s
    # (what it sends back to whoever asks is no more than came, and goes back to him: that is proved)
    assert s["answers"] == {**ALL_PROVED, "orders": "if", "gas": "open"} and s["replay"] == "shown", s["answers"]
    assert "By these operations it only answers: `0x10000005`." in first_screen("GuardedLarge"), first_screen("GuardedLarge")
    send = next(x for x in s["r"]["rules"] if x["topic"] == "send")
    assert sorted(k for k, _ in send["who"]) == ["op", "sender"] and send["paths"] == ["op10000005"], send


@test(full=True)
def standard_large_faulty():
    # what everybody can do is said to be everybody's, and nothing of it is answered `proved`
    s = standard("FaultyLarge", str(STANDARD / "faulty.boc"), large=True)
    assert "proved" not in s["answers"].values(), s
    who = {x["topic"]: sorted((k, hex(n) if k == "op" else n) for k, n in x["who"]) for x in s["r"]["rules"] if x["status"] == "shown"}
    assert who["data"] == [("anyExternal", None), ("op", "0x10000001"), ("op", "0x10000002")] and who["code"] == [("op", "0x10000004")] and (
        who["send"] == [("op", "0x10000003"), ("op", "0x10000005")]), who


def let_go(name: str) -> set[str]:
    """Why the first run of `--standard` for large codes let go of a run (`free`), each reason once."""
    log = WORK / name / f"{name}.masters.log"
    return {j["free"] for l in log.read_text().splitlines() if l.startswith("[masters] {") for j in [json.loads(l[10:])] if j.get("free")}


def thrown(name: str) -> list[str]:
    """The errors of the engine in the first run: one in a general state lets go of nothing, the state itself is followed then, so `let_go` does not show it."""
    return [l[:300] for l in (WORK / name / f"{name}.masters.log").read_text().splitlines() if l.startswith("thrown at")]


def loop_code(body: str) -> str:
    """`PUSHNULL; s4 PUSH; PUSHCONT {DUP}; PUSHCONT {body}; WHILE`, the counter (the value of the message) on the top of the stack."""
    b = bytes.fromhex(body)
    return boc(field(int.from_bytes(bytes.fromhex("6d249120") + bytes([0x90 + len(b)]) + b + bytes.fromhex("e8"), "big"), 8 * (6 + len(b))))


@test(full=True)
def standard_large_loops():
    # a loop the engine has no family for does not end a kind of runs: null and then a cell (`DEC; NIP; NEWC; ENDC; SWAP`) is followed from the second
    # turn on; a stack that grows (`DEC; PUSHNULL; SWAP`), a register that changes (`DEC; SAMEALTSAVE`) are let go of at their place, with it named
    s = standard("LoopKind", loop_code("a531c8c901"), large=True)
    assert not let_go("LoopKind") and s["answers"]["ton"] == "proved", (let_go("LoopKind"), s["answers"])
    # `s3 PUSH; PUSHCONT {INC}; REPEAT`: as many turns as the message has nanotons, a family over the turns left
    s = standard("LoopRepeat", boc(field(0x2391A4E4, 32)), large=True)
    assert not let_go("LoopRepeat") and s["answers"]["ton"] == "proved", (let_go("LoopRepeat"), s["answers"])
    # a value that is null or an integer, as the counter says (`DEC; NIP; DUP; PUSHCONT {NULL}; PUSHCONT {0}; IFELSE; SWAP`): a family with any value there
    s = standard("LoopNull", loop_code("a53120916d9170e201"), large=True)
    assert not let_go("LoopNull") and s["answers"]["ton"] == "proved", (let_go("LoopNull"), s["answers"])
    for name, body in (("LoopDepth", "a56d01"), ("LoopCont", "a5edfb")):
        standard(name, loop_code(body), large=True)
        assert all(", at " in x for x in let_go(name)), let_go(name)
    assert any("a loop whose turns change" in x for x in let_go("LoopDepth")), let_go("LoopDepth")
    # a loop that writes on a builder with an amount in it, met for any amount (loops.tolk): the family has other variables than the state it is found from
    s = standard("LoopBuilder", str(STANDARD / "loops.boc"), large=True)
    assert not thrown("LoopBuilder") and not let_go("LoopBuilder") and lists(s)["send"] == {"sender"} and s["answers"]["ton"] == "if", (thrown("LoopBuilder"), let_go("LoopBuilder"), lists(s), s["answers"])


@test(full=True)
def standard_large_loops_nested():
    # a loop in a loop: the outer one's family has what only the way through the inner one changes (loops-nested.tolk), and what is proved of the code behind the
    # inner one is used where fewer steps are left (loops-steps.tolk)
    for name in ("loops-nested", "loops-steps"):
        n = "".join(x.capitalize() for x in name.split("-"))
        s = standard(n, str(STANDARD / f"{name}.boc"), large=True)
        assert not thrown(n) and not let_go(n) and lists(s)["send"] == {"sender"} and s["answers"]["code"] == "proved", (thrown(n), let_go(n), lists(s), s["answers"])


@test(full=True)
def standard_large_general():
    # a general state comes to an instruction without a rule that no run of the contract comes to (general.tolk): the runs are followed as they are, nothing is let
    # go of, and nobody is said to set a code
    s = standard("General", str(STANDARD / "general.boc"), large=True)
    assert not thrown("General") and not let_go("General") and "the general state is stopped" in (WORK / "General" / "General.masters.log").read_text(), let_go("General")
    assert lists(s)["send"] == {"sender"} and not lists(s).get("code") and s["answers"]["code"] == "proved", (lists(s), s["answers"])
    # (whatever the owner writes is an order: if that is a contract, whoever makes it write gives the order)
    assert s["answers"]["ton"] == s["answers"]["orders"] == "if", s["answers"]


@test(full=True)
def standard_large_rare():
    # instructions few codes have (rare.tolk): the run is followed behind all of them, and the owner's check there is seen
    s = standard("Rare", str(STANDARD / "rare.boc"), large=True)
    assert not thrown("Rare") and not let_go("Rare") and lists(s)["send"] == {"sender", "self"} and s["answers"]["code"] == s["answers"]["owner"] == "proved", (let_go("Rare"), lists(s), s["answers"])


@test(full=True)
def standard_large_sendmsg():
    # `SENDMSG` tells the fee and sends, or only tells it (sendmsg.tolk): who sends is the owner by one operation and anybody by another, and the one that only
    # asks for the fee is in no list
    s = standard("Sendmsg", str(STANDARD / "sendmsg.boc"), large=True)
    assert not thrown("Sendmsg") and not let_go("Sendmsg") and lists(s)["send"] == {"sender", 0x30000003}, (let_go("Sendmsg"), lists(s))
    assert s["answers"]["code"] == s["answers"]["owner"] == "proved", s["answers"]


def named(s: dict, topic: str) -> set:
    """Whom the rule `topic` names, as standard_names.py has them: what is in no list of numbers stays as it is."""
    tup = lambda x: tuple(map(tup, x)) if isinstance(x, list) else x
    return {tup(x) for r in s["r"]["rules"] if r["topic"] == topic and r["status"] == "shown" for x in r["who"]}


def of_parameter(n: int, wc) -> tuple:
    return ("account", (("config", (), n), ((), 256), wc))


@test(full=True)
def standard_large_configured():
    # whom the network's configuration names (configured.tolk): the elector (parameter 1), the config contract (0), a validator of the current set (34). The page says
    # that who controls the configuration can do it too, and what is assumed of it
    s = standard("Configured", str(STANDARD / "configured.boc"), large=True)
    validator = ("signerIn", (("config", (), 34), ((168,), 1), 0, 16, 40, ("bits", 32)))
    assert named(s, "data") == {of_parameter(1, -1), validator} and named(s, "code") == {of_parameter(0, -1)}, (named(s, "data"), named(s, "code"))
    # (that the configuration names the right one is a condition; and a signed message works as often as it is sent)
    assert s["answers"]["code"] == s["answers"]["owner"] == "if", s["answers"]
    # nothing comes from outside the network, that is proved; but an internal message signed with a key works as often as it is sent: no counter
    assert s["external"] == "shown" and s["inside"] == "NOT shown" and s["answers"]["replay"] == "open", s
    page = first_screen("Configured")
    assert page.count("whoever controls the configuration (the validators, by their votes) can name another there") == 2 and page.count("the network's configuration names the right one there") == 4 and (
        "Assumed: the configuration" in page and "a validator of the current set" in page and "the config contract" in page), page
    # the same without a part of each check: nobody is named who is not checked, and a number without its workchain is anybody's who deploys that contract there
    s = standard("ConfiguredFaulty", str(STANDARD / "configured-faulty.boc"), large=True)
    assert named(s, "data") == {of_parameter(1, None), ("op", 0x40000003)} and named(s, "code") == {("op", 0x40000002)}, (named(s, "data"), named(s, "code"))
    assert s["answers"]["code"] == s["answers"]["owner"] == "open", s["answers"]
    assert "Anybody can deploy the same contract" in first_screen("ConfiguredFaulty"), first_screen("ConfiguredFaulty")


@test(full=True)
def standard_large_numbers():
    # names of the data that are numbers (numbers.tolk): an account in its workchain, one in any, the signers of a dictionary
    s = standard("Numbers", str(STANDARD / "numbers.boc"), large=True)
    account = lambda wc: ("account", (("data", ()), ((8,), 256), wc))
    signers = ("signerIn", (("data", ()), ((296,), 1), 0, 32, 0, ("bits", 32)))
    assert named(s, "data") == {account(0), signers} and named(s, "code") == {account(None)}, (named(s, "data"), named(s, "code"))
    assert s["answers"]["owner"] == "if" and s["answers"]["code"] == "open", s["answers"]
    page = first_screen("Numbers")
    assert "the list in its data is in order" in page and "configuration" not in page, page


@test(full=True)
def standard_large_listed():
    # who is in a list of the data (listed.tolk): asked for by the account in the contract's own workchain, by the workchain and the account, by the address as it is;
    # and who may add to the list
    s = standard("Listed", str(STANDARD / "listed.boc"), large=True)
    account = lambda wc: ("listedIn", (("data", ()), ((267,), 1), 2, "account", wc))
    within = lambda i, key: ("listedIn", (("data", (i,)), ((), 1), 0, key, None))
    assert named(s, "send") == {account("mine"), within(1, "address")} and named(s, "code") == {within(0, "both")}, (named(s, "send"), named(s, "code"))
    assert lists(s)["data"] == {"sender"} and s["answers"]["owner"] == "proved" and {s["answers"][k] for k in ("ton", "orders", "code")} == {"if"}, (lists(s), s["answers"])
    page = first_screen("Listed")
    assert "Who may add to the list, or take from it: only a message from the address in" in page and "in its own workchain" in page and "the list in its data is in order" in page, page
    # each check broken: another number than the sender's looked up, what was found not looked at (who is in the list may set the code, and so may everybody), a list
    # anybody adds himself to
    s = standard("ListedFaulty", str(STANDARD / "listed-faulty.boc"), large=True)
    assert named(s, "send") == {account(None), ("op", 0x42000001)} and named(s, "code") == {within(0, "both"), ("op", 0x42000002)} and named(s, "data") == {("op", 0x42000004)}, [
        named(s, k) for k in ("send", "code", "data")]
    assert not {"proved"} & {s["answers"][k] for k in ("ton", "orders", "owner", "code")}, s["answers"]
    page = first_screen("ListedFaulty")
    assert "Whoever can, can take the place of the one who is asked" in page and "Who may add to the list, or take from it: only" not in page, page


@test(full=True)
def standard_large_try():
    # `try` as the compilers write it (try.tolk: SETCONTCTRMANY, PREPAREDICT, CALLXARGS with a number of results): the sender is known behind it
    s = standard("Try", str(STANDARD / "try.boc"), large=True)
    assert not thrown("Try") and not let_go("Try") and lists(s)["send"] == {"sender"} and s["answers"]["code"] == "proved", (let_go("Try"), lists(s), s["answers"])


@test(full=True)
def standard_large_recursion():
    # a code that calls itself for ever for an internal message (`DUP; IFRET; PUSH c3; JMPX`): let go of after so many jumps, before the stack of the search is full
    standard("Recursion", boc(field(0x20DCED43D9, 40)), large=True)
    assert let_go("Recursion") and all("a recursion?" in x and ", at " in x for x in let_go("Recursion")), let_go("Recursion")


def lists(s: dict) -> dict[str, set]:
    """The lists of the rules shown: by topic, whom each names (an operation by its number)."""
    return {x["topic"]: {n if k == "op" else k for k, n in x["who"]} for x in s["r"]["rules"] if x["status"] == "shown" and x["topic"] != "field"}


@test(full=True)
def standard_large_hidden():
    # what is done after a place that is let go of may be anything: whoever leads there is in every list (hidden.tolk: code out of the message, a loop
    # whose stack grows, a recursion, and behind them a new code, all the money), and no question is answered by a list that hides it
    s = standard("Hidden", str(STANDARD / "hidden.boc"), large=True)
    who, hidden = lists(s), {0x20000002, 0x20000003, 0x20000004}
    assert {"data", "send", "within", "code"} <= set(who) and all(hidden <= who[k] for k in ("data", "send", "within", "code")), (who, let_go("Hidden"))
    assert not {0x20000001, 0x20000005, 0x20000006, "anyInternal", "anyExternal", "anybody"} & set().union(*who.values()), who
    assert not {"proved"} & {s["answers"][k] for k in ("ton", "owner", "code")} and s["field0"] != "shown", s
    # the same places behind the check of the owner: they are the owner's
    s = standard("HiddenOwner", str(STANDARD / "hidden-owner.boc"), large=True)
    assert let_go("HiddenOwner") and all(w == {"sender"} for k, w in lists(s).items() if k in ("data", "send", "within", "code")), lists(s)
    # (what the owner's runs do after they were let go of was not looked at: fees, checks that name others, an account deleted)
    assert s["answers"]["code"] == "proved" and s["answers"]["ton"] == s["answers"]["owner"] == "if", s["answers"]


@test(full=True)
def standard_large_time_over():
    # the time is over before anything is found, or after a part of it: whoever leads to what was not looked at is in every list, and nothing is answered `proved`
    for ms in ("0", "1500"):
        os.environ["ENGINE_KIND_MS"] = ms
        try:
            s = standard("Late" + ms, str(STANDARD / "faulty.boc"), large=True)
        finally:
            del os.environ["ENGINE_KIND_MS"]
        who = lists(s)
        assert any("the time is over" in x for x in let_go("Late" + ms)), let_go("Late" + ms)
        for op, k in ((0x10000001, "data"), (0x10000002, "data"), (0x10000003, "send"), (0x10000003, "within"), (0x10000004, "code"), (0x10000005, "send")):
            assert {op, "anyInternal", "anybody"} & who[k], (ms, hex(op), k, who)
        assert not {"proved"} & {s["answers"][k] for k in ("ton", "owner", "code")}, s["answers"]


@test(full=True)
def standard_large_jetton():
    # a wallet of a jetton: money moves by the owner, the minter, or another wallet of the same code, which is named by what it is deployed with; one
    # message, with the mode 64 or with less than came; the owner never changes
    s = standard("JettonLarge", corpus(10)[0], large=True)
    who = {x["topic"]: sorted({k for k, _ in x["who"]}) for x in s["r"]["rules"] if x["status"] == "shown"}
    assert who["send"] == ["sender", "siblingIn"] and "op" not in who["data"] and s["field0"] == "shown", s
    assert s["answers"]["code"] == "proved" and s["answers"]["owner"] == "if", s["answers"]
    # (other wallets of the jetton, which anybody may deploy, change the balance)
    assert "the other data, which strangers may change (an amount at the start of the data), do not say who owns it" in first_screen("JettonLarge"), first_screen("JettonLarge")


def senders(s: dict) -> list:
    """Whom the rule on what is sent names, of a result shown."""
    return next(x["who"] for x in s["r"]["rules"] if x["topic"] == "send" and x["status"] == "shown")


def kinds_of_parts(ps: list, refs: list) -> list[str]:
    """The parts of the data of a contract known by what it is deployed with, by their kinds, those of the cells in it too."""
    return [p[0] for p in ps] + [y for r in refs for y in (["(", *kinds_of_parts(r[1], r[2]), ")"] if r[0] == "cell" else [r[0] + " ref"])]


@test(full=True)
def standard_large_one_child():
    # the sender is a contract with a code of the data, put together here with this contract's own address in its data (child.tolk)
    s = standard("Child", str(STANDARD / "child.boc"), large=True)
    who = senders(s)
    assert len(who) == 1 and who[0][0] == "siblingIn" and who[0][1][0] == [0] and who[0][1][1][0] == 0 and (
        kinds_of_parts(*who[0][1][1][1:]) == ["lit", "addr", "me", "me ref", "data ref"]), who
    assert s["answers"]["code"] == s["answers"]["owner"] == "proved" and s["answers"]["ton"] == "open", s["answers"]
    assert "Its data name this contract. Whoever deploys it chooses in them: one address." in first_screen("Child"), first_screen("Child")


@test(full=True)
def standard_large_children():
    # children.tolk: the accounts and the pools it obeys, each by its code and by what of its data is free, also in a cell of the data; and what is none of them
    s = standard("Children", str(STANDARD / "children.boc"), large=True)
    who = senders(s)
    # an address compared with one out of the message, a contract whose code the message brings, the hash of something else than a `StateInit`: these are anybody
    assert sorted(x for k, x in who if k == "op") == [0x40000004, 0x40000007, 0x40000009] and not {"anyInternal", "anybody"} & {k for k, _ in who}, who
    found = sorted([x[1][0], *kinds_of_parts(x[1][1], x[1][2])] for k, x in who if k == "siblingIn" and x[0] == [0])
    assert found == [[0, "lit", "(", "me", "addr", "addr", "me ref", "data ref", ")"], [1, "addr", "lit"], [1, "field", "addr"], [1, "me", "addr", "addr", "lit", "me ref"]], found
    # another contract of its own code, whose data hold its own owner and codes
    twin = sorted([x for k, x in who if k == "siblingOf"], key=str)
    assert len(twin) == 2 and twin[1][0] == "code" and kinds_of_parts(*twin[1][1:]) == ["lit", "addr", "field", "data ref"], who
    # one whose code is a constant of this code
    assert twin[0][0].startswith("(TvmLean.Tx.cellAt code [") and kinds_of_parts(*twin[0][1:]) == ["me", "addr", "me ref"], who
    page = first_screen("Children").split("### Can a stranger give orders in its name")[1]
    assert page.count("Its data name this contract. Whoever deploys it chooses in them: 2 addresses.") == 2 and (
        page.count("The tool did not see that its data name this contract. Whoever deploys it chooses in them: one address.") == 3), page
    assert "**A message from a contract with the same code as this one**, operation `0x40000006`" in page, page
    assert all(f"**Operation `0x4000000{i}`**. The tool did not see the contract check who wrote." in page or i != 4 for i in (4, 7, 9)), page

    # the same statement with a false claim in it is not proved: that the child of the owner's names this contract; that a contract of any code is an account; that
    # the hash of the data alone is the address of one
    sys.path[:0] = [str(HERE.parent), str(HERE.parent.parent / "contract-map")]
    import standard as std
    import standard_large as large
    of = {x["topic"]: x["who"] for x in s["r"]["rules"] if x["topic"] != "field"}
    account = ["siblingIn", [[0], [1, [["me"], ["addr"]], [["me"]]]]]
    other = next(w for w in who if w[0] == "siblingIn" and w[1][1][1] and w[1][1][1][0][0] == "field")
    for name, claim in (("FalseOwner", lambda w: ["siblingIn", [[0], [1, [["me"], ["addr"]], [["free"]]]]] if w == other else w),
                        ("FalseCode", lambda w: account if w == ["op", 0x40000007] else w), ("FalseHash", lambda w: account if w == ["op", 0x40000009] else w)):
        lists = [of["data"], *([claim(w) for w in of[t]] for t in ("send", "within")), of.get("code", []), [claim(w) for w in of["back"]]]
        assert any(claim(w) != w for w in of["send"]), of
        text = large.INV + "-- contract-check: rule Tx.Guarded [] [] " + " ".join(std.lean_list(l, std.lean_who) for l in lists) + "\n"
        check(str(STANDARD / "children.boc"), inv(name, text), "--engine-only", "--name", name, "--timeout", "900", code=1, want=("NOT PROVED",), never=(r"^PROVED",))


@test(full=True)
def standard_a_message_that_came_back_is_no_order():
    """That a message told by an address did not come back is part of the statement (`Tx.Who.fresh`): shown where the contract asks for the flag or the operation, refused where it does not."""
    sys.path[:0] = [str(HERE.parent), str(HERE.parent.parent / "contract-map")]
    import standard_large as large
    s = standard("FreshOwner", str(STANDARD / "orders-owner.boc"), large=True)
    send = next(x for x in s["r"]["rules"] if x["topic"] == "send")
    assert send["lean"] == "Tx.SendsBy [.fresh (.sender ⟨[], .bits 267⟩)]" and send["fresh"] == send["who"] and s["answers"]["ton"] == "proved", send
    owner = ".sender ⟨[], .bits 267⟩"
    for name, who, code in (("BouncedTrue", owner, 0), ("BouncedFalse", f".fresh ({owner})", 1)):
        text = large.INV + f"-- contract-check: rule Tx.Guarded [⟨[], .bits 267⟩] [] [] [{who}, .op 1342177281] [{who}] [] [{who}, .op 1342177281]\n"
        check(str(STANDARD / "words" / "bounced-owner.boc"), inv(name, text), "--engine-only", "--name", name, "--timeout", "900", code=code,
              want=("NOT PROVED",) if code else ("PROVED",), never=(r"^PROVED",) if code else ("NOT PROVED",))


@test(full=True)
def standard_large_answers():
    # answers.tolk: only what is proved to change nothing and to send one message back, with no more than came, is a harmless answer
    s = standard("Answers", str(STANDARD / "answers.boc"), large=True)
    q = next(x for x in json.loads((WORK / "Answers" / "Answers.standard.json").read_text())["questions"] if x["topic"] == "orders")
    assert q["verdict"] == "open" and sorted(q["answers"]) == ["op50000001", "op50000002"] and sorted(q["paths"]) == [f"op5000000{i}" for i in (3, 4, 5, 6)], q
    assert lists(s)["back"] == {0x50000003} and {0x50000004} <= lists(s)["data"] and {0x50000005} <= lists(s)["once"], lists(s)
    places, _, harmless = first_screen("Answers").partition("**Harmless answers.**")
    assert "it answers with `0x50000011`. In the answer: what the message itself brought, bits written in the code, something the contract works out." in harmless, harmless
    assert "**Operation `0x50000006`**" in places and "**this moves tokens**" in places and "**Operation `0x50000001`**" not in places, places


def tokens_moved(name: str, s: dict, proved: str, op: str, to: str, large: bool = True) -> None:
    """Of a contract that sends a TEP-74 `transfer` at anybody's word: what is proved of the rest stays proved, and the page says that tokens move, and that
    the message says how many and to whom."""
    # (path by path nothing is gathered of what lifts the conditions)
    assert s["answers"]["owner"] == ("proved" if large else "if") and s["answers"]["orders"] == "open" and s[proved] == "shown", s
    for lang, words in (("", ("**Not proved**: the tool could not confirm that it is safe. Look by hand at who can make it send `transfer` (moves tokens)",
                              "**this moves tokens**", "how many: out of the message", "to whom: out of the message")),
                        (".ru", ("**Не доказано**: инструмент не смог подтвердить, что это безопасно. Посмотрите руками, кто может заставить его отправить `transfer` (двигает жетоны)",
                                 "**это двигает жетоны**", "сколько: из сообщения", "кому: из сообщения"))):
        page = first_screen(name, lang).lower()
        assert all(x.lower() in page for x in (*words, op, *([to] if not lang else []))), page[:9000]


@test(full=True)
def standard_orders_of_anybody():
    s = standard("Orders", str(STANDARD / "orders.boc"))
    tokens_moved("Orders", s, "to", "0x10000006", "transfer, TEP-74", False)
    # that all goes to its own token wallet says little of its TON: the wallet gives what is left to whom the order names
    assert s["answers"]["ton"] == "open" or s["within"] == s["once"] == "shown", s


@test(full=True)
def standard_large_orders_of_anybody():
    s = standard("OrdersLarge", str(STANDARD / "orders.boc"), large=True)
    tokens_moved("OrdersLarge", s, "send", "0x10000006", "to an address of its data")


@test(full=True)
def standard_orders_of_the_owner():
    # the same with the owner asked first: nobody else makes it send, in both ways
    for name, large in (("OrdersOwner", False), ("OrdersOwnerLarge", True)):
        s = standard(name, str(STANDARD / "orders-owner.boc"), large=large)
        assert s["send"] == "shown" and s["answers"] == {**ALL_PROVED, "gas": "proved"} | ({} if large else {"ton": "if", "owner": "if"}), s["answers"]


@test(full=True)
def standard_orders_back_to_a_token_wallet():
    # whatever others make it send goes back to the one who wrote, that is proved; but a token wallet that brings a notice gets the order to send the tokens on.
    # They move by a message with no TON but those that came: "a stranger cannot take its TON" is proved, and says nothing of them
    for name, large, proved, words in (("OrdersBack", False, "back", "a stranger can write through another contract"),
                                       ("OrdersBackLarge", True, "send", "anybody could tell it of tokens that never came")):
        s = standard(name, str(STANDARD / "orders-back.boc"), large=large)
        ton, words_ = ("proved", "**No, proved**") if large else ("if", "**Proved, but only if** fees are not counted")
        assert s["answers"]["ton"] == ton and f"Can a stranger take its TON? | {words_}" in first_screen(name), s["answers"]
        tokens_moved(name, s, proved, "0x7362d09c", words, large)


@test(full=True)
def standard_orders_of_a_named_wallet():
    # only a wallet the data name makes it send, that is proved; and the wallet writes when anybody sends the contract tokens
    for name, large in (("OrdersNotice", False), ("OrdersNoticeLarge", True)):
        s = standard(name, str(STANDARD / "orders-notice.boc"), large=large)
        tokens_moved(name, s, "send", "0x7362d09c", "whoever sent them", large)


@test()
def standard_of_no_code_is_an_error():
    """A code that is not there, cannot be read or is no BOC is an error, at once, in both ways to follow a code; and so is a tool that cannot run: neither is `not proved`, and
    no page is written."""
    no_boc, out = WORK / "no.boc", WORK / "none"
    no_boc.write_text("te6 this is no bag of cells")
    for way in ("0", "1"):
        os.environ["STANDARD_LARGE"] = way
        try:
            for code, why in ((str(WORK / "missing.boc"), "No such file"), (str(no_boc), "no bag of cells"), (str(WORK), "directory"), ("b64:AAAA", "no bag of cells")):
                t0 = time.time()
                check(code, "--standard", "--name", "None", "--out", str(out / "None.lean"), code=2, want=("ERROR", why), never=("PROVED", "Traceback"))
                assert time.time() - t0 < 5 and not list(out.glob("*.standard*")), (code, list(out.glob("*")))
            # no lake: every run ends before it has looked at anything
            old = {k: os.environ[k] for k in ("PATH", "HOME")}
            os.environ.update(PATH="/nowhere", HOME=str(WORK / "nobody"))
            try:
                check(str(STANDARD / "guarded.boc"), "--standard", "--name", "NoLake", "--out", str(out / "NoLake.lean"), code=2, want=("ERROR", "the tool itself failed"), never=("NOT PROVED: no rule",))
            finally:
                os.environ.update(old)
            assert not list(out.glob("*.standard*")), list(out.glob("*"))
        finally:
            del os.environ["STANDARD_LARGE"]


@test()
def a_check_that_looked_at_nothing():
    """Which outcomes of a run say nothing of the contract, by its verdict."""
    sys.path.insert(0, str(HERE.parent))
    import verdict
    at = {"place": "cell code, bit 0: PUSH", "end": "no-rule", "text": "stopped, no rule takes the next step (the engine: x)"}
    lost = {**at, "place": None}
    v = lambda what, kind, paths=(): {"verdict": what, "cause": {"kind": kind, "text": "why"}, "paths": list(paths)}
    for x, failed in ((None, True), (v("ERROR", "usage"), True), (v("STOPPED", "checker"), True), (v("STOPPED", "memory"), True), (v("STOPPED", "no-rule", [lost, lost]), True),
                      (v("STOPPED", "timeout"), False), (v("STOPPED", "no-rule", [lost, at]), False), (v("NOT PROVED", "verify"), False), (v("PROVED", None), False)):
        assert (verdict.tool_failed(x, "a\nb") is not None) == failed, x


@test()
def standard_answers_say_no_more_than_the_rules():
    """The answers of made-up results: `proved` only of what the rules say."""
    sys.path[:0] = [str(HERE.parent), str(HERE.parent.parent / "contract-map")]
    import standard_page
    import words
    words.LANG = "en"
    owner = [[], 267]
    order = {"op": 0x0f8a7ea5, "to": "sender", "words": ["this moves tokens", ""]}
    tells = {"op": None, "to": "sender", "words": ["TON and nothing else", ""]}

    # what the engine would have found that lifts every condition: each sender is asked for the operation, nobody makes it pay
    sure = {"lost": [], "reads": {}, "unread": {}, "tosender": False, "gas": None, "fees": None, "destroy": None, "account": []}

    def result(rules: dict, orders: list, large: bool = False, seen: bool = True) -> dict:
        rs = {"data": [["sender", owner]], "code": [["sender", owner]], **rules}
        asked = [{"who": w, "what": what, "op": True, "n": 0} for who in rs.values() for w in who or [] for what in ("data", "send", "more", "back", "code")]
        return {"name": "Made", "fields": [{"place": owner, "kind": "addr"}, {"place": [[267], "coins"], "kind": "coins"}], "probe": {"complete": True, "large": large}, **({"evidence": {**sure, "asked": asked}} if seen else {}),
                "paths": [{"id": "op00000007", "op": 7, "kind": "internal", "quiet": False, "what": ["send"], "orders": orders}], "gas": [],
                "parts": [{"scope": "all", "proved": True, "codeFixed": False, "rules": [
                    {"topic": t, "name": t, "status": "NOT shown" if who is None else "shown", "who": who or [], "fresh": who or [], "paths": ["op00000007"] if who is None else []}
                    for t, who in rs.items()]}]}

    def verdicts(*a, **k) -> dict:
        return {x["topic"]: x["verdict"] for x in standard_page.answers(result(*a, **k))}
    named, anyone = [["sender", owner]], [["sender", owner], ["op", 7]]
    assert verdicts({"send": named}, [])["orders"] == "proved"
    assert verdicts({"send": []}, [])["orders"] == "proved"
    # nothing found that lifts them: every answer that trusts somebody has its conditions, and the one on TON does not count the fees
    blind = verdicts({"send": named}, [], seen=False)
    assert {k: blind[k] for k in ("ton", "orders", "code")} == dict.fromkeys(("ton", "orders", "code"), "if") and verdicts({"send": []}, [], seen=False)["orders"] == "proved", blind
    # one message with no more than came: the TON are safe, the tokens are not
    large = verdicts({"send": anyone, "within": named, "once": named}, [order], True)
    assert large["ton"] == "proved" and large["orders"] == "open", large
    # as far as seen it goes back: not proved in the way for large codes
    assert verdicts({"send": anyone, "within": named, "once": named}, [tells], True)["orders"] == "open"
    # the way for large codes: an operation that is in the list of the senders alone, and what it answers, is a harmless answer; not if it is in another list too, nor
    # if the answer moves something by a standard, or was not seen
    only = {"send": anyone, "within": named, "once": named, "back": named}
    unseen, number = {"op": "?", "to": "sender", "words": ["?", ""]}, {"op": 9, "to": "sender", "words": ["an operation of no standard", ""]}
    assert verdicts(only, [tells], True)["orders"] == "if"
    for rules, orders in ((only, [order]), (only, [unseen]), (only, [tells, order]), ({**only, "back": anyone}, [tells]), ({**only, "once": anyone}, [tells]), ({**only, "within": anyone}, [tells]), ({**only, "data": anyone}, [tells]),
                          ({**only, "code": anyone}, [tells]), ({**only, "back": None}, [tells]), ({**only, "data": [["anyInternal", None]]}, [tells])):
        a = next(x for x in standard_page.answers(result(rules, orders, True)) if x["topic"] == "orders")
        assert a["verdict"] == "open" and not a["answers"] and a["paths"] == ["op00000007"], (rules, orders, a)
    # an operation of no standard is no order by one, but what whoever wrote makes of it nobody knows: said apart, not `proved`
    a = next(x for x in standard_page.answers(result(only, [number], True)) if x["topic"] == "orders")
    assert a["verdict"] == "open" and a["answers"] == ["op00000007"] and not a["paths"], a
    # nothing from outside takes effect; but the code has an instruction that checks a signature in a way that is not followed: what is signed so may be in a message of another contract
    lone = lambda *more: {**result({}, []), **({"otherSignatures": ["P256_CHKSIGNU"]} if more else {})}
    for others, inside, verdict in (((), None, "proved"), ((1,), None, "unseen"), ((1,), "NOT shown", "unseen"), ((1,), "shown", "proved")):
        r = lone(*others)
        r["parts"][0]["rules"] += [{"topic": "external", "name": "ExternalMessages", "status": "shown", "who": [], "none": True, "paths": []}] + (
            [{"topic": "inside", "name": "InsideGuard", "status": inside, "who": [], "paths": [], "place": owner, "signed": True}] if inside else [])
        a = next(x for x in standard_page.answers(r) if x["topic"] == "replay")
        assert a["verdict"] == verdict, (others, inside, a)
    # back to the sender, proved: but an order to a token wallet that wrote is one
    back = {"send": None, "back": [], "within": [], "once": []}
    assert verdicts(back, [tells])["orders"] == "if" and verdicts(back, [order])["orders"] == "open" and verdicts(back, [])["orders"] == "open"
    for k in ("self", "bounced", "anyInternal", "anybody"):
        assert verdicts({"send": [["sender", owner], [k, None]] + ([["op", 7]] if k == "self" else [])}, [tells])["orders"] == "open", k
    # another contract of the same code whose data hold a field of these: as safe as the field; one with a free part is whoever deploys it
    twin = lambda *parts: [*named, ["siblingOf", ["code", [["lit", "0000"], *parts], []]]]
    other = [[267], "coins"]
    kept = {"topic": "field", "field": 1, "name": "Field1", "status": "shown", "who": named, "fresh": named, "paths": []}
    # (with nothing free it is a contract that is known, but what its code lets others ask for is not)
    for parts, fields, verdict in (([["field", owner]], [], "if"), ([["field", other]], [kept], "if"), ([["field", other]], [{**kept, "who": anyone}], "open"),
                                   ([["field", owner], ["addr"]], [], "open")):
        r = result({"data": anyone if fields else named, "send": twin(*parts)}, [], True)
        r["parts"][0]["rules"] += [*fields, {**kept, "field": 0, "name": "Field0"}]
        a = next(x for x in standard_page.answers(r) if x["topic"] == "orders")
        assert a["verdict"] == verdict, (parts, fields, a)
    # an owner in a reference of the data, which anybody may write anew, is no safe one because another address is
    inner = ["senderIn", [[0], [[], "msgAddr"]]]
    a = next(x for x in standard_page.answers(result({"data": anyone, "send": [*named, inner]}, [])) if x["topic"] == "owner")
    assert a["verdict"] == "open" and any("the references of the data" in t for t in a["text"]), a
    # a wallet the data name, which writes when anybody sends tokens
    r = result({"send": named}, [])
    r["probe"]["large"] = True
    r["paths"] = [{"id": "via0", "via": ["sender", owner], "kind": "internal", "quiet": False, "what": ["send"], "orders": [order]}]
    a = next(x for x in standard_page.answers(r) if x["topic"] == "orders")
    assert a["verdict"] == "open" and a["paths"] == ["via0"], a
    # an owner nobody else can change, and a balance that anybody can
    a = next(x for x in standard_page.answers(result({"data": None, "send": named}, [])) if x["topic"] == "owner")
    assert a["verdict"] == "open", a
    r = result({"data": None, "send": named}, [])
    r["parts"][0]["rules"] += [{"topic": "field", "field": 0, "name": "Field0", "status": "shown", "who": named, "fresh": named, "paths": []},
                               {"topic": "field", "field": 1, "name": "Field1", "status": "NOT shown", "who": [], "paths": ["op00000007"]}]
    a = next(x for x in standard_page.answers(r) if x["topic"] == "owner")
    assert a["verdict"] == "if" and "do not say who owns it" in a["remark"] and any("Who can change the other data, the tool could not confirm" in t and "`field1` (an amount)" in t for t in a["text"]) and "`field1` (an amount)" in a["remark"], a


@test()
def standard_an_answer_needs_more_than_its_rule():
    """What an answer rests on beside its theorem (standard_rests.py): each thing the engine did not find takes the `proved` away, by itself."""
    sys.path[:0] = [str(HERE.parent), str(HERE.parent.parent / "contract-map")]
    import standard_page
    import standard_rests as rests
    import words
    words.LANG = "en"
    owner, key, seqno, number = [[288], 267], [[32], 256], [[], 32], [[555], 32]
    sender, signer = ["sender", owner], ["signer", [key, ["after", 0]]]

    def answers(who=sender, seen: dict = {}, how: dict = {}, fresh: bool = True, data=None, counter=True, signed: bool | None = True, sig=None) -> dict:
        """The answers for a contract that obeys `who` alone, with everything found that lifts a condition but for `seen` (of the evidence) and `how` (of the messages of the sender)."""
        who = ["signer", [key, sig]] if sig else who
        rules = {"data": data or [who], "send": [who], "within": [who], "once": [who], "back": [who], "code": [who]}
        rs = [{"topic": t, "name": t, "status": "shown", "who": w, "fresh": w * fresh, "paths": []} for t, w in rules.items()]
        rs += [{"topic": "field", "field": i, "name": f"Field{i}", "status": "shown", "who": [who], "fresh": [who], "paths": []} for i in (0, 1)] if data else []
        rs += [{"topic": "external", "name": "external", "status": "shown", "who": [signer], "paths": []}, {"topic": "replay", "name": "replay", "status": "shown", "who": [], "paths": [], "place": seqno, "signed": signed}] if counter else [
            {"topic": "external", "name": "external", "status": "shown", "who": [], "idle": True, "paths": []}]
        evidence = {"lost": [], "reads": {"ext": []}, "unread": {}, "tosender": False, "gas": None, "fees": None, "destroy": None, "account": [],
                    "asked": [{"who": who, "what": w, "op": True, "n": 0, **how} for w in ("data", "send", "more", "back", "code")]} | seen
        r = {"name": "Made", "fields": [{"place": p, "kind": k} for p, k in ((owner, "addr"), (key, "bits"), (seqno, "int"), (number, "int"))], "probe": {"complete": True, "large": True}, "evidence": evidence,
             "paths": [{"id": "op00000007", "op": 7, "kind": "internal", "quiet": True, "what": ["data"], "sets": [["a number", ""]]}], "gas": [],
             "parts": [{"scope": "all", "proved": True, "codeFixed": False, "rules": rs}]}
        return {a["topic"]: a for a in standard_page.answers(r)}

    def verdicts(**k) -> list[str]:
        return [answers(**k)[t]["verdict"] for t in ("ton", "orders", "owner", "code", "replay")]
    all_ = ["proved"] * 5
    assert verdicts() == all_
    # an address: a message that bounced; one that is not asked for the operation
    assert verdicts(fresh=False) == ["open"] * 4 + ["proved"] and verdicts(how={"op": False}) == ["if"] * 4 + ["proved"] and verdicts(seen={"asked": []}) == ["if"] * 4 + ["proved"]
    assert "write" in answers(how={"op": False})["ton"]["remark"]
    # a key: the counter is not signed, or not known to be; none; another account of the key; a part that is not signed and is read, or may be
    assert verdicts(who=signer) == ["if"] * 4 + ["proved"] and "for no other account" in answers(who=signer)["ton"]["remark"]
    assert "same number in `field3`" in answers(who=signer, seen={"account": [number]})["ton"]["remark"]
    assert verdicts(who=signer, signed=False)[4] == "open" and verdicts(who=signer, signed=None)[4] == "if" and "twice" in answers(who=signer, signed=False)["code"]["remark"]
    read = lambda path, at, n: {"reads": {"ext": [{"path": path, "from": at, "exact": True, "n": n}]}}
    for sig, x, want in ((["ref", 0, 0], read([0], 0, 32), "if"), (["ref", 0, 0], read([], 0, 512), "if"), (["ref", 0, 0], read([], 512, 32), "open"), (["ref", 0, 0], read([1], 0, 32), "open"),
                         (["after", 0], read([1], 0, 32), "if"), (["after", 32], read([], 0, 32), "open"), (["last"], read([], 0, 32), "if"), (["ref", 0, 0], read([], 0, None), "open"),
                         (["ref", 0, 0], {"lost": ["ext"]}, "if")):
        assert verdicts(sig=sig, seen=x)[:4] == [want] * 4, (sig, x, verdicts(sig=sig, seen=x))
    assert not rests.unsigned(("bits", 0), read([], 512, 32)["reads"]["ext"][0]) and rests.unsigned(("bits", 0), read([0], 0, 32)["reads"]["ext"][0])
    # data that strangers change: whom it pays; the rent
    moved = answers(data=[sender, ["op", 7]])
    assert all(moved[t]["verdict"] == "if" and "strangers may change" in moved[t]["remark"] for t in ("ton", "orders", "owner", "code")) and "rent" in moved["ton"]["remark"], moved
    # gas and fees that a stranger makes it pay, an account he has deleted, a check that was not read
    by = {"ops": ["0x00000007"], "other": False}
    assert verdicts(seen={"gas": by}) == ["if"] + all_[1:] == verdicts(seen={"fees": by}) and verdicts(seen={"destroy": by}) == ["proved", "proved", "if", "proved", "proved"]
    assert verdicts(seen={"unread": {"int": ["a condition"]}}) == ["proved", "proved", "if", "proved", "proved"]
    # the count of the page
    one = lambda **k: standard_page.counted(list(answers(**k).values()))[0]
    assert one() == "**Proved: 5 of 6 answers.**" and one(how={"op": False}) == "**Proved: 1 of 6 answers.**"


@test()
def standard_says_proved_of_theorems_alone():
    """Every sentence the page may print as proved is in the table of tools/README.md with its theorem and what it does not say (standard_claims.py), as it is there; and no other sentence of the
    answers has the word but the labels and those that say what is not proved."""
    import ast
    sys.path[:0] = [str(HERE.parent), str(HERE.parent.parent / "contract-map")]
    import standard_claims
    readme = (HERE.parent.parent / "README.md").read_text()
    assert standard_claims.table() in readme and standard_claims.HEAD in readme, "the table of tools/README.md is not that of standard_claims.py"
    assert all(all(x) for x in standard_claims.CLAIMS.values()) and len({x[0] for x in standard_claims.CLAIMS.values()}) == len(standard_claims.CLAIMS)

    def text(e) -> str:
        """The English of a string of the source, its holes as `...`."""
        if isinstance(e, ast.Constant):
            return e.value if isinstance(e.value, str) else "..."
        if isinstance(e, ast.JoinedStr):
            return "".join(text(x) if isinstance(x, ast.Constant) else "..." for x in e.values)
        if isinstance(e, ast.BinOp):
            return text(e.left) + text(e.right)
        return "..."
    used, loose, inside = set(), [], set()
    for f in ("standard_answers.py", "standard_rests.py", "standard_names.py", "standard_page.py"):
        for c in ast.walk(ast.parse((HERE.parent / f).read_text())):
            name = c.func.id if isinstance(c, ast.Call) and isinstance(c.func, ast.Name) else ""
            if name in ("claim", "keyed"):
                used.add(c.args[0].value)
                inside |= {id(x) for x in ast.walk(c)}
            elif name == "T" and id(c) not in inside and re.search(r"(?<!ot )(?<!no )\b[Pp]roved\b", x := text(c.args[0])) and not any(x.startswith(w) for w in standard_claims.WORDS):
                loose.append(f"{f}:{c.lineno}: {x[:160]}")
    assert used == set(standard_claims.CLAIMS), used ^ set(standard_claims.CLAIMS)
    assert not loose, "said to be proved, and not in the table: " + "\n".join(loose)


@test()
def standard_first_screen_is_for_everybody():
    """A page read by somebody who does not program: how many answers are proved and the table first; an answer that is not proved says at once that this is no hole
    found, and what to look at; nothing says that a stranger can do what only was not seen checked; sentences short, places in the code and hashes among the details."""
    sys.path[:0] = [str(HERE.parent), str(HERE.parent.parent / "contract-map")]
    import standard_page
    owner, place = [[1], "msgAddr"], "(code.0.0.0.0.1.3.1.0:664)"
    said = {"orders": [["**Operation `0x00000007`**. The tool did not see the contract check who wrote. Then the contract sends:",
                        "**Операция `0x00000007`**. Инструмент не увидел проверки, кто пишет. Тогда контракт отправляет:"], ["back to the sender", "обратно отправителю"]]}
    rules = {"data": [["sender", owner]], "code": [["sender", owner]], "send": [["sender", owner], ["op", 7]], "within": [["sender", owner]], "once": [["sender", owner]]}
    r = {"name": "Made", "code": "b64:te6ccgEB", "hash": "ab" * 32, "seconds": 1, "notes": [], "dicts": {}, "invariant": "", "fields": [{"place": owner, "kind": "addr"}], "probe": {"complete": True, "large": True},
         "evidence": {"lost": [], "reads": {}, "unread": {}, "tosender": False, "gas": None, "fees": None, "destroy": None, "account": [],
                      "asked": [{"who": ["sender", owner], "what": w, "op": True, "n": 0} for w in ("data", "send", "more", "code")]},
         "paths": [{"id": "op00000007", "op": 7, "kind": "internal", "quiet": False, "what": ["send"], "orders": [{"op": 7, "to": "sender", "words": ["", ""]}], "wordsOf": said}],
         "pathWords": {"op00000007": [f"**Operation `0x00000007`**: sends back to the sender (`{place}`)", f"**Операция `0x00000007`**: отправляет обратно отправителю (`{place}`)"]},
         "gas": [{"topic": "pays", "name": "PaysOnlySigned", "status": "shown", "who": [], "paths": []}],
         "parts": [{"scope": "all", "proved": True, "codeFixed": False, "form": False, "module": "Made.lean", "rules": [
             *({"topic": t, "name": "Guarded." + t, "status": "shown", "who": who, "fresh": who, "paths": ["op00000007"] * (["op", 7] in who)} for t, who in rules.items()),
             {"topic": "external", "name": "Guarded.external", "status": "shown", "who": [], "none": True, "idle": True, "paths": []}]}]}
    for lang, count, no_hole, look in (("en", "**Proved: 5 of 6 answers.** Not proved: 1. This does not mean that holes were found", "This does not mean that a hole was found.", "**Look at the code by hand:**"),
                                       ("ru", "**Доказано ответов: 5 из 6.** Не доказано: 1. Это не значит, что найдены дыры", "Это не значит, что найдена дыра.", "**Посмотрите в коде руками:**")):
        page = standard_page.page(r, lang)
        first, rest = page.split("\n---\n")
        assert first.index(count) < first.index("|---|---|") < first.index(no_hole) < first.index(look) < first.index("`0x00000007`**"), first
        assert sum(l.startswith("| ") for l in first.splitlines()) == 7, first
        assert not any(x in first for x in (place, "ab" * 8, "Guarded", "a stranger can make", "a stranger can change", "может заставить его отправить сообщ", "посторонний может заставить")), first
        assert place in rest and "ab" * 32 in rest and "`Guarded.send`" in rest, rest
        long = [x for l in first.splitlines() for x in re.split(r"(?<=[.?!:]) ", l) if len(x) > 260]
        assert not long, long
        # with a condition: counted apart, the condition in the line of the table and under a heading of its own, before what is proved without one
        mine = standard_page.page(r | {"evidence": r["evidence"] | {"fees": {"ops": ["0x00000007"], "other": False}}}, lang).split("\n---\n")[0]
        few, row, head, rest = (("**Proved: 4 of 6 answers.** Proved under a condition: 1.", "| **Proved, but only if** fees are not counted: ", "## What is proved, but only under a condition", "## What is proved\n") if lang == "en" else
                                ("**Доказано ответов: 4 из 6.** Доказано с условием: 1.", "| **Доказано, но только если** комиссии не в счёт: ", "## Что доказано, но только с условием", "## Что доказано\n"))
        assert mine.index(few) < mine.index(row) < mine.index(head) < mine.index(rest), mine


@test()
def standard_large_words_of_a_log():
    """What the page of a large code says of the places its first run logs: a notice of tokens answered with `transfer`, one passed on by the wallet the data
    name, a balance that anybody changes."""
    sys.path[:0] = [str(HERE.parent), str(HERE.parent.parent / "contract-map")]
    import standard_large as large
    wallet = {"after": ["coins"], "part": "msgAddr"}
    body = lambda n=None, addr=False: {"n": n, "addr": addr, "of": "body"}
    transfer = {"amount": 0, "mode": 64, "deploys": False, "op": 0x0f8a7ea5, "fields": [body(64), body(4), body(), body(addr=True), body(addr=True), "0" * 6]}
    line = lambda what, op, who, **x: "[masters] " + json.dumps({"what": what, "kind": "int", "either": [], "facts": x.pop("facts", []), "place": "(code:1)", "fresh": True,
                                                                 "who": [{"op": op}, *who], **x})
    log = WORK / "words.masters.log"
    log.parent.mkdir(exist_ok=True)
    log.write_text("\n".join([
        line("send", 0x7362d09c, [], sent={**transfer, "to": "sender"}, carries=True),
        line("send", 0x7362d09c, [{"sender": wallet}], sent={**transfer, "to": {"path": [], "place": wallet}}, carries=False),
        line("data", 7, [], stays={"addrs": [["coins"]], "nums": [], "rest": None},
             new=[{"n": 4, "addr": False, "of": "computed"}, {"n": None, "addr": False, "of": "computed"}, {"n": None, "addr": True, "of": {"path": [], "place": wallet}}, ""])]))
    rs = large.records(log)
    for i, r in enumerate(rs):
        r.n = i
    place = (("coins",), "msgAddr")
    lists = {"data": [("op", 7)], "send": [("sender", place)], "more": [("sender", place)], "code": []}
    paths, _ = large.stranger_paths(rs, {**lists, "send": [("sender", place), ("op", 0x7362d09c)]}, [place])
    fake = next(p for p in paths if p["id"] == "op7362d09c")
    said = "\n".join(x[0] for x in fake["wordsOf"]["orders"])
    assert "back to the sender" in said and "**this moves tokens**" in said and "How many: out of the message. To whom: out of the message" in said, said
    assert "anybody could tell it of tokens that never came" in said and [o["op"] for o in fake["orders"]] == [0x0f8a7ea5], fake
    moved = next(p for p in paths if p["id"] == "op00000007")
    assert moved["sets"] == [("an amount at the start of the data", "сумму в начале данных")], moved
    # only the wallet: it writes when anybody sends the contract tokens
    paths, _ = large.stranger_paths([rs[1]], {**lists, "data": []}, [place])
    assert [p["id"] for p in paths] == ["via0"] and "anybody at all sending the contract tokens" in paths[0]["wordsOf"]["orders"][0][0], paths


@test(full=True)
def standard_wallet3():
    s = standard("Wallet3Std", WALLET3)
    want = {"external": "shown", "replay": "shown", "data": "shown", "field1": "shown", "field2": "shown", "send": "shown"}
    assert {k: s.get(k) for k in want} == want and s["r"]["codeFixed"], s
    # a signed message that fails after `ACCEPT` leaves the seqno: whoever repeats it burns the fees
    assert s["answers"] == {**WALLET_PATHS, "gas": "open"}, s["answers"]
    assert s["gas"] == ["shown", "shown"], s["gas"]


@test(full=True)
def standard_wallet3_accept_first():
    # `ACCEPT` before the checks: every rule on what takes effect holds, and anybody makes it pay
    s = standard("AcceptFirst", str(STANDARD / "wallet3-accept-first.boc"))
    assert s["external"] == s["replay"] == s["data"] == s["send"] == "shown" and s["r"]["codeFixed"], s
    assert s["gas"][0] == s["gas"][1] == "NOT shown" and s["answers"] == {**WALLET_PATHS, "gas": "open"}, s


@test(full=True)
def standard_wallet3_without_seqno():
    s = standard("NoSeqno", str(STANDARD / "wallet3-noseqno.boc"))
    assert s["external"] == s["data"] == s["send"] == "shown" and s["replay"] == "NOT shown", s
    assert s["answers"] == {**WALLET_PATHS, "replay": "open", "gas": "open"} and s["gas"] == ["shown"], s


@test(full=True)
def standard_large_wallet3():
    """The way for large codes says of a wallet what the other says: the counter guards what is signed (`Tx.CounterBy`), and who pays; and of its broken twins no more than that one."""
    want = {"external": "shown", "replay": "shown", "data": "shown", "send": "shown"}
    s = standard("Wallet3Large", WALLET3, large=True)
    assert {k: s.get(k) for k in want} == want and s["r"]["codeFixed"], s
    assert s["answers"] == {**WALLET, "gas": "open"} and s["gas"] == ["shown", "shown"], s
    assert "theorem no_replay" in (WORK / "Wallet3Large" / "Wallet3Large.lean").read_text()
    # `ACCEPT` before the checks: what takes effect carries the counter, and anybody makes it pay
    s = standard("AcceptFirstLarge", str(STANDARD / "wallet3-accept-first.boc"), large=True)
    assert s["replay"] == "shown" and s["gas"] == ["NOT shown", "NOT shown"] and s["answers"] == {**WALLET, "gas": "open"}, s
    # no counter
    s = standard("NoSeqnoLarge", str(STANDARD / "wallet3-noseqno.boc"), large=True)
    assert s["replay"] == "NOT shown" and s["answers"] == {**WALLET, "replay": "open", "gas": "open"} and s["gas"] == ["shown"], s


@test(full=True)
def standard_signatures_inside_are_not_passed_over():
    """A contract that takes nothing from outside the network and reads a signature in the message of another contract, with nothing against its being brought again: the replay is not proved, by
    neither way, whichever instruction checks the signature. (Path by path it was, for `CHKSIGNS`: the probe knew `CHKSIGNU` alone.)"""
    s = standard("ConfiguredPaths", str(STANDARD / "configured.boc"))
    assert s["external"] == "shown" and s["inside"] == "NOT shown" and s["answers"]["replay"] == "open", s
    for name, large in (("OtherwisePaths", False), ("Otherwise", True)):
        s = standard(name, str(STANDARD / "signed-otherwise.boc"), large=large)
        r = json.loads((WORK / name / f"{name}.standard.json").read_text())
        assert r["otherSignatures"] == ["P256_CHKSIGNU"] and s["external"] == "shown" and s["answers"]["replay"] != "proved", (name, r["otherSignatures"], s)
        assert large or "`P256_CHKSIGNU`" in first_screen(name), first_screen(name)


@test(full=True)
def standard_engine_first():
    """Nothing said of the way (`STANDARD_LARGE`), the engine is first whatever the size, and is enough where it follows every kind of transaction; a small code it does not is followed path
    by path."""
    code = str(STANDARD / "wallet3-noseqno.boc")
    want = {**WALLET, "replay": "open", "gas": "open"}
    check(code, "--standard", "--name", "First", "--out", str(WORK / "First" / "First.lean"), code=0, want=("PROVED",), never=("path by path",))
    r = json.loads((WORK / "First" / "First.standard.json").read_text())
    assert r["probe"].get("large") and r["answers"] == want, (r["probe"], r["answers"])
    # an engine that has followed nothing (in its place: the rest of the tool is as it is)
    sys.path[:0] = [str(HERE.parent), str(HERE.parent.parent / "contract-map")]
    import standard as std
    import standard_large as large
    real, asked = large.explore, []
    large.explore = lambda *a: asked.append(a) or {"probe": {"complete": False, "large": True, "stopped": {k: ["?"] for k in large.KINDS}, "seconds": 0}, "parts": [], "paths": [], "pathWords": {},
                                                   "fields": [], "notes": [], "hash": ""}
    try:
        (WORK / "Second").mkdir(exist_ok=True)
        assert std.run(code, None, (WORK / "Second").resolve(), "Second", [])
    finally:
        large.explore = real
    r = json.loads((WORK / "Second" / "Second.standard.json").read_text())
    assert len(asked) == 1 and not r["probe"].get("large") and r["answers"] == want | {"owner": "if"}, (r["probe"], r["answers"])


@test(full=True)
def standard_large_counter():
    """A signed order from outside or in the message of another contract, the counter in another place of each: both work once. Not if the second leaves the counter as it is, nor if
    anybody may set it back."""
    s = standard("Counter", str(STANDARD / "counter.boc"), large=True)
    assert s["replay"] == s["inside"] == "shown" and s["answers"]["replay"] == "proved", s
    at = {x["topic"]: (x["width"], x["body"]) for x in s["r"]["rules"] if x["topic"] in ("replay", "inside")}
    assert at == {"replay": (32, 512), "inside": (32, 608)}, at
    s = standard("CounterInside", str(STANDARD / "counter-inside.boc"), large=True)
    assert s["replay"] == "shown" and s["inside"] == "NOT shown" and s["answers"]["replay"] == "open", s
    s = standard("CounterReset", str(STANDARD / "counter-reset.boc"), large=True)
    assert s["replay"] == s["inside"] == "NOT shown" and s["answers"]["replay"] == "open", s


@test(full=True)
def standard_large_wallets():
    """The two codes most used in the network, wallets v5r1 and v4r2: what they do rests on a signature, and so on the key signing for this account alone; and the fees of a signed
    message that fails after the contract has agreed to pay."""
    # (the same key at another account; the list of extensions or plugins, which is said if it is in order; v5r1 can also be told to change its code, and lets its extensions write without a counter)
    for n, name, want in ((1, "WalletV5", {**WALLET, "owner": "if", "code": "if", "replay": "if"}), (2, "WalletV4", {**WALLET, "owner": "if"})):
        s = standard(name, corpus(n)[0], large=True)
        assert s["answers"] == {**want, "gas": "open"} and s["gas"] == ["shown", "shown"], (name, s["answers"], s["gas"])
        assert "signs for no other account with the same number in" in first_screen(name), first_screen(name)


@test()
def standard_counter_of_a_log():
    """Which number of the data is taken for the counter, from the ends of the runs as the engine logs them; what the rule asked is then proved or not."""
    sys.path[:0] = [str(HERE.parent), str(HERE.parent.parent / "contract-map")]
    import standard
    import standard_counter as counter
    import standard_large as large
    C = lambda after, w, q, grows=True, width=32: {"after": after, "width": width, "w": w, "q": q, "grows": grows}
    E = lambda kind, carried=(), kept=(), rest=None, same=False: {"kind": kind, "idle": False, "place": "(code:1)", "carried": list(carried), "kept": kept if kept is None else list(kept), "rest": rest, "same": same}
    log = WORK / "ends.masters.log"
    log.parent.mkdir(exist_ok=True)

    def found(*es: dict, inside: list = [], stopped: dict = {}, free: bool = False, signed: bool | None = False):
        log.write_text("\n".join("[ends] " + json.dumps(e) for e in es))
        who = [large.Record({"what": "inside", "kind": "int", "facts": [], "place": "?", "who": [w]} | ({} if signed is None else {"signed": signed})) for w in inside]
        rs = [large.Record({"what": "send", "kind": "int", "facts": [], "place": "?", "who": [], "free": "why"})] if free else []
        return counter.find(log, who, rs, stopped, large.choose, standard.lean_place, standard.lean_list, standard.lean_who)
    seqno, wallet = C([], 32, 64), C([32], 32, 32, False)
    ext = E("ext", [seqno, wallet], [[[], 32]])
    c = found(ext, E("int", kept=[[[], 320]]), inside=[{"op": 7}])
    assert c.c == ((), 32, 32, 64) and c.lean() == "-- contract-check: rule Tx.CounterBy ⟨[], .bits 32⟩ 32 64 32 64 [.op 7]\n", c.lean()
    # a number that is compared and stays, a run that carries none, one that was not followed, one let go of
    assert found(E("ext", [wallet])).bad and found(ext, E("ext")).bad and not found(ext, stopped={"int": ["?"]}).looked and not found(ext, free=True).looked
    # data that come out of a loop: asked; data that lose the counter, or whose first bits alone stay: not
    assert found(ext, E("int", kept=None)).c and found(ext, E("int", same=True)).c and found(ext, E("int", rest=[])).c
    assert found(ext, E("int")).bad and found(ext, E("int", kept=[[[], 31]])).bad and found(ext, E("int", rest=[33])).bad
    # inside other messages: at its own place in the body; one that carries it here and another there is not said, nor one signed without it
    assert found(ext, E("int", [C([], 32, 128)])).at == (32, 128)
    assert found(ext, E("int", [C([], 32, 128)]), E("int", [C([], 32, 96)])).who == [("anyInternal", None)]
    key = {"key": {"after": [64], "part": 256}, "sig": ["last"]}
    assert found(ext, E("int", kept=[[[], 32]]), inside=[key]).who == [("anyInternal", None)]
    # a run on whose way a signature was checked, whatever its conditions say of it, and one of which the log does not say whether: the relay that brings signed orders needs no counter
    assert all(found(ext, E("int", kept=[[[], 32]]), inside=[{"op": 7}], signed=x).who == [("anyInternal", None)] for x in (True, None))
    # is the number in what is signed? The signature before it, over another cell, at the end; of a part of the message nobody named signed nothing is known
    at = lambda *sig: [large.Record({"what": "send", "kind": "ext", "facts": [], "place": "?", "who": [{"key": {"after": [64], "part": 256}, "sig": list(sig)}] if sig else []})]
    assert [counter.within(at(*x), "ext", (32, 512)) for x in (("after", 0), ("after", 32), ("ref", 0, 0), ("last",), ())] == [True, False, False, True, None]
    # by which number of the data, in what is signed, a message says for which account it is; or by the address of this one
    pair, there = E("ext", [C([], 32, 512), C([32], 32, 544, False)]), lambda path, what: {"read": {"path": path, "from": 0, "exact": True, "n": 32}, "is": what}
    number = {"path": [], "place": {"after": [32], "part": 32}}
    assert counter.signed_for([ext], at("after", 0)) == ([], False) and counter.signed_for([pair], at("after", 0)) == ([((32,), 32)], False) == counter.signed_for([pair, E("int") | {"signed": False}], at("after", 0))
    assert counter.signed_for([pair, E("int") | {"signed": True}], at("after", 0)) == ([], False) == counter.signed_for([pair, E("ext")], at("after", 0))
    assert [counter.signed_for([E("ext") | {"for": [there(p, w)]}], at("ref", 0, 0)) for p, w in (([0], number), ([1], number), ([], number), ([0], "me"), ([1], "me"))] == [
        ([((32,), 32)], False), ([], False), ([], False), ([], True), ([], False)]
    # nothing from outside takes effect: the counter of what is signed inside; without one, that nothing from outside does is what is proved; and nothing is asked where nothing is signed
    c = found(E("int", [C([], 32, 128)]))
    assert not c.c and not c.none, "no signature was seen"
    c = found(E("int", kept=[[[], 32]]), inside=[key])
    assert c.none and c.lean() == "-- contract-check: rule Tx.CounterBy ⟨[], .bits 0⟩ 0 0 0 0 [.anyInternal]\n" and not c.pays(), c.lean()
    assert [(r.topic, r.status, r.lean) for r in c.rules(True, True, standard.Rule)] == [("external", "shown", "Tx.ExternalSigned []"), ("inside", "NOT shown", "")]
    assert [r.topic for r in c.rules(False, True, standard.Rule)] == ["inside"]
    c = found(E("int", [C([], 32, 128)]), E("int", kept=[[[], 32]]), inside=[key])
    assert c.c == ((), 32, 32, 128) and not c.none and c.who == [("anyInternal", None)], (c.c, c.who)
    # parts of the data that stay as one piece, or all from a bit on
    for after, width, kept, yes in (([64], 256, [[[], 320]], True), ([64], 256, [[[], 319]], False), ([], 32, [[[], 32]], True), ([267, "coins"], 8, [[[267], 32]], False), ([40], 8, [[[32], 16]], True),
                                    ([40], 9, [[[32], 16]], False)):
        assert counter.inside(after, width, kept) == yes, (after, width, kept)
    assert counter.follows([65], [33]) and counter.follows([33], [33]) and not counter.follows([32], [33]) and counter.follows(["coins", 8], ["coins"]) and not counter.follows([8], None)


def of_the_review(name: str):
    """A contract that does harm though its theorems hold (tests/words.py): the page does not say `proved` of it, or says beside it what is not covered."""
    def run():
        import importlib.util
        sys.modules.setdefault("run", sys.modules[__name__])
        spec = importlib.util.spec_from_file_location("words_of_the_review", HERE / "words.py")
        m = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(m)
        m.words(name)
    run.__name__ = f"standard_review_{name.replace('-', '_')}"
    return run


for _name in [*sorted(f.stem for f in (STANDARD / "words").glob("*.boc")), "wallet3"]:
    test(full=True)(of_the_review(_name))


@test()
def corpus_report_of_the_six_questions():
    """`tools/corpus/run.py report --tool standard`: every code with its share of the runs, by the answer to each question; answers out of the line of the run or of its page; what an answer
    that is not proved rests on; a run that did not end is no answer."""
    d = WORK / "report"
    (d / "pages" / "one").mkdir(parents=True)
    hs = [f"{i:08x}" + "0" * 56 for i in range(1, 5)]
    shares = (0.4, 0.3, 0.2, 0.1)
    (d / "corpus.jsonl").write_text("".join(json.dumps({"rank": i + 1, "hash": h, "share": x, "split": [1, 0, 0], "interfaces": [f"kind{i + 1}"]}) + "\n" for i, (h, x) in enumerate(zip(hs, shares))))
    (d / "libs.jsonl").write_text("")
    (d / "meta.json").write_text(json.dumps({"days": 1, "from": "a", "to": "b"}))
    q = lambda verdict, *paths: {"verdict": verdict, "paths": list(paths)}
    topics = ("ton", "orders", "owner", "code", "replay", "gas")
    page = {"questions": [{"topic": t, **q("proved")} for t in topics]}
    (d / "pages" / "one" / f"C{hs[0][:8]}.standard.json").write_text(json.dumps(page))
    line = lambda h, **x: "RESULT " + json.dumps({"hash": h, "kind": "int", "tool": "standard", "seconds": 10, "state": "complete", **x}) + "\n"
    answers = {**{t: ["proved", []] for t in topics}, "replay": ["unseen", []], "ton": ["open", ["what stops it"]], "code": ["if", ["what it needs"]]}
    (d / "a.log").write_text(line(hs[0]) + line(hs[1], answers=answers) + line(hs[2], state="time", seconds=3600))
    out = subprocess.run([sys.executable, str(REPO / "tools" / "corpus" / "run.py"), "report", "--corpus", str(d), "--tool", "standard", str(d), "--pages", str(d / "pages")],
                         text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    assert out.returncode == 0, out.stdout
    for want in ("| takes its TON | 40.0 | 0.0 | 30.0 | 0.0 | 20.0 | 10.0 |", "| uses a signed message twice | 40.0 | 0.0 | 0.0 | 30.0 | 20.0 | 10.0 |", "| replaces the code | 40.0 | 30.0 | 0.0 | 0.0 |", "All six are proved for 40.0 % of these runs",
                 "| what stops it | 30.0 |", "| kind3 | 20.00 | - | - | - | - | - | - | time, 3600 s |", "| kind4 | 10.00 |  |  |  |  |  |  | not run |"):
        assert want in out.stdout, (want, out.stdout)


BOOKS = EXAMPLES / "books"
# pool.tolk with one mistake each, and the statement of the books it breaks
POOL_TWINS = {
    "pool-swapceil": r"Share", "pool-burnceil": r"Share", "pool-burnforgot": r"Share", "pool-mixed": r"Share", "pool-mintforgot": r"Owed", "pool-nothing": r"Fair",
    "pool-anybody": r"Kept", "pool-unbooked": r"Kept"}


@test(full=True)
def books_of_a_pool():
    check(str(BOOKS / "pool.boc"), str(BOOKS / "pool-books.lean"), "--engine", "--engine-only", code=0, want=("PROVED", "axioms: propext"), never=("NOT PROVED",))


def books_twin(name: str, statement: str):
    def run():
        # each end names the statement that is not shown there: this one, and no other but where one follows from another's failure
        never = tuple(rf"{s} is not shown" for s in ("Kept", "Owed", "Share", "Fair") if s != statement and name != "pool-anybody")
        check(str(BOOKS / f"{name}.boc"), str(BOOKS / "pool-books.lean"), "--engine", "--engine-only", code=1,
              want=("NOT PROVED", rf"{statement} is not shown"), never=("path: stopped", *never))
    run.__name__ = f"books_refused_{name.replace('-', '_')}"
    return run


for _name, _statement in POOL_TWINS.items():
    test(full=True)(books_twin(_name, _statement))


@test(full=True)
def books_broken_by_a_run():
    # what is not proved of the twins is false of them: a run of the model breaks the very statement; of the sound pool none does
    for name, statement in {"pool": None, **POOL_TWINS}.items():
        out = subprocess.run([sys.executable, str(TOOL.parent / "books.py"), str(BOOKS / f"{name}.boc"), str(BOOKS / "pool-books.lean"), "--runs", "3000"],
                             cwd=REPO, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        broken = set(re.findall(r"^BROKEN (\w+)", out.stdout, re.M))
        want = {"Kept", "Owed"} if name == "pool-anybody" else {statement} - {None}
        assert out.returncode == (1 if statement else 0) and broken == want, f"{name}: broken {broken}, not {want}\n{out.stdout[-2500:]}"


def main() -> None:
    full = "--full" in sys.argv
    names = [a for a in sys.argv[1:] if not a.startswith("--")]
    failed = 0
    if none := [n for n in names if not any(n in name for name, _, _ in TESTS)]:
        sys.exit(f"no test of this name: {' '.join(none)}")
    for name, f, slow in TESTS:
        if (names and not any(n in name for n in names)) or (slow and not full and name not in names):
            continue
        t0 = time.time()
        try:
            f()
            print(f"ok   {name} ({time.time() - t0:.0f} s)", flush=True)
        except AssertionError as ex:
            failed += 1
            print(f"FAIL {name} ({time.time() - t0:.0f} s): {ex}", flush=True)
    if failed:
        print(f"{failed} test(s) failed")
        sys.exit(1)


if __name__ == "__main__":
    main()
