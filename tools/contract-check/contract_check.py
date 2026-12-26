#!/usr/bin/env python3
"""contract-check: prove an invariant of a contract's data over all transactions, or show where it breaks.

    contract-check <code> <Inv.lean> [--data BOC] [--name N] [--out FILE] [--wrap CMD] [--module M]
                   [--only KINDS] [--cut N] [--single] [--split] [--recheck] [--no-check]
                   [--timeout SECONDS] [--step-heartbeats N] [--max-steps N]
    contract-check <code> --precheck

`<code>` is the contract's code as a BOC: a file (binary, base64 or hex text), or any source of
`tools/boc2lean` (`list:tools/txoracle/contracts.txt#wallet3.code`, `b64:...`, `hex:...`).
`<Inv.lean>` is the only thing written by hand: the invariant `P` of the account's data (a
predicate on `Option Cell`), with the definitions it needs, and three comment lines that say what
to check:

    -- contract-check: invariant Stored key sub      (the predicate, applied to the parameters)
    -- contract-check: params (key sub : Nat)         (its parameters, as binders; optional; not `code`)
    -- contract-check: hints Data.encode, Data.WF    (simp lemmas and definitions to unfold; optional)
    -- contract-check: loop 5 Cleanup key            (a loop invariant; optional, any number of them)
    -- contract-check: code Signed key               (the code may change: see below; optional)
    -- contract-check: rule OnlyOwner key            (a rule on the transactions: below; any number)

The hints are what the run and the closers need to read the data: the definition that writes the
data as a cell (`Data.encode`, unfolded so that the run reads its fields), definitions to unfold in
the invariant (`Data.WF`), lemmas (decode/encode facts). Definitions to unfold only at the ends of
the paths, when the data a path leaves is compared with the invariant, are tagged in `Inv.lean`
with `attribute [check_close] ...` (TvmLean/Proofs/Check/Attr.lean): a data layout whose reads the
run takes from lemmas among the hints (`examples/storage.lean`).

A `loop k Q` line gives a loop invariant: at a loop head whose top `k` stack entries satisfy `Q`
(a predicate on `k` values, the deepest first, in which the parameters may appear), the loop rule
lets those entries change in any way that keeps `Q` (`check_loop_user`); a `Q` that also takes a
cell after the values is a predicate on them and the data `c4`, which the loop may then change as
well (a loop that sets the data); without one, or where none holds at the head, the invariant is
found by running the loop (TvmLean/Proofs/Check/AutoLoop.lean says of what form).

contract-check generates one Lean module (`--out`, default a temporary file) with

* the code as a cell literal (`tools/boc2lean`: `code`, its BOC, its hash, the `#guard` that the
  project's BOC reader reads the BOC as the literal);
* the contents of `Inv.lean` (its imports moved to the top);
* the runs of the code from every state the compute phase may start it from, one theorem per kind
  of transaction (`runs_ext`, `runs_extOld`, `runs_int`, `runs_intOld`, `runs_tt`, `runs_ttOld`: an
  external message, an internal message, tick-tock; global version from 4 and below): the first two
  from `runs_extAll`, the runs of any global version at once, proved by `ran_case [hints]`
  (TvmLean/Proofs/Check/Tactic.lean; an instruction of a later version splits the run where it does not
  know whether it has it), the others alike; with `--by-version` each of the six by itself, with
  `--single` one theorem `preserves` proved by `ran_preserves [hints]`;
* `preserves`: the obligation of `Reachable.code_fixed`, and `reachable`: for every shard account
  reachable by transactions under any configuration from start states and deployments that satisfy
  the invariant (the theorem's hypotheses `hstart` and `hdeploy`), an active account has the code
  `code` and data satisfying `P`:

      theorem reachable <params> {configRoot : Cell} {Init Start : Cell → Prop}
          (hstart : ∀ sa, Start sa → Good (fun code' data => code' = some code ∧ P data) sa)
          (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si →
            si.code = some code ∧ P si.data)
          {sa : Cell} (h : Reachable configRoot Init Start sa) :
          Good (fun code' data => code' = some code ∧ P data) sa

It checks the module (`lake env lean`, through the command `--wrap`, e.g. a memory cap; with
`--module M`, `lake build` of the module `M`, a root of the repository's libraries, where it writes
the module) and prints `PROVED` with the theorem, its axioms and the code's hash (hex and base64, to
compare with the account's in the network), or `NOT PROVED` (exit status 1) where a path ran to its end and
the invariant was not shown there, or `STOPPED` (3) with the cause where none did but some path was not
followed to its end (2: a usage error; `verdict.py` says it all, for programs, in `<out>.json`), with
every path not proved, for each kind of transaction: the code position of its last step (cell, bit,
instruction), its exit code, its path condition (the hypotheses of the path but those about the gas,
which are counted) and the goal left. A path is one of three things, counted apart:

* `stopped by a budget`: the run was not followed to its end, because a step took more than
  `--step-heartbeats`, the runs more than `--max-steps` steps or the check more than `--timeout`
  seconds: nothing is said of the invariant;
* `stopped, no rule takes the next step`: nor here;
* `the invariant is not shown at the end of this path`: the run ended there with data (or actions) of
  which the invariant could not be shown: it fails there, or the closers are too weak.

No run goes on without a bound: a step has the budget of `check.stepHeartbeats`, the check
`--timeout` seconds (default 14 hours: the longest example takes 7), after which the runs stop by
themselves and report the paths open, and are killed if they have not within 5 minutes, where they
stood reported; every 5 minutes a line says where each run stands.

What was proved is read from the compiled module by a program of its own (`Verify.lean`), not from the
checker's messages, which an Inv file can print too: every theorem is there, with the statement
generated here (whatever the Inv file has defined under the names it uses), on no axiom but
`propext`, `Classical.choice` and `Quot.sound`; also with `--only`. A module that has any declaration on `sorry`,
used by these theorems or not, is refused. `--recheck` sends the module's
declarations to the kernel once more (an Inv file can turn its check off). The binders of the
statements are renamed where the Inv file uses their names; the few names a parameter may not have
are refused.

`--data BOC`: the account's data now. That it satisfies the invariant, for some values of the
parameters, is proved first (`check_data_holds`, TvmLean/Proofs/Check/DataHolds.lean), and the
values are printed: the theorem speaks of accounts whose data satisfies the invariant and says
nothing, however true, of one whose data does not (an invariant that cannot hold is kept by any
code). Without `--data` a warning says so; with data not shown to satisfy it the exit status is 1.

`--as-library`: the account's code is the library cell of CODE. The theorem is of accounts whose code is `codeCell`
(`TvmLean.Tx.libraryCell code`) and of the transactions, of a global version from 9 on, whose library collections have CODE
itself or nothing under its hash (`TvmLean.Tx.ReachableWith (TvmLean.Tx.keptInLibrary code)`, TvmLean/Proofs/Tx/Libs.lean);
the verdict says what is assumed. The runs are those of CODE: the VM loads it before it starts, or commits nothing
(TvmLean/Proofs/Check/CodeCell.lean).

The runs of a message are stated for an ordinary message cell (`msg.special = false →`, which the
run's `CTOS` of the message needs): `Ran` records it of every compute phase of a transaction of the
model (TvmLean/Proofs/Tx/InMsg.lean: C++ refuses a special message cell before any phase), and
`preserves` comes from `ran_preserves_ord_of` (`ran_self_ord_of`, `ran_installs_ord_of` with `code`;
TvmLean/Proofs/Check/InMsg.lean); `reachable` is the same theorem (not with `--single`).

`--only runs_ext,runs_int,...`: only the runs of these kinds of transaction (no theorem over all
transactions: a quicker look at one kind). `--split`: the same theorems checked in parts, the six
runs (three, or six with `--by-version`) at once in processes of their own, `reachable` over them (`check_split`): in one module Lean
checks them one after another, since each run evaluates the code literal, a definition of that
module (TON Storage: its two runs of internal messages take nearly all the time). `--cut N`: cut the paths every N steps into auxiliary
theorems (`check.cut`, default 40; 0: no cut). `--single`: one theorem `preserves` by
`ran_preserves` instead of six. `--no-check`: only generate the module.

`--precheck`: before a proof, what of the code symbolic execution does not cover
(`tools/spec-coverage`): every code cell reachable from the code (implicit `JMPREF`, `PUSHCONT`,
`CALLREF`, `IF*REF`, the procedures of `DICTPUSHCONST`) disassembled by the model's decoder, each
instruction classified (a `vm_spec` lemma the run uses, the handler unfolded, not handled), and the
control-flow patterns of the code with their status; no `Inv.lean` needed, nothing is proved.

A contract whose code may change (`SETCODE`) says so with the line `code`:

* `code K`: `K` (applied to the parameters) is a predicate `Option Slice → Cell → Prop` on the body of
  the message (`none` for tick-tock) and a code: the runs are stated with the action lists `Acts (K
  (some body))` (`Acts (K none)` for tick-tock; TvmLean/Proofs/Tx/Acts.lean: the actions of the
  model's instructions, the last `SETCODE` installing a code that satisfies the condition, e.g. "the body
  is signed by the owner's key"), `preserves` collects them (`ran_installs_of`: the code
  that a run installs is `Installable K`, `K` of the body of some message or of tick-tock), and
  `reachable` is `ReachableWhile.good_codes` (TvmLean/Proofs/Tx/Upgrade.lean): in every shard account
  reachable by transactions while the code is `code`, an active account with the code `code` has
  data satisfying the invariant, and an active account has the code `code` or an `Installable K` one
  (what an installed code does is not checked);
* `code self`: the last `SETCODE` of a run installs `code` itself (`Acts (· = code)`; of a contract that installs what
  `MYCODE` gives, which is the account's code, with a line `rule`: the runs then know the environment): `reachable` is
  `Reachable.code_self`, the statement of a code that never changes.

A `rule R` line states a rule on the transactions, not only on the data: `R` (applied to the parameters) is a
predicate `Tx.Env → Cell → Cell → Cell → Prop` on what the contract sees of the transaction (`e : Env`,
TvmLean/Proofs/Tx/Env.lean: `e.kind`, the sender `e.sender`, `e.info`, `e.body`, `e.value`, `e.balance`, `e.now`, `e.gv`,
...), the data before (the empty cell if the account has none), and the data and the action list the run commits;
`Layout.At`, `Layout.Changes` (TvmLean/Proofs/Layout/Change.lean) speak of the data by its fields, and
`Tx.Sent e actions o` (TvmLean/Proofs/Tx/OutMsg.lean) of a message `o` the actions send. The runs are then stated in the environment
(`RunsRule`, proved by `ran_rule`, TvmLean/Proofs/Check/Rules.lean), and besides `reachable` the module has `obeys`
and `obeys_tickTock` (`TvmLean.Tx.Obeys`, TvmLean/Proofs/Tx/Rules.lean): every transaction from a reachable shard
account either applies no committed run (code and data as they were, no message but the bounce) or applies a
committed run in the environment of that very message, of which the rules hold. A path where a rule is not shown is
reported with the rule's name. With a line `code K`, `obeys` is of the transactions while the code is `code`
(`ReachableWhile`). Not with `--single`.

`--standard` asks for no Inv file: the rules for any contract, their places in the data found by running the code (standard.py).

The modules under TvmLean/Proofs/Check/Contracts/ were generated by it (`--out` there).
"""

from __future__ import annotations

import argparse
import base64
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import textwrap
import time
import traceback
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
sys.path.insert(0, str(REPO / "tools" / "boc2lean"))
import boc2lean  # noqa: E402
import verdict as verdicts  # noqa: E402

KINDS = [
    ("runs_ext", "computePhaseStack bal val msg body true", "(4 ≤ ·)", "∀ bal val msg body,",
     "an external message, global version from 4"),
    ("runs_extOld", "computePhaseStack bal val msg body true", "(· < 4)", "∀ bal val msg body,",
     "an external message, global version below 4"),
    ("runs_int", "computePhaseStack bal val msg body false", "(4 ≤ ·)", "∀ bal val msg body,",
     "an internal message, global version from 4"),
    ("runs_intOld", "computePhaseStack bal val msg body false", "(· < 4)", "∀ bal val msg body,",
     "an internal message, global version below 4"),
    ("runs_tt", "tickTockStack bal addr tock", "(4 ≤ ·)", "∀ bal addr tock,",
     "tick-tock, global version from 4"),
    ("runs_ttOld", "tickTockStack bal addr tock", "(· < 4)", "∀ bal addr tock,",
     "tick-tock, global version below 4"),
]

# the kinds of transaction of `RunsRule` (the runs of a contract with rules)
RULE_KINDS = {"runs_ext": "(· = .external)", "runs_extOld": "(· = .external)", "runs_int": "(· = .internal)",
              "runs_intOld": "(· = .internal)", "runs_tt": "TvmLean.Check.TickTock",
              "runs_ttOld": "TvmLean.Check.TickTock"}

DIRECTIVE = re.compile(r"^\s*--\s*contract-check:\s*(\w+)\s*(.*?)\s*$")
DIRECTIVES = ("invariant", "params", "hints", "loop", "code", "rule", "payer")

# the axioms are read by this program from the compiled module, not from the checker's messages
VERIFY = HERE / "Verify.lean"

# names a parameter of the invariant may not have: `code`, `some`, `none` occur in the generated
# statements; the tactics tell the gas of a run by the names `gl`, `gm`, `gc`
RESERVED = {
    "code": "the code of the contract", "codeCell": "the code cell of the account", "some": "of `Option`", "none": "of `Option`",
    "TvmLean": "the project's namespace", "gl": "the gas limit of a run", "gm": "the maximal gas of a run",
    "gc": "the gas credit of a run"}

# the binders of the generated statements: each renamed if the Inv file uses the name (`Names`)
BINDERS = ("bal", "val", "msg", "body", "addr", "tock", "data", "c4", "c5", "c", "configRoot", "Init", "Start",
           "hstart", "hdeploy", "sa", "si", "h", "code'", "hcode", "hc",
           # of a contract with rules
           "e", "old", "inMsg", "isTock", "now", "lt", "seed", "libs", "prevBlocks", "tx", "acc", "he", "hdep", "tf",
           "sl", "cfg", "wc", "t₀", "t'", "h1", "hdep1", "hdep2", "hash", "hh", "hg", "lt'", "lt2", "sa'", "now'", "seed'",
           "libs'", "prevBlocks'", "acc'", "hlib")

# the constants in the statements of a contract with rules (`rule_tail`), with their namespaces: a definition of the
# Inv file may have the short name
RULE_NAMES = {n: "TvmLean.Tx." for n in (
    "Good", "Reader", "Account", "Reachable", "KeepsRule", "emulate", "emulateTickTock", "EmulateFinal", "DeployOK",
    "msgEnv", "tickTockEnv", "configOf", "StartsFrom", "EmulateRun", "TickTockRun", "Obeys", "ReachableWhile",
    "CodeOrInstalled", "LibsOf", "keptInLibrary", "ReachableWith", "ReachableWhileWith", "KeepsRuleWith", "TickTockFinal",
    "RunsCode.library", "RunsCode.self",
    "Accepts", "AcceptsWith", "NoDeploy", "shardAccountCell")}
RULE_NAMES |= {n: "TvmLean." for n in ("Cell", "Value", "BitString")}
RULE_NAMES |= {n: "TvmLean.Check." for n in ("keepsRule_of", "noCode_of", "keepsRuleFor_of")}

# seconds a check may take without `--timeout` (of the examples, highload wallet v2 takes the longest,
# 25 600 s), what it has after that to report and end by itself, and between two lines that say where
# the runs stand
DEFAULT_TIMEOUT = 14 * 3600
GRACE = 300
REPORT_EVERY = 300


# where the verdict goes for programs (`--verdict`), once the arguments are read
VERDICT_FILE: list[Path] = []


def die(msg: str) -> None:
    """A usage error: status 2 (`verdict.STATUS`)."""
    print(f"contract-check: ERROR: {msg}", file=sys.stderr)
    for f in VERDICT_FILE:
        write_verdict(f, {"verdict": "ERROR", "cause": {"kind": "usage", "text": msg}, "paths": []})
    sys.exit(2)


def write_verdict(f: Path, fields: dict) -> None:
    """The verdict as one JSON object (`verdict.py` has its fields)."""
    f.write_text(json.dumps({"format": 1} | fields, indent=1, ensure_ascii=False) + "\n")


class Names:
    """The binders of the generated statements, renamed (`h'`) where the parameters, the invariant or
    the condition on new code use the name: `(P) data` under `∀ data` must not catch a `data` of `P`."""

    def __init__(self, *texts: str):
        used = set()
        for t in texts:
            for ident in re.findall(r"[^\W\d][\w'!?₀-₉]*(?:\.[^\W\d][\w'!?₀-₉]*)*", t):
                used.add(ident)
                used.add(ident.split(".")[0])
        self.of = {}
        for b in BINDERS:
            n = b
            while n in used:
                n += "'"
            used.add(n)
            self.of[b] = n

    def __call__(self, text: str) -> str:
        """`text` with every `«b»` replaced by the name of the binder `b`."""
        return re.sub(r"«([^«»]+)»", lambda m: self.of[m.group(1)], text)


def parse_inv(text: str) -> tuple[list[str], str, dict[str, str]]:
    """The imports, the rest of the file and the directives of an Inv.lean."""
    imports, body, directives = [], [], {}
    in_header = True
    for line in text.splitlines():
        m = DIRECTIVE.match(line)
        if m:
            if m.group(1) not in DIRECTIVES:
                die(f"unknown line `-- contract-check: {m.group(1)}` in the Inv file (known: {', '.join(DIRECTIVES)})")
            if m.group(1) in ("loop", "rule", "payer"):
                directives.setdefault(m.group(1) + "s", []).append(m.group(2).strip())
            else:
                directives[m.group(1)] = m.group(2)
            continue
        if in_header and line.startswith("import "):
            imports.append(line.strip())
            continue
        if line.strip() and not line.startswith("--"):
            in_header = False
        body.append(line)
    if "invariant" not in directives:
        die("the Inv file has no line `-- contract-check: invariant <predicate>`")
    return imports, "\n".join(body).strip() + "\n", directives


def binder_groups(params: str) -> list[tuple[list[str], str, str]]:
    """The binders `(a b : T) {c : U} [d : V]`: of each group its names, its type and its bracket."""
    groups, depth, start = [], 0, 0
    close = {"(": ")", "{": "}", "[": "]"}
    for i, ch in enumerate(params):
        if ch in "({[":
            if depth == 0:
                start = i
            depth += 1
        elif ch in ")}]":
            depth -= 1
            if depth == 0:
                if params[i] != close[params[start]] or ":" not in params[start + 1:i]:
                    die(f"the parameters are binders `(a b : T)`, not `{params[start:i + 1]}`")
                names, ty = params[start + 1:i].split(":", 1)
                groups.append((names.split(), ty.strip(), params[start]))
        elif depth == 0 and not ch.isspace():
            die(f"the parameters are binders `(a b : T) ...`, not `{params}`")
    if depth != 0:
        die(f"unbalanced brackets in the parameters `{params}`")
    return groups


def binder_names(params: str) -> list[str]:
    """The names bound by binders `(a b : T) {c : U} [d : V]`."""
    return [n for names, _, _ in binder_groups(params) for n in names]


def cell_literal(source: str, name: str, what: str) -> tuple[str, str, bytes]:
    """The cell literal of a BOC (`<name>`, its BOC, hash and `#guard`), the source's description and
    the representation hash of the cell."""
    if not re.match(r"^(list|file|b64|hex):", source):
        source = "file:" + source
    try:
        boc = boc2lean.load_source(source)
        cells, roots = boc2lean.parse_boc(boc)
    except (Exception, SystemExit) as ex:  # (`load_source` exits on a source it does not know)
        shown = source if len(source) < 200 else source[:80] + "..."
        die(f"{what}: no bag of cells in `{shown}`: {ex or type(ex).__name__}")
    em = boc2lean.Emitter(name, cells, roots[0])
    root = cells[roots[0]]
    h = boc2lean.repr_hash(root)
    shown = source if len(source) < 200 else source[:80] + "..."
    parts = [
        em.defs(),
        # (a literal of thousands of bytes needs more recursion than Lean allows by default)
        # (23000 bytes written out took more than the 200000 heartbeats of a declaration)
        f"set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n/-- The BOC of the {what} (`{shown}`). -/\n"
        f"def {name}Boc : ByteArray :=\n  ⟨{boc2lean.byte_array(boc, '  ')}⟩\n",
        f"/-- The representation hash of the {what}, computed by `tools/boc2lean/boc2lean.py` from the BOC. -/\n"
        f"def {name}Hash : Array UInt8 :=\n  {boc2lean.byte_array(h, '  ')}\n",
        "-- the project's BOC reader reads the BOC as exactly the literal\n"
        f"#guard match stdBocDeserializeMulti {name}Boc with\n"
        f"  | .ok roots => roots[0]?.any (· == {name})\n"
        "  | .error _ => false\n",
    ]
    return "\n".join(parts), source, h


def generate(args: argparse.Namespace) -> tuple[str, str, dict]:
    """The module's text, its namespace, and its parts for `--split`: `common` (the imports, the
    code, the invariant, the fast twins), `open` (what each module of runs opens), `runs` (the
    theorem of each kind) and `tail` (`preserves`, `reachable`, the axioms)."""
    inv_text = Path(args.inv).read_text()
    imports, inv_body, d = parse_inv(inv_text)
    name = args.name or re.sub(r"[^A-Za-z0-9]", "", Path(args.inv).stem.title()) or "Contract"
    ns = f"TvmLean.Contracts.Checked.{name}"
    lit, source, code_hash = cell_literal(args.code, "code", "code")
    library = args.as_library
    # the account's code cell, and what is assumed of what the VM is given (`keptInLibrary`)
    cell, lib_with = ("codeCell", " (TvmLean.Tx.keptInLibrary code)") if library else ("code", "")
    params = d.get("params", "")
    pnames = binder_names(params)
    for n in pnames:
        if n in RESERVED or n in {k[0] for k in KINDS} | {all_versions(k[0]) for k in KINDS} | {"preserves", "reachable", "codeBoc", "codeHash", "codeCell"}:
            die(f"a parameter of the invariant may not be named `{n}`"
                f" ({RESERVED.get(n, 'a name of the generated module')}): rename it in the Inv file")
    P = d["invariant"]
    N = Names(params, P, d.get("code", ""), *d.get("rules", []))
    hints = d.get("hints", "")
    loops = ""
    for spec in d.get("loops", []):
        km = re.match(r"(\d+)\s+(.+)$", spec)
        if not km:
            die(f"a loop line is `loop <k> <predicate>`, not `{spec}`")
        loops += f" (loop {km.group(1)} := {km.group(2)})"
    papp = " ".join(pnames)
    try:
        inv_rel = os.path.relpath(Path(args.inv).resolve(), REPO)
    except ValueError:
        inv_rel = args.inv
    if inv_rel.startswith(".."):
        inv_rel = Path(args.inv).name
    header_imports = ["import TvmLean.Boc", "import TvmLean.Proofs.Contracts.CellLiteral",
                      "import TvmLean.Proofs.Check.Tactic", "import TvmLean.Proofs.Check.Framed",
                      "import TvmLean.Proofs.Check.Loops"]
    if not args.single:
        # the runs of a message from an ordinary message cell (TvmLean/Proofs/Check/InMsg.lean)
        header_imports.append("import TvmLean.Proofs.Check.InMsg")
        # a stack a step leaves as a fold (REVERSE)
        header_imports.append("import TvmLean.Proofs.Check.StackNorm")
        # the slice after a message address, the cell it reads moved forward
        header_imports.append("import TvmLean.Proofs.Check.MsgAddr")
        # builders as structure instances
        header_imports.append("import TvmLean.Proofs.Check.BuilderNorm")
        # the steps by the specifications of the instructions, without `simp` over the goal
        header_imports.append("import TvmLean.Proofs.Check.FastStep")
        # the constant bits of the code written out (opcodes, parts of messages)
        header_imports.append("import TvmLean.Proofs.Check.CodeBits")
        # the layout of the data, found by the run
        header_imports.append("import TvmLean.Proofs.Check.Layout")
        # what every value of a dictionary of the data satisfies
        header_imports.append("import TvmLean.Proofs.Check.DictVals")
        # any slice (a message) read by a layout too
        header_imports.append("import TvmLean.Proofs.Check.SliceView")
        # a cut counted from the end of it (a signature at the end of a request)
        header_imports.append("import TvmLean.Proofs.Check.TailView")
        # the numbers of `AND` and `OR` of flags, an integer field read back
        header_imports.append("import TvmLean.Proofs.Check.Flags")
        # the invariants of loops, found by running them
        header_imports.append("import TvmLean.Proofs.Check.AutoLoop")
    # rules on the transactions (`rule R`): the runs in the environment of the transaction
    rules = d.get("rules", [])
    if args.engine:
        # the runs evaluated by the kernel, what has no rule there by the steps of `ran_case`
        header_imports.append("import TvmLean.Proofs.Engine.Rule" if rules else "import TvmLean.Proofs.Engine.Case")
        if args.single:
            die("--engine is not available with --single")
    if rules or d.get("payers"):
        header_imports.append("import TvmLean.Proofs.Check.Rules")
        if args.only:
            header_imports.append("import TvmLean.Proofs.Check.KindRules")
        if "Tx." in " ".join(rules + d.get("payers", [])) or re.search(r"\bTx\.(ExternalSigned|CounterGuard|FieldKept|RestKept|DataKept|Sends\w+|CodeBy)\b", inv_body):
            # the rules for any contract
            header_imports.append("import TvmLean.Proofs.Check.Standard")
        if args.single:
            die("the line `rule` is not available with --single")
    rule_fun = N("(fun «e» «old» «c4» «c5» => ") + " ∧ ".join(f"({r}) " + N("«e» «old» «c4» «c5»") for r in rules) + ")"
    # the code may change (`code K` or `code self`): the action lists `Acts`
    code_k = d.get("code")
    if code_k is not None:
        header_imports.append("import TvmLean.Proofs.Check.Upgrade")
        if args.single:
            die("--single is not available with the line `code`")
    if library:
        # a code kept in a library
        header_imports.append("import TvmLean.Proofs.Tx.CodeCell")
    for imp in imports:
        if imp not in header_imports:
            header_imports.append(imp)
    out_rel = "<this file>"
    if args.out:
        rel = os.path.relpath(Path(args.out).resolve(), REPO)
        if not rel.startswith(".."):
            out_rel = rel
    extra = []
    if args.only:
        extra.append(f"--only {args.only}")
    if args.cut is not None:
        extra.append(f"--cut {args.cut}")
    if args.single:
        extra.append("--single")
    if library:
        extra.append("--as-library")
    if args.engine:
        extra.append("--engine-only" if args.engine_only else "--engine")
    cmd = " \\\n      ".join([f"tools/contract-check/contract-check {source}",
                                f"{inv_rel} --name {name}", " ".join(extra + [f"--out {out_rel}"])])
    out: list[str] = []
    joined = lambda first=0: "\n".join(map(library_docs, out[first:]) if library else out[first:])
    out.append("\n".join(header_imports) + "\n")
    fill = lambda t: textwrap.fill(t, 100, break_on_hyphens=False, break_long_words=False)
    gen = fill(f"Generated by `tools/contract-check` from `{source}` and `{inv_rel}`; do not edit, run again:")
    what = fill(f"`reachable`: under any configuration, from start states and deployments whose accounts have "
                f"the code `code` and data satisfying `{P}`, every shard account reachable by transactions "
                "(any messages, times, random seeds, libraries, tick-tock) has, when active, the code `code` "
                f"and data satisfying `{P}`. Its obligation (`preserves`, "
                "`TvmLean.Tx.Reachable.code_fixed`) is proved by running the code (`ran_case`, "
                "TvmLean/Proofs/Check/Tactic.lean) from every state the compute phase may start it from, "
                "one theorem per kind of transaction; nothing in this module is about the contract but the "
                "code literal and the invariant.")
    if code_k == "self":
        what = fill(f"`reachable`: under any configuration, from start states and deployments whose accounts have "
                    f"the code `code` and data satisfying `{P}`, every shard account reachable by transactions "
                    "has, when active, the code `code` and data satisfying it: the code changes only to itself "
                    "(the last `SETCODE` of a run installs `code`, `TvmLean.Tx.Reachable.code_self`). The runs are proved "
                    "by `ran_case`, one theorem per kind of transaction, with the action lists `Acts (· = code)`.")
    elif code_k is not None:
        what = fill(f"The code may change: a committed run installs (the last `SETCODE` of its actions) a code satisfying "
                    f"`{code_k}` for the body of the message (`none` for tick-tock; the runs, one theorem per kind "
                    f"of transaction, with the action lists `Acts`, proved by `ran_case`). `reachable`: under any "
                    "configuration, from start states and deployments whose accounts have, with the code `code`, "
                    f"data satisfying `{P}`, in every shard account reachable by transactions while the code is "
                    f"`code` (`TvmLean.Tx.ReachableWhile.good_codes`) an active account with the code `code` has "
                    f"data satisfying `{P}`, and an active account has the code `code` or a code that "
                    f"`{code_k}` admits for the body of some message (`Installable`). Nothing in this module is "
                    "about the contract but the code literal, the invariant and the condition on new code.")
    if rules:
        what = fill(f"`reachable`: under any configuration, from start states and deployments whose accounts have "
                    f"the code `code` and data satisfying `{P}`, every shard account reachable by transactions "
                    f"has, when active, the code `code` and data satisfying it. `obeys`, `obeys_tickTock`: every "
                    "transaction from such a shard account obeys the rules " + ", ".join(f"`{r}`" for r in rules) +
                    " (`TvmLean.Tx.Obeys`): either no committed run took effect (code and data as they were, no "
                    "message but the bounce), or its data and messages are those of a committed run in the "
                    "environment of that very message, of which the rules hold. The obligation (`keepsRule`, "
                    "`TvmLean.Tx.KeepsRule`) is proved by running the code (`ran_rule`, "
                    "TvmLean/Proofs/Check/Rules.lean) in every environment, one theorem per kind of transaction; "
                    "nothing in this module is about the contract but the code literal, the invariant and the rules.")
        if code_k is not None and code_k != "self":
            what += "\n\n" + fill(f"The code may change: a committed run installs (the last `SETCODE` of its actions) a code satisfying `{code_k}` "
                                  "for the body of the message, and both are of the transactions followed while the code is "
                                  "`code` (`TvmLean.Tx.ReachableWhile`).")
    if library:
        what += "\n\n" + fill("The code of the account is not `code` but its library cell `codeCell` (`0x02` and the hash of `code`), "
                              "and the VM runs what the libraries of the transaction have under this hash. Assumed: "
                              f"{'; '.join(assumed_libraries(code_hash))}: `TvmLean.Tx.keptInLibrary code` of what the VM is given "
                              "(`TvmLean.Tx.LibsOf`: the version, the masterchain's public libraries, the account's own, those of "
                              "the message's `StateInit`), a premise of each step of `TvmLean.Tx.ReachableWith`. Where it is absent the "
                              "run fails and commits nothing, which is proved.")
    out.append(f"""/-!
# {name}: an invariant of the data over all transactions

{gen}

    {cmd}

{what}
-/
""")
    out.append(f"namespace {ns}\n\nopen TvmLean\n")
    out.append("/-! ## The code -/\n")
    out.append(lit)
    if library:
        out.append("""-- the hash the library cell below holds is that of the BOC
#guard code.hashBytes == codeHash

/-- **The code cell of the account**: the library cell of `code`, `0x02` and its representation hash. -/
def codeCell : Cell := TvmLean.Tx.libraryCell code
""")
    out.append(f"/-! ## The invariant (`{inv_rel}`) -/\n")
    out.append(inv_body)
    out.append(f"end {ns}\n")
    out.append("-- the fast twins of the code's literal, for the closed facts of its runs (`vm.fastFacts`)\n"
               f"set_option Elab.async false in\nfast_twin {ns}.code\n")
    parts: dict = {"common": "\n".join(out), "runs": {}, "imports": header_imports, "inv": inv_body, "P": P,
                   "hints": hints, "groups": binder_groups(params), "params": len(pnames), "code_hash": code_hash,
                   "name": name, "rules": bool(rules)}
    parts["open"] = f"namespace {ns}\n\nopen TvmLean TvmLean.Tx TvmLean.Check\n\nset_option vm.fastFacts true\n"
    out.append(parts["open"])
    pbind = (" " + params) if params else ""
    Pfull = f"({P})"
    # the premises of the obligation, and of a conclusion about the account (the constants by their
    # full names: a definition of the Inv file may have the short one)
    ran_of = f"TvmLean.Tx.RanWith{lib_with}" if library else "TvmLean.Tx.Ran"
    prem = N(f"∀ «data» «c4» «c5», {Pfull} «data» → {ran_of} {cell} «data» «c4» «c5»")
    hdeploy = N(f"""(«hdeploy» : ∀ «c» «si», «Init» «c» →
      TvmLean.Tx.Reader.runExact TvmLean.Tx.Account.Reader.stateInit «c» = some «si» →
      «si».code = some {cell} ∧ {Pfull} «si».data)""")
    states = N("{«configRoot» : TvmLean.Cell} {«Init» «Start» : TvmLean.Cell → Prop}")
    if args.single:
        out.append(f"""set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **Every committed run keeps the invariant** (the obligation of `Reachable.code_fixed`). -/
theorem preserves{pbind} : {prem} →
    {Pfull} (some {N("«c4»")}) ∧ ∀ {N("«c»")}, ¬TvmLean.Tx.ActionIn {N("«c5»")} (.setCode {N("«c»")}) := by
  ran_preserves [{hints}]{loops}
""")
    else:
        out.append("/-! ## The runs, one theorem per kind of transaction -/\n")
        only = set(only_kinds(args)) if args.only else None
        cut_opt = f"\nset_option check.cut {args.cut} in" if args.cut is not None else ""
        if args.progress:
            cut_opt += "\nset_option check.progress true in"
        if args.no_fast:
            cut_opt += "\nset_option check.fastStep false in"
        if args.engine_only:
            cut_opt += "\nset_option engine.fallback false in"
        if args.max_steps is not None:
            cut_opt += f"\nset_option check.maxSteps {args.max_steps} in"
        if args.step_heartbeats is not None:
            cut_opt += f"\nset_option check.stepHeartbeats {args.step_heartbeats} in"
        if args.rule_seconds is not None:
            cut_opt += f"\nset_option check.ruleTime {args.rule_seconds * 1000} in"
        made: set[str] = set()
        # (the engine: the kinds that are small as a rule first; they take a share of the time at most, `kindDeadline`)
        for thm, stack, g, binders, desc in sorted(KINDS, key=lambda k: ("tt", "ext", "int").index(re.sub("runs_|Old", "", k[0]))) if args.engine else KINDS:
            if only is not None and thm not in only:
                continue
            # the runs of any global version once, for both theorems of a kind of transaction
            every, given = all_versions(thm), not args.by_version
            ran = ("engine_" if args.engine else "ran_") + ("rule" if rules else "case")
            opened = "" if rules else N("«bal» «val» «msg» «body» «h»" if "msg" in binders else "«bal» «addr» «tock»")
            if "msg" in binders:
                binders += " msg.special = false →"
            binders, stack = (N(re.sub(r"\b(bal|val|msg|body|addr|tock)\b", r"«\1»", t)) for t in (binders, stack))
            stack = "TvmLean." + stack if stack.startswith("compute") else "TvmLean.Check." + stack
            if rules:
                binders = ""
                of = "TvmLean.Check.RunsRuleOf codeCell code" if library else "TvmLean.Check.RunsRule code"
                stmt = (f"{of} {Pfull} {N(rule_acts(code_k, cell))}\n      {rule_fun}\n"
                        f"      {RULE_KINDS[thm]} {g}")
                doc = (f"The runs of {desc}: a run that commits keeps the invariant and satisfies the rules.")
            elif code_k is None:
                stmt = f"TvmLean.Check.RunsKeep code {Pfull} ({stack}) {g}"
                doc = f"The runs of {desc}: a run that commits keeps the invariant."
            else:
                acts = (f"TvmLean.Acts (· = {cell})" if code_k == "self" else
                        N(f"TvmLean.Acts (({code_k}) {'none' if thm.startswith('runs_tt') else '(some «body»)'})"))
                stmt = f"TvmLean.Check.RunsKeepActs code {Pfull} ({acts}) ({stack}) {g}"
                doc = (f"The runs of {desc}: a run that commits keeps the invariant, and the code it installs, "
                       "if any, satisfies the condition.")
            text = f"""set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in{cut_opt}
/-- {doc} -/
theorem {thm}{pbind} : {binders}
    {stmt} := by
  {ran} [{hints}]{loops}
"""
            if given:
                assert stmt.endswith(g)
                doc_all = doc.replace(desc, desc.split(",")[0] + ", any global version")
                done = every in made
                made.add(every)
                applied = f"(@{every}{' ' + papp if papp else ''}{' ' + opened if opened else ''})"
                text = ("" if done else f"""set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in{cut_opt}
/-- {doc_all} -/
theorem {every}{pbind} : {binders}
    {stmt[:-len(g)]}(0 ≤ ·) := by
  {ran} [{hints}]{loops}

""") + f"""/-- {doc} -/
theorem {thm}{pbind} : {binders}
    {stmt} :=
  {f"fun {opened} => " if opened else ""}{applied}.anyVersion
"""
            # (`--split`: both theorems of a kind in one part)
            part = next((k for k in parts["runs"] if given and all_versions(k) == every), thm)
            parts["runs"][part] = parts["runs"].get(part, "") + text
            out.append(text)
        # who pays for the gas of an external message (the lines `payer`): the runs up to the instruction that accepts it
        payers = d.get("payers", []) if only is None or "pays_ext" in only else []
        parts["payers"] = [f"pays_ext{i or ''}" for i in range(len(payers))]
        for name, who in zip(parts["payers"], payers):
            out.append(f"""set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in{cut_opt}
/-- A run on an external message, any global version, comes to an `ACCEPT` or a `SETGASLIMIT` only if this holds: else the account
pays nothing for it, whether the run commits or fails. -/
theorem {name}{pbind} :
    {'TvmLean.Check.RunsPayOf codeCell' if library else 'TvmLean.Check.RunsPay'} code {Pfull} ({N(who)}) (· = .external) (0 ≤ ·) := by
  ran_rule [{hints}]
""")
        args_app = (" " + papp) if papp else ""
        if only is not None:
            # of a contract with rules, what the runs of one kind give at every version (`obeys_ext`, `obeys_int`)
            kinds = [k for k in ("ext", "int") if rules and {f"runs_{k}", f"runs_{k}Old"} <= only]
            for k in kinds:
                out.append(kind_tail(k, N, pbind, args_app, Pfull, rule_fun, code_k, library))
            out.append(f"end {ns}\n")
            out += [f"{AXIOMS}{ns}.{t}" for t in [f"obeys_{k}" for k in kinds] + parts["payers"]]
            parts["kinds"] = [f"obeys_{k}" for k in kinds]
            return joined() + "\n", ns, parts
        tail_start = len(out)
        runs = (f"(runs_ext{args_app}) (runs_extOld{args_app}) (runs_int{args_app})\n"
                f"    (runs_intOld{args_app}) (runs_tt{args_app}) (runs_ttOld{args_app})")
        # the obligation from the runs of the code: the account's code cell is the code, or its library cell
        by = lambda lemma: f"TvmLean.Check.{lemma}_ord_of (TvmLean.Tx.RunsCode.{'library (by rfl) rfl' if library else 'self (by rfl)'})"
        if rules:
            out.append(rule_tail(ns, N, pbind, args_app, Pfull, rule_fun, runs, code_k, counter_rule(rules), library, inside_rule(rules), counted_rule(rules)))
            parts["tail"] = joined(tail_start)
            return joined(), ns, parts
        if code_k is None:
            out.append(f"""/-- **Every committed run keeps the invariant** (the obligation of `Reachable.code_fixed`). -/
theorem preserves{pbind} : {prem} →
    {Pfull} (some {N("«c4»")}) ∧ ∀ {N("«c»")}, ¬TvmLean.Tx.ActionIn {N("«c5»")} (.setCode {N("«c»")}) :=
  {by("ran_preserves")} {runs}
""")
        elif code_k == "self":
            out.append(f"""/-- **Every committed run keeps the invariant and installs no other code** (the obligation of
`Reachable.code_self`). -/
theorem preserves{pbind} : {prem} →
    {Pfull} (some {N("«c4»")}) ∧ ∀ {N("«c»")}, TvmLean.Tx.Installs {N("«c5»")} {N("«c»")} → {N("«c»")} = {cell} :=
  {by("ran_self")} {runs}
""")
        else:
            out.append(f"""/-- **Every committed run keeps the invariant**, and the code it installs, if any, is one
that the condition admits for the body of some message (`ran_installs_of`, the obligation of
`ReachableWhile.good_codes`). -/
theorem preserves{pbind} : {prem} →
    {Pfull} (some {N("«c4»")}) ∧ ∀ {N("«c»")}, TvmLean.Tx.Installs {N("«c5»")} {N("«c»")} →
      TvmLean.Check.Installable ({code_k}) {N("«c»")} :=
  {by("ran_installs")} {runs}
""")
    args_app = (" " + papp) if papp else ""
    if code_k is not None and code_k != "self":
        reached = f"TvmLean.Tx.ReachableWhileWith{lib_with}" if library else "TvmLean.Tx.ReachableWhile"
        good = N(f"""TvmLean.Tx.Good (fun «code'» «data» => («code'» = some {cell} → {Pfull} «data») ∧
      ∀ «c», «code'» = some «c» → «c» = {cell} ∨ TvmLean.Check.Installable ({code_k}) «c»)""")
        out.append(f"""/-- **The invariant while the code is `code`, and the codes it installs.** Under any configuration,
if every start state has an active account with data satisfying the invariant when its code is
`code`, and with the code `code` or one the condition admits, and every `StateInit` the account may
be deployed with has the code `code` and such data, then in every shard account reachable by
transactions while the code is `code` (`ReachableWhile`), an active account with the code `code` has
data satisfying the invariant, and an active account has the code `code` or a code that the
condition admits for the body of some message (`Installable`). -/
theorem reachable{pbind} {states}
    ({N("«hstart»")} : ∀ {N("«sa», «Start» «sa»")} → {good} {N("«sa»")})
    {hdeploy}
    {N("{«sa» : TvmLean.Cell} («h» : " + reached + " «configRoot» «Init» «Start» " + cell + " «sa»)")} :
    {good} {N("«sa»")} :=
  TvmLean.Tx.ReachableWhile{"With" if library else ""}.good_codes {N("«hstart» «hdeploy»")} (preserves{args_app}) {N("«h»")}

end {ns}

{AXIOMS}{ns}.reachable
""")
        if not args.single:
            parts["tail"] = joined(tail_start)
        return joined(), ns, parts
    reached = f"TvmLean.Tx.ReachableWith{lib_with}" if library else "TvmLean.Tx.Reachable"
    good = N(f"TvmLean.Tx.Good (fun «code'» «data» => «code'» = some {cell} ∧ {Pfull} «data»)")
    fixed = ("ReachableWith" if library else "Reachable") + (".code_self" if code_k == "self" else ".code_fixed")
    out.append(f"""/-- **The invariant over all transactions.** Under any configuration, if every start state has
an active account only with the code `code` and data satisfying the invariant, and every `StateInit`
the account may be deployed with has that code and such data, then every shard account reachable by
transactions has an active account only with the code `code` and data satisfying the invariant. -/
theorem reachable{pbind} {states}
    ({N("«hstart»")} : ∀ {N("«sa», «Start» «sa»")} → {good} {N("«sa»")})
    {hdeploy}
    {N("{«sa» : TvmLean.Cell} («h» : " + reached + " «configRoot» «Init» «Start» «sa»)")} :
    {good} {N("«sa»")} :=
  TvmLean.Tx.{fixed} {N("«hstart» «hdeploy»")} (preserves{args_app}) {N("«h»")}

end {ns}

{AXIOMS}{ns}.reachable
""")
    if not args.single:
        parts["tail"] = joined(tail_start)
    return joined(), ns, parts


def assumed_libraries(h: bytes) -> list[str]:
    """What the theorem of a code kept in a library assumes, for its reader."""
    return [f"in the libraries of every transaction the hash {h.hex()} is that of this code or absent "
            "(anything else is a SHA-256 collision)",
            "the global version is 9 or later (the network has it; before it the VM loaded such a code in another way)"]


def library_docs(text: str) -> str:
    """The comments of a theorem on the code `code`, for an account whose code cell is its library cell `codeCell`."""
    def doc(m: re.Match) -> str:
        s = re.sub(r"(the (?:account's )?code (?:is )?)`code`", r"\1`codeCell`", m.group(0))
        if s == m.group(0):
            return s
        return s[:-3].rstrip() + (" The library collections of every transaction\nand its global version are those of `keptInLibrary code`: "
                                  "under the hash of `code` they have `code` or nothing, the version is 9 or later. -/")
    return re.sub(r"/--.*?-/", doc, text, flags=re.S)


def rule_acts(code_k: str | None, cell: str = "code") -> str:
    """The action lists the runs of a contract with rules may commit (`RunsRule`), by the line `code`; `«e»`: the
    environment's name (`Names`); `cell`: the account's code cell."""
    if code_k is None:
        return "(fun _ => TvmLean.SafeActs)"
    if code_k == "self":
        return f"(fun _ => TvmLean.Acts (· = {cell}))"
    return f"(fun «e» => TvmLean.Acts (({code_k}) «e».msgBody))"


def inside_rule(rules: list[str]) -> tuple[str, str, str] | None:
    """The projection to the rule `Tx.InsideGuard place w q who`, if it is one of them, its `q w` and `who`."""
    i = next((i for i, r in enumerate(rules) if r.startswith("Tx.InsideGuard ")), None)
    if i is None:
        return None
    m = re.fullmatch(r"Tx\.InsideGuard (⟨.*?⟩) (\d+) (\d+) (\[.*\])", rules[i])
    if not m:
        die(f"the rule `{rules[i]}`: `Tx.InsideGuard ⟨place⟩ width bit [who]` expected")
    return ".2" * i + ("" if i == len(rules) - 1 else ".1"), f"{m[3]} {m[2]}", m[4]


# The end of a module names its theorems so: `Verify.lean` reads what they rest on in the compiled module, whatever is printed; printed for each theorem it is a walk over the whole
# library, 7 s of 8 (by hand: without the two dashes).
AXIOMS = "-- #print axioms "


def counted_rule(rules: list[str]) -> tuple[str, str, str, str] | None:
    """The projection to the rule `Tx.CounterBy place w q w' q' who`, if it is one of them, its `q w`, `q' w'` and `who`."""
    i = next((i for i, r in enumerate(rules) if r.startswith("Tx.CounterBy ")), None)
    if i is None:
        return None
    m = re.fullmatch(r"Tx\.CounterBy (⟨.*?⟩) (\d+) (\d+) (\d+) (\d+) (\[.*\])", rules[i])
    if not m:
        die(f"the rule `{rules[i]}`: `Tx.CounterBy ⟨place⟩ width bit width bit [who]` expected")
    return ".2" * i + ("" if i == len(rules) - 1 else ".1"), f"{m[3]} {m[2]}", f"{m[5]} {m[4]}", m[6]


def counter_rule(rules: list[str]) -> tuple[str, str] | None:
    """The projection of the rules' conjunction to the rule `Tx.CounterGuard place w q`, if it is one of them, and its `q w`."""
    i = next((i for i, r in enumerate(rules) if r.startswith("Tx.CounterGuard ")), None)
    if i is None:
        return None
    w, q = rules[i].split()[-2:]
    return ".2" * i + ("" if i == len(rules) - 1 else ".1"), f"{q} {w}"


def rule_tail(ns: str, N: Names, pbind: str, args_app: str, P: str, rules: str, runs: str, code_k: str | None,
              counter: tuple[str, str] | None = None, library: bool = False,
              inside: tuple[str, str, str] | None = None, counted: tuple[str, str, str, str] | None = None) -> str:
    """The theorems of a contract with rules, from its runs: `keepsRule`, `reachable`, `obeys`,
    `obeys_tickTock`, and their axioms: the binders by `N`, the constants by their full names. `library`: the account's
    code is the library cell of the code, and every transaction satisfies `keptInLibrary code`. The codes the runs
    install (`KeepsRule`): none, the code itself, or those of the line `code K`; with the last the theorems are of the
    transactions while the code is `code`. With the rule `Tx.CounterGuard` (`counter_rule`) also
    `no_replay`; with `Tx.CounterBy` (`counted_rule`), which speaks of data that are an ordinary cell, `no_replay` and `no_replay_inside`
    of the accounts that have such. `Verify.lean` knows the lemmas they come from."""
    by, hg = "(keepsRule⟪A⟫)", "⟪P⟫ data"
    if counted is not None:
        by, hg = f"((keepsRule⟪A⟫).counted fun _ _ _ _ h => h{counted[0]})", "(⟪P⟫ data ∧ (data.getD Cell.empty).special = false)"
        counter = (".1", counted[1])
        # (if anybody may do something inside without the counter there is nothing to say of it)
        inside = (".2", *counted[2:]) if "anyInternal" not in counted[3] and "anybody" not in counted[3] else None
    keeps = """/-- **Every committed run keeps the invariant and satisfies the rules**, in every environment. -/
theorem keepsRule⟪B⟫ : KeepsRule⟪WITH⟫ ⟪CELL⟫ ⟪P⟫ ⟪K⟫ ⟪R⟫ :=
  keepsRule_of ⟪RUNSCODE⟫ ⟪ACTS⟫ ⟪S⟫

"""
    if code_k is None or code_k == "self":
        reach = """/-- **The invariant over all transactions.** Under any configuration, if every start state has
an active account only with the code `code` and data satisfying the invariant, and every `StateInit`
the account may be deployed with has that code and such data, then every shard account reachable by
transactions has an active account only with the code `code` and data satisfying the invariant. -/
theorem reachable⟪B⟫ {configRoot : Cell} {Init Start : Cell → Prop}
    ⟪HYPS⟫ :
    Good ⟪GOOD⟫ sa :=
  ⟪OVER⟫.good_rule hstart hdeploy (keepsRule⟪A⟫) ⟪SAME⟫ h

"""
        good, over = "(fun code' data => code' = some ⟪CELL⟫ ∧ ⟪P⟫ data)", "Reachable"
        reached, hcode, given = "Reachable⟪WITH⟫ configRoot Init Start sa", "", "⟪SAME⟫ h"
        where = "from a reachable shard account,"
    else:
        reach = """/-- **The invariant while the code is `code`.** Under any configuration, if every start state has an
active account only with the code `code`, or one a run installed, and data satisfying the invariant, and
every `StateInit` the account may be deployed with has the code `code` and such data, then so has every shard
account reachable by transactions followed while the account's code is `code` (`ReachableWhile`): a code a run
installed satisfies the condition of the line `code` in the environment of that run. -/
theorem reachable⟪B⟫ {configRoot : Cell} {Init Start : Cell → Prop}
    ⟪HYPS⟫ :
    Good ⟪GOOD⟫ sa :=
  ⟪OVER⟫.good_rule hstart hdeploy (keepsRule⟪A⟫) h

"""
        good, over = "(CodeOrInstalled ⟪CELL⟫ ⟪P⟫ ⟪K⟫)", "ReachableWhile"
        reached, given = "ReachableWhile⟪WITH⟫ configRoot Init Start ⟪CELL⟫ sa", "h hcode"
        hcode = "\n    (hcode : Good (fun code' _ => code' = some ⟪CELL⟫) sa)"
        where = "from a shard account reachable while its code is `code`, and which has it still,"
    obeys = """/-- **The rules over all transactions.** Under the same hypotheses, every ordinary transaction the model runs
⟪WHERE⟫
with any message `inMsg`, time, logical time, random seed, libraries and previous blocks, obeys the rules (`Obeys`) in the environment `e` that these inputs give (`msgEnv`: the sender, the body, the
value, the balance, ... of this message to this account): no committed run took effect (the code and the data are those
the account ran with, no message is sent but the bounce), or the data and the messages are those of a committed run in
`e`, and the rules hold of it. -/
theorem obeys⟪B⟫ {configRoot : Cell} {Init Start : Cell → Prop}
    ⟪HYPS⟫⟪HCODE⟫
    {inMsg : Cell} {now lt : Nat} {seed : BitString} {libs : Option Cell} {prevBlocks : Value} {tx acc : Cell}
    (he : emulate configRoot sa inMsg now lt seed libs prevBlocks = .ok tx acc)
    (hdep : ∀ tf sl, EmulateFinal configRoot sa inMsg now lt seed libs tf sl → DeployOK Init tf)⟪HLIB⟫ :
    ∃ e cfg wc addr t₀ tf sl t', msgEnv configRoot sa inMsg now lt prevBlocks = some e ∧
      configOf configRoot prevBlocks = some cfg ∧ StartsFrom sa cfg wc addr .ord t₀ ∧
      EmulateRun cfg sa inMsg now lt seed libs tf sl ∧ tf.computeState sl = some (t', acc) ∧
      Obeys ⟪CELL⟫ ⟪P⟫ ⟪K⟫ ⟪R⟫ e t₀ tf :=
  ⟪OVER⟫.emulate_obeys hstart hdeploy (keepsRule⟪A⟫) ⟪GIVEN⟫ he hdep ⟪LIB⟫

/-- The rules over all transactions, for tick-tock (`obeys`), in the environment `tickTockEnv`. -/
theorem obeys_tickTock⟪B⟫ {configRoot : Cell} {Init Start : Cell → Prop}
    ⟪HYPS⟫⟪HCODE⟫
    {isTock : Bool} {now lt : Nat} {seed : BitString} {libs : Option Cell} {prevBlocks : Value} {tx acc : Cell}
    (he : emulateTickTock configRoot sa isTock now lt seed libs prevBlocks = .ok tx acc)⟪HLIBT⟫ :
    ∃ e cfg wc addr t₀ tf sl t', tickTockEnv configRoot sa isTock now lt prevBlocks = some e ∧
      configOf configRoot prevBlocks = some cfg ∧ StartsFrom sa cfg wc addr (if isTock then .tock else .tick) t₀ ∧
      TickTockRun cfg sa isTock now lt seed libs tf sl ∧ tf.computeState sl = some (t', acc) ∧
      Obeys ⟪CELL⟫ ⟪P⟫ ⟪K⟫ ⟪R⟫ e t₀ tf :=
  ⟪OVER⟫.emulateTickTock_obeys hstart hdeploy (keepsRule⟪A⟫) ⟪GIVEN⟫ he ⟪LIB⟫

"""
    replay = """/-- **An external message that took effect once never does again** (`TvmLean.Tx.no_replay`): from a shard account where the
invariant holds, after a transaction in which `inMsg` took effect, in no shard account reachable by transactions without a
deployment⟪WHILE⟫ does it, or any message `inMsg'` that carries the same counter (`hsame`: the same body in another envelope), take
effect again, unless it deploys the account anew itself. -/
theorem no_replay⟪B⟫ {configRoot sa inMsg : Cell} (hg : Good (fun code' data => code' = some ⟪CELL⟫ ∧ ⟪HG⟫) sa)
    {now lt : Nat} {seed : BitString} {libs : Option Cell} {prevBlocks : Value} {acc : Cell}
    (h1 : Accepts⟪WITH⟫ configRoot sa inMsg now lt seed libs prevBlocks acc)
    (hdep1 : ∀ tf sl, EmulateFinal configRoot sa inMsg now lt seed libs tf sl → DeployOK NoDeploy tf)
    {inMsg' : Cell} (hsame : TvmLean.Tx.bodyBits inMsg' ⟪COUNTERBIT⟫ = TvmLean.Tx.bodyBits inMsg ⟪COUNTERBIT⟫)
    {hash : BitString} (hh : hash.size = 256) {lt' : Nat} {sa' : Cell}
    (h : ⟪AGAIN⟫)⟪HCODE2⟫
    {now' lt2 : Nat} {seed' : BitString} {libs' : Option Cell} {prevBlocks' : Value} {acc' : Cell}
    (hdep2 : ∀ tf sl, EmulateFinal configRoot sa' inMsg' now' lt2 seed' libs' tf sl → DeployOK NoDeploy tf) :
    ¬Accepts⟪WITH⟫ configRoot sa' inMsg' now' lt2 seed' libs' prevBlocks' acc' :=
  ⟪LEMMA⟫ ⟪BY⟫ (fun _ _ _ _ h => h⟪COUNTER⟫) hg h1 hdep1 hsame hh h⟪GIVEN2⟫ hdep2

"""
    more = replay.replace("Accepts⟪WITH⟫ ", "TvmLean.Tx.TakesEffect⟪WITH⟫ (TvmLean.Tx.Inside ⟪INSIDE⟫) ").replace("theorem no_replay", "theorem no_replay_inside").replace(
        "⟪LEMMA⟫", "⟪LEMMA⟫_of").replace("⟪COUNTER", "⟪INCOUNTER").replace("**An external message that took effect", "**An internal message of nobody named that did something").replace(
        "(`TvmLean.Tx.no_replay`)", "(`TvmLean.Tx.no_replay_of`, `Tx.Inside`)").replace("`inMsg` took effect", "`inMsg` did something") if inside is not None else ""
    replay = (replay if counter is not None else "") + more
    replay = replay.replace("⟪HG⟫", hg).replace("⟪BY⟫", by)
    again = "ReachableWhile⟪WITH⟫ configRoot NoDeploy (· = shardAccountCell acc hash lt') ⟪CELL⟫ sa'"
    never = {"WHILE": "", "AGAIN": "Reachable⟪WITH⟫ configRoot NoDeploy (· = shardAccountCell acc hash lt') sa'", "HCODE2": "",
             "LEMMA": "TvmLean.Tx.no_replay", "GIVEN2": ""} if code_k is None else {
        "WHILE": ", followed while its code is `code`, and which has it still,", "AGAIN": again,
        "HCODE2": "\n    (hcode : Good (fun code' _ => code' = some ⟪CELL⟫) sa')", "LEMMA": "TvmLean.Tx.no_replay_while", "GIVEN2": " hcode"}
    end = """end ⟪NS⟫

⟪AXIOMS⟫⟪NS⟫.reachable
⟪AXIOMS⟫⟪NS⟫.obeys
⟪AXIOMS⟫⟪NS⟫.obeys_tickTock
""" + ("⟪AXIOMS⟫⟪NS⟫.no_replay\n" if counter else "") + ("⟪AXIOMS⟫⟪NS⟫.no_replay_inside\n" if inside else "")
    hyps = """(hstart : ∀ sa, Start sa → Good ⟪GOOD⟫ sa)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si →
      si.code = some ⟪CELL⟫ ∧ ⟪P⟫ si.data)
    {sa : Cell} (h : ⟪REACHED⟫)"""
    return rule_text(keeps + reach + obeys + replay + end, N, code_k, library,
                     never | {"HYPS": hyps, "GOOD": good, "REACHED": reached, "HCODE": hcode, "OVER": over + "With" if library else over, "GIVEN": given, "WHERE": where,
                      "SAME": "(fun _ _ h => h.elim)" if code_k is None else "(fun _ _ h => h)"},
                     {"AXIOMS": AXIOMS, "P": P, "R": rules, "B": pbind, "A": args_app, "S": runs, "NS": ns} | ({"COUNTER": counter[0], "COUNTERBIT": counter[1]} if counter else {}) | (
                         {"INCOUNTER": inside[0], "INCOUNTERBIT": inside[1], "INSIDE": inside[2]} if inside else {}))


def rule_text(text: str, N: Names, code_k: str | None, library: bool, own: dict, fields: dict) -> str:
    """The template `text` of the theorems of a contract with rules filled in: the parts `own` first, then the binders renamed by
    `N` and the constants given their full names, then `fields`, what comes from the Inv file, as it is. `library`: the account's
    code is the library cell of the code, and every transaction satisfies `keptInLibrary code`."""
    libs_of = "\n    (hlib : ∀ tf sl, ⟪FINAL⟫ configRoot sa ⟪INPUT⟫ now lt seed libs tf sl → LibsOf (keptInLibrary code) configRoot sa libs tf)"
    own = own | {"CELL": "codeCell" if library else "code", "WITH": "With (keptInLibrary code)" if library else "",
                 "RUNSCODE": "(RunsCode.library (by rfl) rfl)" if library else "(RunsCode.self (by rfl))",
                 "HLIB": libs_of.replace("⟪FINAL⟫", "EmulateFinal").replace("⟪INPUT⟫", "inMsg") if library else "",
                 "HLIBT": libs_of.replace("⟪FINAL⟫", "TickTockFinal").replace("⟪INPUT⟫", "isTock") if library else "",
                 "LIB": "hlib" if library else "(fun _ _ _ => TvmLean.Tx.LibsOf.trivial _ _ _ _)",
                 "K": {None: "(fun _ _ => False)", "self": "(fun _ c => c = ⟪CELL⟫)"}.get(code_k, "(fun e c => (⟪COND⟫) e.msgBody c)"),
                 "ACTS": "(fun _ _ h => noCode_of h)" if code_k is None else "(fun _ _ h _ hc => h.code_of_installs hc)"}
    for _ in range(5):
        text = re.sub(r"⟪(\w+)⟫", lambda m: own.get(m.group(1), m.group(0)), text)
    # (not in the comments)
    parts = re.split(r"(/--.*?-/)", text, flags=re.S)
    for i in range(0, len(parts), 2):
        parts[i] = re.sub(r"(?<![\w.'])(" + "|".join(map(re.escape, sorted(BINDERS, key=len, reverse=True))) + r")(?![\w'])",
                          lambda m: N.of[m.group(1)], parts[i])
        parts[i] = re.sub(r"(?<![\w.])(" + "|".join(RULE_NAMES) + r")(?![\w'])", lambda m: RULE_NAMES[m.group(1)] + m.group(1),
                          parts[i])
    fields = fields | {"COND": code_k}
    return re.sub(r"⟪(\w+)⟫", lambda m: fields[m.group(1)], "".join(parts))


def kind_tail(kind: str, N: Names, pbind: str, args_app: str, P: str, rules: str, code_k: str | None,
              library: bool = False) -> str:
    """The theorem of a contract with rules from its runs of one kind of message (`--only runs_ext,runs_extOld`): one transaction
    with such a message, from any state with the code and data satisfying the invariant."""
    text = """/-- **Every transaction with ⟪WHAT⟫** the model runs from a shard account whose active account has the code `code` and data
satisfying the invariant, at any time, with any libraries and previous blocks, obeys the rules (`Obeys`) in the environment `e`
of its inputs (`Good.emulate_obeys_for`). Nothing is said of other kinds of transaction, nor so of the states they lead to. -/
theorem obeys_⟪KIND⟫⟪B⟫ {configRoot : Cell} {Init : Cell → Prop}
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si →
      si.code = some ⟪CELL⟫ ∧ ⟪P⟫ si.data)
    {sa : Cell} (hg : Good (fun code' data => code' = some ⟪CELL⟫ ∧ ⟪P⟫ data) sa)
    {inMsg : Cell} {now lt : Nat} {seed : BitString} {libs : Option Cell} {prevBlocks : Value} {tx acc : Cell}
    (he : emulate configRoot sa inMsg now lt seed libs prevBlocks = .ok tx acc)
    (hdep : ∀ tf sl, EmulateFinal configRoot sa inMsg now lt seed libs tf sl → DeployOK Init tf)⟪HLIB⟫ :
    ∃ e cfg wc addr t₀ tf sl t', msgEnv configRoot sa inMsg now lt prevBlocks = some e ∧
      configOf configRoot prevBlocks = some cfg ∧ StartsFrom sa cfg wc addr .ord t₀ ∧
      EmulateRun cfg sa inMsg now lt seed libs tf sl ∧ tf.computeState sl = some (t', acc) ∧
      (e.kind = .⟪MSG⟫ → Obeys ⟪CELL⟫ ⟪P⟫ ⟪K⟫ ⟪R⟫ e t₀ tf) :=
  Good.emulate_obeys_for (keepsRuleFor_of ⟪RUNSCODE⟫ ⟪ACTS⟫ (runs_⟪KIND⟫⟪A⟫) (runs_⟪KIND⟫Old⟪A⟫)) hdeploy hg he hdep ⟪LIB⟫

"""
    return rule_text(text, N, code_k, library, {}, {"AXIOMS": AXIOMS, "P": P, "R": rules, "B": pbind, "A": args_app, "KIND": kind,
                                           "MSG": {"ext": "external", "int": "internal"}[kind],
                                           "WHAT": {"ext": "an external message", "int": "an internal message"}[kind]})


def theorem_at(module: str) -> dict[int, str]:
    """The theorem of each line of the generated module (its name, from the line that declares it)."""
    out, cur = {}, None
    for i, line in enumerate(module.splitlines(), 1):
        m = re.match(r"^theorem (\w+)", line)
        if m:
            cur = m.group(1)
        out[i] = cur
    return out


def errors_of(output: str) -> list[tuple[int, list[str]]]:
    """The errors of the checker's output: the line of each and its message."""
    errors = []
    cur = None
    for line in output.splitlines():
        if line.startswith("[check] "):
            continue  # the progress of the runs (`--progress`)
        # `lean`: `file:line:col: error: msg`; `lake build`: `error: file:line:col: msg`
        # (`error(lean.unknownIdentifier): msg` for an error with a name)
        m = re.match(r"^(?:(?P<k1>error|warning|info): )?(?P<f>[^ :]+\.lean):(?P<l>\d+):(?P<c>\d+): "
                     r"(?:(?P<k2>error|warning|info)(?:\([\w.]+\))?: ?)?(?P<msg>.*)$", line)
        if m and (m.group("k1") or m.group("k2")):
            if cur is not None:
                errors.append(cur)
            kind = m.group("k1") or m.group("k2")
            cur = (int(m.group("l")), [m.group("msg")]) if kind == "error" else None
            continue
        if re.match(r"^(\S+ )?(error|warning|info|✔|⚠|ℹ|✖)", line) and cur is not None:
            errors.append(cur)
            cur = None
            continue
        if cur is not None:
            cur[1].append(line)
    if cur is not None:
        errors.append(cur)
    return errors


# what the report of a path begins with (`stoppedByBudget`, `stoppedNoRule`, `notShown` of
# TvmLean/Proofs/Check/Tactic.lean)
PATHS = [
    ("  path: stopped by a budget", "stopped by a budget (the run was not followed to its end)"),
    ("  path: stopped, no rule", "stopped where no rule takes the next step (not followed to its end)"),
    ("  path: the invariant is not shown", "run to its end, the invariant not shown there"),
    ("  path: meets an earlier path", "meeting an earlier path of these"),
]


def summary(msg: list[str]) -> str:
    """How many of the paths reported were stopped, and how many ended with the invariant not shown."""
    counts = [(sum(1 for l in msg if l.startswith(p)), what) for p, what in PATHS]
    return "; ".join(f"{n} {what}" for n, what in counts if n)


def all_versions(thm: str) -> str:
    """The theorem of the runs of any global version that `thm` (`runs_ext`, `runs_extOld`) follows from."""
    return thm.removesuffix("Old") + "All"


def report(output: str, module: str) -> str:
    """For each theorem that fails, its error: the paths `ran_case` reports, counted by what stopped
    them, or what else Lean says."""
    where = theorem_at(module)
    descs = {thm: desc for thm, _, _, _, desc in KINDS}
    descs |= {all_versions(thm): desc.split(",")[0] + ", any global version" for thm, desc in list(descs.items())}
    lines = []
    for lineno, msg in errors_of(output):
        thm = where.get(lineno)
        head = f"{thm} ({descs[thm]})" if thm in descs else (thm or f"line {lineno}")
        if "unsolved goals" in msg[0]:
            # a goal left by the tactic: its case and its statement, without the hypotheses
            goal = [l for l in msg if l.startswith("case ") or l.startswith("⊢")]
            text = "unsolved goals (left by the tactic, not reported by it):\n  " + "\n  ".join(goal)
        else:
            text = "\n".join(msg).rstrip()
        counted = summary(msg)
        lines.append(f"== {head} [line {lineno}]" + (f": {counted}" if counted else "") + f"\n{text}")
    return "\n\n".join(lines)


def standing(status: Path, going: bool = False) -> str:
    """Where the runs stand (`going`), or stood when the check was stopped from outside: the last line
    of each theorem in the status file (`statusLine`, TvmLean/Proofs/Check/Tactic.lean)."""
    try:
        text = status.read_text(errors="replace")
    except OSError:
        return "  (no step of a run was begun)"
    last: dict[str, list[str]] = {}
    steps: dict[str, int] = {}
    for line in text.splitlines():
        f = line.split("\t")
        if len(f) >= 3 and f[2] != "rule":
            thm = f[0].split(".")[-1]
            last[thm] = f
            steps[thm] = steps.get(thm, 0) + (f[2] == "step")
    now = time.monotonic() * 1000
    out = []
    for thm, f in last.items():
        ago = (now - int(f[1])) / 1000 if f[1].isdigit() else 0
        if f[2] == "step":
            out.append(f"  {thm}: {'at' if going else 'stopped at'} {f[4]}, in this step for {ago:.0f} s "
                       f"({steps[thm]} steps, {f[3]} paths open)")
        else:
            where = f[3] if f[2] == "theorem" else f[-1]
            out.append(f"  {thm}: {steps[thm]} steps run; for {ago:.0f} s the proof of the paths from {where} (made, "
                       "or checked by the kernel)")
    return "\n".join(out) or "  (no step of a run was begun)"


def out_of_time(status: Path) -> list[str]:
    """The rules whose time (`--rule-seconds`) was over at the end of some path before a closer showed them (`proveRuleTimed`,
    TvmLean/Proofs/Check/Rules.lean)."""
    try:
        text = status.read_text(errors="replace")
    except OSError:
        return []
    return sorted({f[3].split(".")[-1] for f in (l.split("\t") for l in text.splitlines()) if len(f) > 4 and f[2] == "rule"})


def stop_tree(pid: int) -> None:
    """Kills the process `pid` and all its descendants (`lake env` starts `lean` as a child, `--wrap` may
    add more), the children found before their parent dies and they lose it."""
    children: dict[int, list[int]] = {}
    table = subprocess.run(["ps", "-A", "-o", "pid=,ppid="], stdout=subprocess.PIPE, text=True).stdout
    for line in table.splitlines():
        child, parent = map(int, line.split())
        children.setdefault(parent, []).append(child)
    tree = [pid]
    for p in tree:
        tree += children.get(p, [])
    for p in tree:
        try:
            os.kill(p, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass


def die_with_children() -> None:
    """`SIGTERM` and `SIGHUP` as an exception, as `SIGINT` is one: the checks that run are stopped on the
    way out (`finally`), not left behind."""
    def stop(signum: int, _frame: object) -> None:
        sys.exit(128 + signum)
    for sig in (signal.SIGTERM, signal.SIGHUP):
        signal.signal(sig, stop)


def native_library(lake: str) -> str | None:
    """The tactics of the runs compiled into a shared library (`lake build checkNative`, lakefile.lean), if it is
    built of the sources as they are: `lean` runs them from it, else interprets them, several times slower."""
    r = subprocess.run([lake, "query", "checkNative", "--no-build"], cwd=REPO, capture_output=True, text=True)
    path = r.stdout.strip().splitlines()[-1] if r.returncode == 0 and r.stdout.strip() else ""
    if path and Path(path).exists():
        return path
    print("contract-check: the tactics are interpreted; `lake build checkNative` compiles them, the runs are faster then",
          flush=True)
    return None


class Checker:
    """Lean on the generated modules: the environment of the processes, the time they have."""

    def __init__(self, args: argparse.Namespace, work: Path, out: Path, lake: str):
        self.args, self.work, self.lake = args, work, lake
        self.status = out.with_suffix(".steps")
        self.status.unlink(missing_ok=True)
        self.t0 = time.monotonic()
        self.deadline = self.t0 + args.timeout if args.timeout else None
        env = dict(os.environ)
        env.setdefault("LEAN_NUM_THREADS", "2")
        env["LEAN_PATH"] = str(work) + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
        # the runs stop at this time by themselves and report the paths open (`deadlineOver`)
        env["CONTRACT_CHECK_STATUS"] = str(self.status)
        env.pop("CONTRACT_CHECK_DEADLINE", None)
        if self.deadline is not None:
            env["CONTRACT_CHECK_DEADLINE"] = str(int(self.deadline * 1000))
        self.env = env
        self.native = None if args.no_native else native_library(lake)
        self.killed = False

    def seconds(self) -> float:
        return time.monotonic() - self.t0

    def lean(self, src: Path, root: Path, olean: Path) -> list[str]:
        """The command that checks one file and writes its `.olean`. `--tstack`: the thread stack of the
        library's builds (lakefile.lean, `moreLeanArgs`): the kernel checks the runs' proofs on deeply
        nested terms."""
        native = [f"--load-dynlib={self.native}"] if self.native else []
        return [self.lake, "env", "lean", "--tstack=65536", *native, f"--root={root}", "-o", str(olean), str(src)]

    def run(self, jobs: list[tuple[list[str], Path]], bounded: bool = True) -> tuple[list[int], bool]:
        """Runs the commands at once, each with its log, under `--wrap`: their exit codes, and whether
        they were killed (`--grace` seconds after the end of the time, which the runs notice before)."""
        wrap = self.args.wrap.split() if self.args.wrap else []
        procs = []
        limit = self.deadline + self.args.grace if bounded and self.deadline is not None else None
        killed = False
        said = time.monotonic()
        try:
            for cmd, log in jobs:
                log.unlink(missing_ok=True)
                # appended to: `check.progress` opens the file by itself (`/dev/stderr`), and the checker's
                # own output would else be written over its lines
                with open(log, "a") as f:
                    procs.append(subprocess.Popen(wrap + cmd, cwd=REPO, env=self.env, stdout=f,
                                                  stderr=subprocess.STDOUT))
            while any(p.poll() is None for p in procs):
                if limit is not None and time.monotonic() > limit:
                    killed = self.killed = True
                    break
                if time.monotonic() - said > REPORT_EVERY:
                    said = time.monotonic()
                    print(f"contract-check: {self.seconds():.0f} s:\n{standing(self.status, True)}", flush=True)
                time.sleep(0.5)
        finally:
            for p in procs:
                if p.poll() is None:
                    stop_tree(p.pid)
                p.wait()
        return [p.returncode for p in procs], killed

    def verify(self, module: str, ns: str, params: int, theorems: list[str]) -> tuple[bool, list[list[str]]]:
        """What the compiled module proves, read from it by `Verify.lean`: whether every theorem is there
        with its statement and on the standard axioms and nothing in it rests on `sorry`, and its lines."""
        cmd = [self.lake, "env", "lean", "--tstack=65536", "--run", str(VERIFY)]
        if self.args.recheck:
            cmd.append("--recheck")
        out = subprocess.run(cmd + [module, ns, str(params)] + theorems, cwd=REPO, env=self.env,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        lines = [l.split(" ", 2) for l in out.stdout.splitlines() if l.strip()]
        good = {l[1] for l in lines if l[0] == "ok"}
        ok = out.returncode == 0 and all(t in good for t in theorems) and not any(l[0] == "bad" for l in lines)
        if not ok and not any(l[0] == "bad" for l in lines):
            lines.append(["bad", "verify", (out.stdout + out.stderr)[-2000:]])
        return ok, lines


SPLIT_PKG = "ContractCheckSplit"


def check_split(ck: Checker, ns: str, parts: dict, out: Path) -> tuple[bool, str, str]:
    """`--split`: the module checked in parts, each a module of its own compiled by `lean -o` into
    the working directory (on `LEAN_PATH`): first the code, the invariant and the fast twins
    (`ContractCheckSplit.Common`), then the runs at once, each in a process of its own, then
    `preserves` and `reachable` over them (`ContractCheckSplit.Main`). The theorems are those of the
    module; what differs is that the runs import the code instead of declaring it: Lean checks the
    theorems of one module one after another once their runs evaluate a definition of that module
    (the code literal), whatever `LEAN_NUM_THREADS` says. Whether all went well, the module that has the
    theorems and the report."""
    pkg = ck.work / SPLIT_PKG
    pkg.mkdir(parents=True, exist_ok=True)
    common = f"{SPLIT_PKG}.Common"
    texts = {"Common": parts["common"]}
    for thm, block in parts["runs"].items():
        texts[thm] = f"import {common}\n\n{parts['open']}\n{block}\nend {ns}\n"
    texts["Main"] = ("\n".join([f"import {common}"] + [f"import {SPLIT_PKG}.{t}" for t in parts["runs"]])
                     + "\n\n" + parts["open"] + "\n" + parts.get("tail", f"end {ns}\n"))
    for name, text in texts.items():
        (pkg / f"{name}.lean").write_text(text)
    msgs, logs = [], []

    def stage(names: list[str]) -> bool:
        files = {n: pkg / f"{n}.lean" for n in names}
        codes, killed = ck.run([(ck.lean(f, ck.work, f.with_suffix(".olean")), f.with_suffix(".log"))
                                for f in files.values()])
        for n, code in zip(names, codes):
            output = files[n].with_suffix(".log").read_text(errors="replace")
            logs.append(f"=== {n}\n{output}")
            if code != 0 and not killed:
                msgs.append(report(output, texts[n]) or f"{n}: {output[-4000:]}")
        if killed:
            msgs.append(f"stopped after {ck.args.timeout} s and {ck.args.grace} s more:\n{standing(ck.status)}")
        return not killed and all(c == 0 for c in codes)

    ok = stage(["Common"]) and stage(list(parts["runs"])) and stage(["Main"])
    out.with_suffix(".log").write_text("".join(logs))
    return ok, f"{SPLIT_PKG}.Main", "\n\n".join(msgs)


def check_whole(ck: Checker, text: str, out: Path) -> tuple[bool, str, str]:
    """The module checked as one file, by `lean`, or with `--module` by `lake build` (its `.olean` kept in
    the repository's build)."""
    log = out.with_suffix(".log")
    if ck.args.module:
        cmd, module = [ck.lake, "build", ck.args.module], ck.args.module
    else:
        module = "ContractCheckWhole"
        src = ck.work / f"{module}.lean"
        src.write_text(text)
        cmd = ck.lean(src, ck.work, src.with_suffix(".olean"))
    codes, killed = ck.run([(cmd, log)])
    output = log.read_text(errors="replace")
    if killed:
        return False, module, (f"stopped after {ck.args.timeout} s and {ck.args.grace} s more:\n{standing(ck.status)}")
    if codes[0] != 0:
        return False, module, report(output, text) or output[-4000:]
    return True, module, ""


def check_data(ck: Checker, ns: str, parts: dict) -> tuple[bool, str]:
    """`--data`: whether the data given satisfies the invariant for some values of its parameters,
    proved in a module of its own (`check_data_holds`, TvmLean/Proofs/Check/DataHolds.lean) before
    the runs. What to print."""
    lit, source, h = cell_literal(ck.args.data, "currentData", "data")
    if any(b == "[" for _, _, b in parts["groups"]):
        return False, "NOT CHECKED: a parameter of the invariant is an instance"
    binders = "".join(f"∃ ({' '.join(names)} : {ty}), " for names, ty, _ in parts["groups"])
    module = "ContractCheckData"
    text = "\n".join(parts["imports"] + ["import TvmLean.Proofs.Check.DataHolds"]) + f"""

namespace {ns}

open TvmLean

{lit}
{parts["inv"]}
end {ns}

set_option Elab.async false in
fast_twin {ns}.currentData

namespace {ns}

open TvmLean TvmLean.Tx TvmLean.Check

set_option vm.fastFacts true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- The data (hash {h.hex()}) satisfies the invariant. -/
theorem current_data : {binders}({parts["P"]}) (some currentData) := by
  check_data_holds [{parts["hints"]}]

end {ns}
"""
    src = ck.work / f"{module}.lean"
    src.write_text(text)
    log = src.with_suffix(".log")
    codes, killed = ck.run([(ck.lean(src, ck.work, src.with_suffix(".olean")), log)])
    head = f"the data {h.hex()}"
    if killed or codes[0] != 0:
        errs = errors_of(log.read_text(errors="replace"))
        why = "\n".join("  " + l for _, m in errs for l in m) or log.read_text(errors="replace")[-2000:]
        return False, f"{head}: NOT SHOWN to satisfy the invariant:\n{why}"
    ok, lines = ck.verify(module, ns, 0, ["current_data"])
    if not ok:
        return False, f"{head}: NOT SHOWN: " + "; ".join(" ".join(l) for l in lines if l[0] == "bad")
    names = [n for ns_, _, _ in parts["groups"] for n in ns_]
    values = {l[1]: l[2] for l in lines if l[0] == "value"}
    shown = ", ".join(f"{n} = {show_value(values[n])}" for n in names if n in values)
    return True, f"{head} satisfies the invariant (proved)" + (f", with {shown}" if shown else "")


def show_value(v: str) -> str:
    """A value found for a parameter: a large number in hex as well."""
    return f"{v} (0x{int(v):x})" if v.isdigit() and int(v) >= 2 ** 16 else v


def only_kinds(args: argparse.Namespace) -> list[str]:
    """The kinds of `--only`, each one there is; an unknown one is refused."""
    known = [k[0] for k in KINDS] + ["pays_ext"]
    kinds = [k.strip() for k in args.only.split(",") if k.strip()]
    for k in kinds:
        if k not in known:
            die(f"--only: there is no kind of transaction `{k}` (the kinds: {', '.join(known)})")
    if not kinds:
        die(f"--only: no kind of transaction given (the kinds: {', '.join(known)})")
    return list(dict.fromkeys(kinds))


def module_file(args: argparse.Namespace) -> Path:
    """`--module M`: the file of the module `M`, where the generated module must be for `lake build` to
    build it."""
    if not re.fullmatch(r"[A-Za-z_][\w]*(\.[A-Za-z_][\w]*)*", args.module):
        die(f"--module: `{args.module}` is not a module name")
    path = REPO / (args.module.replace(".", "/") + ".lean")
    if args.out and Path(args.out).resolve() != path:
        die(f"--module {args.module} builds {path}, not the module written to {args.out}: leave --out out")
    if path.exists() and "Generated by `tools/contract-check`" not in path.read_text():
        die(f"--module: {path} is there and was not generated by contract-check; it is not overwritten")
    return path


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("code", help="the code: a BOC file, or a tools/boc2lean source (list:..., b64:..., hex:...)")
    ap.add_argument("inv", nargs="?", help="the Inv.lean file (not with --precheck)")
    ap.add_argument("--data", help="the account's data now, a BOC like the code: whether it satisfies the "
                    "invariant is proved first (a theorem about an invariant it does not satisfy says nothing of it)")
    ap.add_argument("--as-library", action="store_true", help="the account's code is not CODE but its library cell: CODE is "
                    "what the masterchain's libraries have under the hash the cell holds (the theorem assumes that of them)")
    ap.add_argument("--name", help="the contract's name (namespace TvmLean.Contracts.Checked.<name>)")
    ap.add_argument("--out", help="where to write the module (default: a temporary file)")
    ap.add_argument("--verdict", help="where to write the verdict for programs, one JSON object (`verdict.py`; "
                    "default: beside the checker's log, `<out>.json`)")
    ap.add_argument("--wrap", default=os.environ.get("CONTRACT_CHECK_WRAP", ""),
                    help="a command the check runs under, e.g. a memory cap (default $CONTRACT_CHECK_WRAP)")
    ap.add_argument("--module", help="write the module to its place in the repository and build it with `lake "
                    "build` (a root of its libraries) instead of checking the file alone")
    ap.add_argument("--single", action="store_true", help="one theorem `preserves` by `ran_preserves`")
    ap.add_argument("--only", help="only these runs (comma-separated: runs_ext, runs_extOld, runs_int, "
                    "runs_intOld, runs_tt, runs_ttOld), without the theorems that need all of them")
    ap.add_argument("--by-version", action="store_true", help="the runs from global version 4 on and below it by "
                    "themselves, not all versions at once (twice the time)")
    ap.add_argument("--cut", type=int, help="cut the paths every N steps into auxiliary theorems "
                    "(`check.cut`; 0: no cut; default that of TvmLean/Proofs/Check/Tactic.lean)")
    ap.add_argument("--progress", action="store_true", help="print each step of the runs to the "
                    "checker's output as it goes (`check.progress`)")
    ap.add_argument("--timeout", type=int, default=DEFAULT_TIMEOUT, help="the seconds the check may take "
                    f"(default {DEFAULT_TIMEOUT}; 0: no bound): the paths open then are reported where they stand")
    ap.add_argument("--step-heartbeats", type=int, help="the heartbeats (thousands) one step may take "
                    "(`check.stepHeartbeats`; 0: no bound; default that of TvmLean/Proofs/Check/Tactic.lean): a "
                    "longer step ends its path, reported where it stands")
    ap.add_argument("--max-steps", type=int, help="at most this many steps of each run (`check.maxSteps`): "
                    "the paths not ended then are reported where they stand")
    ap.add_argument("--rule-seconds", type=int, help="the time one rule may take at the end of one path (`check.ruleTime`; no bound by default): a rule not "
                    "shown in it is reported as not shown there, so that one rule out of reach does not take the time of the others")
    ap.add_argument("--grace", type=int, default=GRACE, help="the seconds after the time of `--timeout` in which the check may report and end by itself, before it is killed (default: %(default)s)")
    ap.add_argument("--engine", action="store_true", help="the runs by the engine (TvmLean/Proofs/Engine/): the "
                    "kernel evaluates them, some milliseconds for an instruction; what it does not finish goes on by "
                    "the steps used without this")
    ap.add_argument("--engine-only", action="store_true", help="as --engine, and what the engine does not finish is "
                    "reported, not gone on with")
    ap.add_argument("--no-fast", action="store_true", help="every step by `simp` over the goal "
                    "(`check.fastStep false`: slower by an order; to compare the two)")
    ap.add_argument("--no-native", action="store_true", help="interpret the tactics though they are compiled "
                    "(`lake build checkNative`)")
    ap.add_argument("--recheck", action="store_true", help="send every declaration of the module to the kernel "
                    "again (an Inv file can turn the kernel's check off)")
    ap.add_argument("--no-check", action="store_true", help="only generate the module")
    ap.add_argument("--split", action="store_true", help="check the module in parts, the runs at once "
                    "in processes of their own (see `check_split`); not with --module, --single")
    ap.add_argument("--standard", action="store_true", help="the rules for any contract, without an Inv file or beside "
                    "its invariant (standard.py; also the line `rules standard`)")
    ap.add_argument("--precheck", action="store_true", help="only print what of the code symbolic execution "
                    "does not cover (tools/spec-coverage), before a proof")
    args = ap.parse_args()
    args.engine = args.engine or args.engine_only
    die_with_children()

    if args.verdict:
        VERDICT_FILE.append(Path(args.verdict).resolve())
        VERDICT_FILE[0].unlink(missing_ok=True)
    if args.precheck:
        sys.path.insert(0, str(REPO / "tools" / "spec-coverage"))
        import spec_coverage  # noqa: E402
        print(spec_coverage.precheck([args.code], wrap=args.wrap))
        return
    inv_text = Path(args.inv).read_text() if args.inv else None
    if args.standard or (inv_text and re.search(r"^\s*--\s*contract-check:\s*rules\s+standard\s*$", inv_text, re.M)):
        import standard  # noqa: E402
        cell_literal(args.code, "code", "code")  # (a code that is none is an error at once, not a contract of which nothing is proved)
        out = Path(args.out).parent if args.out else Path(tempfile.mkdtemp(prefix="contract-check-"))
        out.mkdir(parents=True, exist_ok=True)
        extra = (["--split"] if args.split else []) + (["--as-library"] if args.as_library else [])
        extra += ["--engine-only" if args.engine_only else "--engine"] if args.engine else []
        for k in ("timeout", "cut", "step_heartbeats", "max_steps"):
            if getattr(args, k) is not None:
                extra += ["--" + k.replace("_", "-"), str(getattr(args, k))]
        try:
            sys.exit(0 if standard.run(args.code, inv_text, out.resolve(), args.name or "Standard", extra) else 1)
        except standard.ToolFailed as ex:
            die(f"nothing of the code was looked at, the tool itself failed: {ex}")
    if not args.inv:
        ap.error("the Inv.lean file is needed (or --precheck, --standard)")
    if args.split and (args.module or args.single):
        ap.error("--split checks the runs in parts: not with --module or --single")
    if args.as_library and args.single:
        ap.error("--single is of a code that is an ordinary cell: not with --as-library")
    if args.single and args.only:
        ap.error("--single proves one theorem for all kinds of transaction: not with --only")
    if args.only:
        only_kinds(args)
    if args.module:
        args.out = str(module_file(args))

    text, ns, parts = generate(args)
    work = Path(tempfile.mkdtemp(prefix="contract-check-"))
    if args.out:
        out = Path(args.out).resolve()
        out.parent.mkdir(parents=True, exist_ok=True)
    else:
        out = work / "Check.lean"
    out.write_text(text)
    h = parts["code_hash"]
    print(f"contract-check: the code {h.hex()} ({base64.b64encode(h).decode()})")
    print(f"contract-check: generated {out}")
    if args.no_check:
        return
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
    # the checker's output and the steps of the runs go beside the module, but not into the sources
    side = work / out.name if args.module else out
    ck = Checker(args, work, side, lake)
    if not VERDICT_FILE:
        VERDICT_FILE.append(side.with_suffix(".json"))
    VERDICT_FILE[0].unlink(missing_ok=True)
    # does the theorem speak of this account at all?
    data_ok = None
    if args.data:
        data_ok, line = check_data(ck, ns, parts)
        print(f"contract-check: {line}", flush=True)
    print(f"contract-check: checking; the checker's output goes to {side.with_suffix('.log')} as it runs", flush=True)
    ok, module, msg = (check_split(ck, ns, parts, side) if args.split else check_whole(ck, text, side))
    verified = ok
    payers = parts.get("payers", [])
    theorems = [k for k in only_kinds(args) if k != "pays_ext"] + parts.get("kinds", []) + payers if args.only else ["reachable"] + (["obeys", "obeys_tickTock"] if parts["rules"] else []) + \
        (["no_replay"] if re.search(r"theorem no_replay\b", text) else []) + (["no_replay_inside"] if "theorem no_replay_inside" in text else []) + payers
    if ok:
        ok, lines = ck.verify(module, ns, parts["params"], theorems)
        if ok:
            msg = "\n  ".join(f"{l[1]}: " + (l[2] if l[1] in ("kernel", "module") else f"axioms: {l[2] if len(l) > 2 and l[2] else 'none'}")
                              for l in lines if l[0] == "ok")
        else:
            msg = "\n".join(f"  {l[1]}: {l[2] if len(l) > 2 else ''}" for l in lines if l[0] == "bad")
    dt = ck.seconds()
    v = (verdicts.verdict(ok, msg, ck.killed) if ok or not verified else
         {"verdict": "NOT PROVED", "cause": {"kind": "verify", "text": msg}, "paths": []})
    write_verdict(VERDICT_FILE[0], v | {
        "name": ns, "code": h.hex(), "seconds": round(dt, 1), "only": only_kinds(args) if args.only else None,
        "theorems": [f"{ns}.{t}" for t in theorems] if ok else [], "data": data_ok,
        "assumed": assumed_libraries(h) if args.as_library else [], "rules_out_of_time": out_of_time(ck.status)})
    if not ok:
        cause = f": {v['cause']['text'].splitlines()[0]}" if v["verdict"] == "STOPPED" and v["paths"] else ""
        print(f"{v['verdict']} ({dt:.0f} s): {ns}{cause} (the checker's output: {side.with_suffix('.log')}; "
              f"for programs: {VERDICT_FILE[0]})\n\n{msg}")
        sys.exit(verdicts.STATUS[v["verdict"]])
    if args.only:
        print(f"PROVED ({dt:.0f} s), these kinds of transaction only, no theorem over all transactions: "
              f"{ns}.{{{','.join(theorems)}}}\n  {msg}")
    else:
        print(f"PROVED ({dt:.0f} s): {', '.join(ns + '.' + t for t in theorems)}\n  {msg}")
    if args.as_library:
        for what in assumed_libraries(h):
            print(f"  assumed: {what}")
        print(f"  the account's code: the library cell with the hash {h.hex()} ({base64.b64encode(h).decode()})")
    else:
        print(f"  the code: {h.hex()} ({base64.b64encode(h).decode()})")
    if data_ok:
        print("  the account's data given satisfies the invariant (above)")
    elif data_ok is None:
        print("  WARNING: no data of the account given (--data): of an account whose data does not satisfy the "
              "invariant this theorem says nothing")
    else:
        print("  WARNING: the data given is not shown to satisfy the invariant (above): then this theorem says "
              "nothing of this account")
        sys.exit(1)


if __name__ == "__main__":
    try:
        main()
    except Exception:  # (an error of the tool is none of the contract: not the status of `NOT PROVED`)
        traceback.print_exc()
        die("the tool itself failed (above)")
