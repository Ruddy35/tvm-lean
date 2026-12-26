"""The rules for any contract (`contract-check CODE --standard`, or the line `rules standard` of an Inv file).

Nothing is asked of the user: the bytecode is enough. Three steps:

1. **the probe**: the runs of external and internal messages with the rule `Tx.Probe`
   (TvmLean/Proofs/Check/Standard.lean), which prints for every path that commits what it does and which rules hold of
   it: the fields of the data it knows and keeps, the keys of the data the message is signed with, the counters it
   carries, the addresses of the data that are the sender, where its messages go;
2. **the choice** (`choose`): for every rule of TvmLean/Proofs/Tx/Standard.lean the places that would do, by all paths. A rule
   some path breaks is not stated: it is reported as NOT shown, with these paths;
3. **the proof**: the rules chosen, checked as any rule, over all kinds of transaction. One that is not shown there is
   dropped, named, and the rest checked again.

What is `shown` is a theorem of the module written (`obeys`: every transaction from every reachable state), checked by the
kernel and read back from the compiled module; `NOT shown` names the paths, which is no proof of a fault; a `note` is what
the probe saw and nothing proves. The result: `<name>.standard.json`, and a page in English and in Russian
(standard_page.py; as HTML, standard_html.py), whose first screen answers six questions (standard_answers.py).
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

import verdict as verdicts
from standard_names import IN_CELL, lean_in_cell

HERE = Path(__file__).resolve().parent

ANY_INV = """-- contract-check: invariant Inv

/-- The data is an ordinary cell, whatever it holds. -/
def Inv (data : Option Cell) : Prop := Layout.Starts data []
"""

ANY_CODE = "fun _ _ => True"

# the size of a code (its BOC, bytes) up to which it is followed path by path if the engine (standard_large.py) does not follow it to its ends
LARGE = 800

# the kinds of message, as the names of the runs and as the probe says them
KIND = {"ext": "external", "int": "internal"}


# ---- places: a field of the data is `(after, part)`, the parts before it and itself

Place = tuple  # ((part, ...), part), a part an int (bits), "coins", "optAddr" or "msgAddr"


def place_of(j: dict) -> Place:
    return tuple(j["after"]), j["part"]


def lean_part(p) -> str:
    return f".bits {p}" if isinstance(p, int) else f".{p}"


def lean_place(s: Place) -> str:
    return "⟨[" + ", ".join(map(lean_part, s[0])) + f"], {lean_part(s[1])}⟩"


def lean_who(w) -> str:
    """A `Tx.Who`: `("signer", (key's place, signature))`, `("sender", place)`, `("listed", (place, reference, bits))`,
    `("sibling", (reference of the code, parts of the data, its references))`, `("siblingIn", (the references that lead to the cell with the code, `sibling_in`))`, `("siblingOf", (the contract's own code or a cell of it as Lean writes it, parts, references))`, `("op", number)`, `("bounced", None)`, ..."""
    kind, x = w
    if kind in ("self", "bounced", "clock", "anybody", "anyExternal", "anyInternal"):
        return f".{kind}"
    if kind == "op":
        return f".op {x}"
    if kind == "signer":
        sig = " ".join(map(str, x[1]))
        return f".signer {lean_place(x[0])} " + (f"(.{sig})" if " " in sig else f".{sig}")
    if kind == "senderIn":
        return f".senderIn {lean_list(x[0], str)} {lean_place(x[1])}"
    if kind == "sender":
        return f".sender {lean_place(x)}"
    if kind in IN_CELL:
        return lean_in_cell(kind, x, lean_place(x[1]))
    if kind == "listed":
        return f".listed {lean_place(x[0])} {x[1]} {x[2]}"
    path, (code, parts, refs) = x if kind == "siblingIn" else ((), x)

    def part(p) -> str:
        if p[0] == "lit":
            return ".lit [" + ", ".join("true" if c == "1" else "false" for c in p[1]) + "]"
        return (f".field {lean_place(p[1])}" if p[0] == "field" else f".fieldIn {lean_list(p[1], str)} {lean_place(p[2])}" if p[0] == "fieldIn" else
                f".any {p[1]}" if p[0] == "any" else f".{p[0]}")

    def cells(l) -> str:
        """An `InitCells`."""
        if not l:
            return ".nil"
        (k, *y), rest = l[0], cells(l[1:])
        if k == "free":
            return ".free"
        return f"({f'.{k}' if k in ('any', 'me') else f'.data {lean_list(y[0], str)} {y[1]}' if k == 'data' else f'.cell {lean_list(y[0], part)} {cells(y[1])}'} {rest})"
    if kind == "sibling":
        return f".sibling {code} {lean_list(parts, part)} {lean_list(refs, lambda r: 'none' if r is None else f'some {r}')}"
    if kind == "siblingOf":
        return f".siblingOf {code} {lean_list(parts, part)} {cells(refs)}"
    return f".siblingIn {lean_list(path, str)} {code} {lean_list(parts, part)} {cells(refs)}"


def init_part(p) -> tuple:
    """A part of the data of a contract by which it is known (`Tx.InitPart`): `("lit", bits)`, `("me",)`, `("field", place)`, `("addr",)`, `("any", bits)`,
    `("fieldIn", path, place)`, `("free",)`."""
    if isinstance(p, str):
        return (p,)
    if isinstance(p, int):
        return "any", p
    return ("lit", p["lit"]) if "lit" in p else ("fieldIn", tuple(p["path"]), place_of(p["field"])) if "path" in p else ("field", place_of(p["field"]))


def sibling_of(j: dict) -> tuple:
    """What the probe says of a contract with a code of the data: `(reference, parts, references)`."""
    return j["code"], tuple(map(init_part, j["parts"])), tuple(j["refs"])


def sibling_in(j: dict) -> tuple:
    """`sibling_of`, of what the engine says (`Who.siblingIn`; `Who.siblingOf`: instead of the reference the contract's own code or a cell of it, as Lean writes it): its references (`Tx.InitCells`) `("any",)`, `("data", path, reference)`, `("cell", parts, references)`,
    `("me",)` (those of its own address: none in a transaction), `("free",)`."""
    def cell(x) -> tuple:
        if x is None or isinstance(x, str):
            return ("any",) if x is None else (x,)
        if isinstance(x, int):
            return "data", tuple(j["path"]), x
        return ("data", tuple(x["path"]), x["ref"]) if "ref" in x else ("cell", tuple(map(init_part, x["parts"])), tuple(map(cell, x["refs"])))
    code = j["code"] if "own" not in j else f"(TvmLean.Tx.cellAt {j['own']} {lean_list(j['at'], str)})" if "at" in j else j["own"]
    return code, tuple(map(init_part, j["parts"])), tuple(map(cell, j["refs"]))


def lean_list(xs, f) -> str:
    return "[" + ", ".join(map(f, xs)) + "]"


class Path_:
    """What the probe said of one path that commits."""

    def __init__(self, j: dict, n: int):
        self.j, self.kind = j, j["kind"]
        self.id = f"{'ext' if self.kind == 'external' else 'int'}{n}"
        self.fields = [(place_of(f["place"]), f["kind"]) for f in j["fields"]]
        self.kept_all = j["dataKept"]
        self.kept = [place_of(p) for p in j.get("kept", [])]
        self.rest_kept = self.kept_all or j.get("restKept", False)
        self.senders = [place_of(p) for p in j.get("from", [])]
        self.sigs = [(place_of(s["key"]), tuple(s["sig"])) for s in j.get("sigs", [])]
        self.siblings = [sibling_of(s) for s in j.get("siblings") or []]
        self.lists = [(place_of(s["place"]), s["ref"], s["bits"]) for s in j.get("lists") or []]
        self.counters = [(place_of(c["place"]), c["w"], c["q"]) for c in j.get("counters", [])]
        self.quiet, self.code_kept = j["quiet"], j["codeKept"]
        self.to = [place_of(p) for p in j.get("to", [])]
        self.back, self.within, self.once = (j.get(k, False) for k in ("back", "within", "once"))

    def rename(self, f) -> None:
        """Every place by the function `f` (one name for the forms an address takes)."""
        self.fields = [(f(p), k) for p, k in self.fields]
        self.kept, self.senders, self.to = ([f(p) for p in x] for x in (self.kept, self.senders, self.to))
        self.sigs = [(f(k), s) for k, s in self.sigs]
        self.counters = [(f(p), w, q) for p, w, q in self.counters]
        self.lists = [(f(p), i, n) for p, i, n in self.lists]
        self.siblings = [(c, tuple(("field", f(p[1])) if p[0] == "field" else p for p in ps), rs) for c, ps, rs in self.siblings]

    def keeps(self, s: Place) -> bool | None:
        """Whether the field is kept; `None`: the path does not know it."""
        if self.kept_all or s in self.kept:
            return True
        return False if any(p == s for p, _ in self.fields) else None

    def who(self) -> list:
        """What the message is authorised by: the sender an address of the data, a signature."""
        return ([("sender", p) for p in self.senders] + [("signer", s) for s in self.sigs] +
                [("listed", s) for s in self.lists] + [("sibling", s) for s in self.siblings])


def probe_paths(log: str) -> list[Path_]:
    out, count = [], {}
    for m in re.finditer(r"^\[check\] \[probe\] (\{.*\})$", log, re.M):
        j = json.loads(m.group(1))
        for t in j.get("path", {}).get("trail", []):
            t["raw"] = ""  # (what Lean prints: long, and the words do not need it)
        count[j["kind"]] = count.get(j["kind"], 0) + 1
        out.append(Path_(j, count[j["kind"]]))
    # an address that is none on some path: the field is `optAddr` everywhere
    opt = {p for x in out for p, k in x.fields if k == "none"}
    while True:
        def ren(s: Place) -> Place:
            after: tuple = ()
            for part in (*s[0], s[1]):
                part = "optAddr" if part == 267 and (after, "optAddr") in opt else part
                after = (*after, part)
            return after[:-1], after[-1]
        before = len(opt)
        opt |= {ren(p) for x in out for p, k in x.fields if k == "none"}
        if len(opt) == before:
            break
    for x in out:
        x.rename(ren)
    return out


def layout_of(paths: list[Path_]) -> list[tuple[Place, str]]:
    """The fields of the data: those of the longest list of them that agrees with most paths."""
    votes: dict = {}
    for x in paths:
        for p, k in x.fields:
            votes.setdefault(p[0], {}).setdefault(p, []).append(k)
    out, after = [], ()
    while after in votes:
        best = max(votes[after].items(), key=lambda kv: (len(kv[1]), str(kv[0])))
        kinds = [k for k in best[1] if k not in ("none",)]
        kind = max(set(kinds), key=lambda k: (kinds.count(k), k)) if kinds else "addr"
        out.append((best[0], kind if not re.fullmatch("[01]+", kind) else "bits"))
        after = (*after, best[0][1])
    return out


def cover(sets: list[list]) -> list:
    """Few things, one at least of each list."""
    left, out = [s for s in sets if s], []
    while left:
        seen = [w for s in left for w in dict.fromkeys(s)]
        best = max(dict.fromkeys(seen), key=seen.count)
        out.append(best)
        left = [s for s in left if best not in s]
    return out


class Rule:
    """A rule to prove, or why none is stated."""

    def __init__(self, name: str, topic: str, lean: str, who: list | None = None, bad: list[Path_] | None = None, **info):
        self.name, self.topic, self.lean, self.who, self.info = name, topic, lean, who or [], info
        self.bad = [p.id for p in bad or []]
        self.status = "chosen" if not self.bad else "NOT shown"

    def json(self) -> dict:
        return {"name": self.name, "topic": self.topic, "lean": self.lean, "status": self.status, "paths": self.bad,
                "who": self.who, **self.info}


def carried_signed(paths: list[Path_], w: int, q: int) -> bool | None:
    """Whether the `w` bits at the bit `q` of the body are in what is signed on all these paths; None: not seen."""
    from standard_rests import covers
    said = [[covers(tuple(sig), q, w) for _, sig in p.sigs] for p in paths]
    if said and all(any(x) for x in said):
        return True
    return False if any(l and all(x is False for x in l) for l in said) else None


def choose(paths: list[Path_], fields: list[tuple[Place, str]], scope: str = "all") -> list[Rule]:
    """The rules to state, from what the probe said of the paths, and those that some path breaks. `scope`: `all`, or the kind of
    message that alone is followed."""
    ext = [p for p in paths if p.kind == "external"]
    rules: list[Rule] = []

    def rule(name: str, topic: str, lean: str, need: list[Path_], **info) -> Rule:
        """`lean who`, for the paths `need` that must be authorised: by few, or no rule."""
        who = cover([p.who() for p in need])
        r = Rule(name, topic, f"{lean} {lean_list(who, lean_who)}", who, [p for p in need if not p.who()], **info)
        rules.append(r)
        return r

    # external messages
    if scope != "int":
        rule("ExternalMessages", "external", "Tx.ExternalSigned", ext, none=not ext)
    if ext:
        common = [c for c in ext[0].counters if all(c in p.counters for p in ext)]
        if common:
            s, w, q = common[0]
            rules.append(Rule("CounterGuard", "replay", f"Tx.CounterGuard {lean_place(s)} {w} {q}",
                              place=s, width=w, body=q, signed=carried_signed(ext, w, q)))
        else:
            rules.append(Rule("CounterGuard", "replay", "", bad=[p for p in ext if not p.counters] or ext))
    # signed messages inside internal ones: by a counter, or from somebody the data names
    inside = [p for p in paths if p.kind == "internal" and not (p.quiet and p.kept_all)]
    signed = [p for p in inside if p.j.get("signature")]
    if signed:
        common = [c for c in signed[0].counters if all(c in p.counters for p in signed)]
        named = [[w for w in p.who() if w[0] != "signer"] for p in inside if p not in signed]
        lost = [p for p in inside if p not in signed and not any(w[0] != "signer" for w in p.who())]
        if common and not lost:
            s, w, q = common[0]
            who = cover(named)
            rules.append(Rule("InsideGuard", "inside", f"Tx.InsideGuard {lean_place(s)} {w} {q} {lean_list(who, lean_who)}", who,
                              place=s, width=w, body=q, signed=carried_signed(signed, w, q)))
        else:
            rules.append(Rule("InsideGuard", "inside", "", bad=lost + [p for p in signed if not p.counters] or signed))
    # the data
    r = rule("DataChanges", "data", "Tx.DataKept", [p for p in paths if not p.kept_all])
    whole = r.status == "chosen"
    for i, (s, kind) in enumerate(fields):
        moved = [p for p in paths if p.keeps(s) is False]
        if whole and moved:
            continue  # said by `DataChanges`
        rule(f"Field{i}", "field", f"Tx.FieldKept {lean_place(s)}", moved, field=i, kind=kind)
    if not whole:
        known = [(*fields[-1][0][0], fields[-1][0][1])] if fields else [()]
        rule("RestOfData", "rest", f"Tx.RestKept {lean_list(known[0], lean_part)}", [p for p in paths if not p.rest_kept])
    # messages
    loud = [p for p in paths if not p.quiet]
    r = rule("Sending", "send", "Tx.SendsBy", loud)
    if r.status != "chosen":
        rule("SendsBack", "back", "Tx.SendsBack", [p for p in loud if not p.back])
    if r.status != "chosen":
        rule("SendsWithin", "within", "Tx.SendsWithin", [p for p in loud if not p.within])
        rule("SendsOnce", "once", "Tx.SendsOnce", [p for p in loud if not p.once])
    if loud and all(p.to for p in loud):
        rules.append(Rule("SendsTo", "to", "Tx.SendsTo " + lean_list(to := cover([p.to for p in loud]), lean_place), places=to))
    # code
    installs = [p for p in paths if not p.code_kept]
    if installs:
        rule("NewCode", "code", "Tx.CodeBy", installs)
    return rules


def notes_on(paths: list[Path_], fields: list) -> list[tuple[str, str]]:
    """What the probe saw and no rule says."""
    notes = []
    blind = [p.id for p in paths if p.j.get("signature") and not p.sigs]
    if blind:
        notes.append(("a signature is checked, but not with a key the tool finds among the fields of the data, or not of a part of the "
                      "message it knows: " + ", ".join(blind),
                      "подпись проверяется, но не ключом, который инструмент нашёл среди полей данных, или не для известной ему части "
                      "сообщения: " + ", ".join(blind)))
    if len(paths) > 1 and not fields:
        notes.append(("the fields of the data were not found (the code does not read them one after another from its start)",
                      "поля данных не найдены (код не читает их подряд с начала)"))
    return notes


# ---- the invariant "the data keeps its form"

def form_inv(fields: list[tuple[Place, str]], dicts: dict[int, int] = {}) -> str:
    """The data starts with the fields the code reads, whatever their values; `dicts`: the fields that are dictionaries, each with the
    size of its keys, well formed (every lookup ends)."""
    vars_, items = [], []
    for i, ((_, part), kind) in enumerate(fields):
        x = f"x{i}"
        if i in dicts:
            vars_.append(f"({x} : Option Cell)"); items.append(f".dict {x}")
        elif part == "coins":
            vars_.append(f"({x} : Nat)"); items.append(f".coins {x}")
        elif part == "optAddr":
            vars_.append(f"({x} : Option Layout.Addr)"); items.append(f".optStdAddr {x}")
        elif part == "msgAddr":
            vars_.append(f"({x} : BitString)"); items.append(f".msgAddr {x}")
        elif kind == "addr" and part == 267:
            vars_.append(f"({x} : Layout.Addr)"); items.append(f".stdAddr {x}")
        elif kind == "int" or part == 1:
            vars_.append(f"({x} : Int)"); items.append(f".int {part} {x}")
        else:
            vars_.append(f"({x} : Nat)"); items.append(f".uint {part} {x}")
    return ("-- contract-check: invariant Inv\n\n"
            "/-- The data keeps the form the code reads: it starts with these fields, whatever their values. -/\n"
            "def Inv (data : Option Cell) : Prop :=\n  ∃ " + " ".join(vars_) + ",\n    Layout.Starts data [" +
            ", ".join(items) + "]" + "".join(f" ∧ Dict.WF x{i} {n}" for i, n in dicts.items()) + "\n")


# ---- the runs

class ToolFailed(Exception):
    """Every run ended before it looked at anything of the code, by a fault of the tool: that says nothing, and is no `not proved`."""


def run_check(code: str, inv: str, work: Path, name: str, extra: list[str]) -> tuple[bool, str, str]:
    """One run of contract_check.py: whether it proved, what it printed, the checker's own output."""
    inv_path, out = work / f"{name}.inv.lean", work / f"{name}.lean"
    inv_path.write_text(inv)
    for x in (".log", ".json"):  # (of an earlier run by this name)
        out.with_suffix(x).unlink(missing_ok=True)
    cmd = [sys.executable, str(HERE / "contract_check.py"), code, str(inv_path), "--name", name, "--out", str(out), *extra]
    p = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = out.with_suffix(".log")
    return p.returncode == 0, p.stdout, log.read_text(errors="replace") if log.exists() else ""


def not_shown(printed: str) -> dict[str, int]:
    """The rules a run did not show, each with the number of paths."""
    out: dict[str, int] = {}
    for m in re.finditer(r"the rule (.+?) (?:is|are) not shown", printed):
        for r in m.group(1).split(", "):
            r = r.split(".")[-1]
            out[r] = out.get(r, 0) + 1
    return out


def large(code: str) -> bool:
    """Whether the paths of the code are too many to be asked one by one: by the size of the code."""
    import base64
    try:
        size = len(base64.b64decode(code[4:])) if code.startswith("b64:") else Path(code).stat().st_size
    except (OSError, ValueError):
        return False
    return size > LARGE


def pay_rules(paths: list[Path_], scope_ok: bool) -> list[Rule]:
    """Who makes the account pay for the gas of an external message (`Check.RunsPay`): the signers of the paths that take effect,
    and with the counter of the data, if all of them carry one. `scope_ok`: every such path is known."""
    ext = [p for p in paths if p.kind == "external"]
    who = cover([[w for w in p.who() if w[0] == "signer"] for p in ext])
    bad = [p for p in ext if not any(w[0] == "signer" for w in p.who())]
    rules = [Rule("PaysOnlySigned", "pays", f"Tx.Authorised {lean_list(who, lean_who)}", who, bad, none=not ext and scope_ok)]
    common = [c for c in ext[0].counters if all(c in p.counters for p in ext)] if ext else []
    if common:
        s, w, q = common[0]
        rules.append(Rule("PaysOnlyCounted", "payscounted", f"Tx.Counted {lean_place(s)} {w} {q}", place=s, width=w, body=q))
    return rules


DOC = {
    "external": "An external message takes effect only so signed.",
    "replay": "An external message takes effect only with the counter of the data, which then grows.",
    "inside": "An internal message from nobody else does something only with the counter of the data, which then grows.",
    "data": "The data changes only by such a message.",
    "field": "This field of the data changes only by such a message (with no place: never).",
    "rest": "The data after its known fields, and its references, change only by such a message (with no place: never).",
    "send": "Only such a message makes the contract send anything (with no place: it sends nothing).",
    "back": "Not told by such a message, the contract sends only back to the sender.",
    "within": "Not told by such a message, the contract sends no more than the message brought.",
    "once": "Not told by such a message, the contract sends one message at most.",
    "to": "Whatever the contract sends goes to one of these addresses of the data.",
    "code": "A code is installed only by such a message.",
}


def rules_text(rules: list[Rule]) -> str:
    out = []
    for r in rules:
        if r.topic in ("replay", "inside"):
            # by its own name: `contract_check.py` adds `no_replay`
            out.append(f"-- contract-check: rule {r.lean}\n")
        else:
            out.append(f"-- contract-check: rule {r.name}\n/-- {DOC[r.topic]} -/\n"
                       f"def {r.name} : Tx.Env → Cell → Cell → Cell → Prop :=\n  {r.lean}\n")
    return "\n" + "\n".join(out)


def run(code: str, inv_text: str | None, work: Path, name: str, extra: list[str]) -> bool:
    import standard_html
    import standard_page
    t0 = time.time()
    # of each run, whether the tool failed before it looked at anything, and why
    faults: list[str | None] = []

    def ask(code: str, inv: str, work: Path, module: str, extra: list[str]) -> tuple[bool, str, str]:
        """`run_check`, its fault noted."""
        ok, printed, log = run_check(code, inv, work, module, extra)
        out = work / f"{module}.json"
        why = None if ok else verdicts.tool_failed(json.loads(out.read_text()) if out.exists() else None, printed)
        seen = Path(os.environ.get("ENGINE_LOG", os.devnull))
        looked = re.search(r"^\[check\] \[probe\] ", log, re.M) or seen.is_file() and "[masters] {" in seen.read_text(errors="replace")
        faults.append(None if looked else why)
        return ok, printed, log
    say = lambda s: print(f"contract-check: {s}", flush=True)
    given = None
    if inv_text:
        given = "\n".join(l for l in inv_text.splitlines() if not re.match(r"\s*--\s*contract-check:\s*rules\s+standard", l)) + "\n"
    has_code = given is not None and re.search(r"^\s*--\s*contract-check:\s*code\s", given, re.M) is not None
    any_code = "" if has_code else f"-- contract-check: code {ANY_CODE}\n"
    # `--timeout` is the time for all of it: every run gets what is left
    i = extra.index("--timeout") if "--timeout" in extra else None
    budget = int(extra[i + 1]) if i is not None else 14400
    extra = extra if i is None else extra[:i] + extra[i + 2:]
    # the probe finds the fields of the data by what the steps know of them: the engine is for the runs of the rules
    steps = [x for x in extra if x not in ("--engine", "--engine-only")]
    left = lambda: max(60, int(budget - (time.time() - t0)))
    def finish(result: dict, parts: list, paths: list[Path_], ok: bool, log: str = "") -> bool:
        """Who pays for the gas, the answers, the pages: of both ways to follow the code."""
        proved = any(p["proved"] for p in parts)
        # who pays for the gas: of the runs that fail too, so apart (and whether or not every path that commits was followed)
        gas = [Rule("PaysOnlySigned", "pays", f"Tx.Authorised {lean_list(result['payers'], lean_who)}", result["payers"], none=not result["payers"])
               ] + ([Rule("PaysOnlyCounted", "payscounted", result["counted"]["lean"], **{k: result["counted"][k] for k in ("place", "width", "body")})] if "counted" in result else []) if "payers" in result else pay_rules(paths, ok) if given is None and (ok or any(p.kind == "external" for p in paths)) else []
        def paid(rs: list, module: str) -> list[str] | None:
            """The run of these rules together: none if it proved them, else what it said."""
            t1 = time.time()
            both = rs[0].lean if len(rs) == 1 else "fun e old => " + " ∧ ".join(f"{r.lean} e old" for r in rs)
            good, printed, _ = ask(code, ANY_INV + any_code + f"-- contract-check: payer {both}\n", work, module, ["--only", "pays_ext", *extra, "--timeout", str(left())])
            why = sorted(set(re.findall(r"the gas: (.+)", printed)))[:4] or [printed[-600:]]
            for r in rs if good or len(rs) == 1 else []:
                r.status = "shown" if good else "NOT shown"
                r.info |= {"seconds": round(time.time() - t1), "module": str(work / f"{module}.lean")} | ({} if good else {"why": why})
            say(f"{' and '.join(r.name for r in rs)}: {'shown' if good else 'NOT shown'}, {time.time() - t1:.0f} s")
            return None if good else why
        # (of the same runs: in one, and if that does not show them one by one)
        chosen = [r for r in gas if r.status == "chosen"]
        if len(chosen) > 1 and time.time() - t0 < budget:
            paid(chosen, name + "Pays")
        for r in gas:
            if r.status == "chosen" and time.time() - t0 < budget:
                paid([r], name + r.name)
        if faults and all(faults):
            raise ToolFailed(faults[0][:2000])
        result["gas"] = [r.json() for r in gas]
        # after it has paid, a run may fail (exceptions the probe met): then nothing is saved, the counter neither
        result["failsPaid"] = sorted(set(re.findall(r"^\[check\] \[accepted, fails\] (.+)$", log, re.M)), key=lambda x: (len(x), x))
        import standard_counter
        result.setdefault("otherSignatures", sorted(standard_counter.other_signatures(log)))
        result |= {"proved": proved, "parts": parts, "invariant": given is not None, "seconds": round(time.time() - t0)}
        # the answers of the first screen (standard_answers.py): with their words, and the verdicts alone
        try:
            result["questions"] = standard_page.questions(result)
        except Exception as ex:  # (a reading of the theorems: they stand without it)
            say(f"the answers could not be put in words: {type(ex).__name__} {ex}")
            result["questions"] = []
        result["answers"] = {q["topic"]: q["verdict"] for q in result["questions"]}
        out = work / f"{name}.standard.json"
        out.write_text(json.dumps(result, ensure_ascii=False, indent=1))
        for lang in ("en", "ru"):
            (work / f"{name}.standard{'' if lang == 'en' else '.ru'}.md").write_text(standard_page.page(result, lang))
        (work / f"{name}.standard.html").write_text(standard_html.page(result))
        print(standard_page.brief(result))
        say(f"{out}, and the pages beside it; {time.time() - t0:.0f} s")
        return proved

    # the engine first: who may do what, in one search (standard_large.py); `STANDARD_LARGE`: 1: by it alone, 0: path by path alone. (A user's invariant is for the paths.)
    way, lists = os.environ.get("STANDARD_LARGE"), None

    def end_lists() -> bool:
        return finish(lists, lists["parts"], [], lists["probe"]["complete"] or "ext" not in lists["probe"]["stopped"])

    if given is None and way != "0":
        import standard_large
        lists = {"name": name, "code": code, "library": "--as-library" in extra, "assumed": [], "dicts": {}} | standard_large.explore(
            code, work, name, extra, left, say, ask, Rule, lean_who, lean_place, lean_list)
        if way == "1" or large(code) or any(p["proved"] and p["scope"] == "all" for p in lists["parts"]) or left() <= 60:
            return end_lists()
        say(f"not every kind of transaction was followed to its ends, {time.time() - t0:.0f} s: a code this small path by path")
    # every path by itself first: a path that meets a proved one (`check.cut`) is not asked
    asked = (given or ANY_INV) + any_code + "-- contract-check: rule Tx.Probe\n"
    base = ["--only", "runs_ext,runs_int", "--progress"]
    ok, printed, log = ask(code, asked, work, name + "Probe", [*base, *steps, "--timeout", str(min(budget // 2, left())), "--cut", "0"])
    merged = False
    if not ok and "stopped by a budget" in printed and "stopped where no rule" not in printed:
        first = log
        ok, printed, log = ask(code, asked, work, name + "Probe", [*base, *steps, "--timeout", str(left())])
        merged = True
        if not ok and len(probe_paths(first)) > len(probe_paths(log)):
            log = first
    if not ok and lists:
        say(f"nor was every path so, {time.time() - t0:.0f} s: what the engine has shown")
        return end_lists()
    paths = probe_paths(log)
    result: dict = {"name": name, "code": code, "probe": {"complete": ok, "merged": merged, "seconds": round(time.time() - t0)},
                    "paths": [dict(p.j, id=p.id) for p in paths]}
    m = re.search(r"the code ([0-9a-f]{64})", printed)
    result["hash"] = m.group(1) if m else ""
    # what the theorems assume beyond the model (`--as-library`): shown beside the verdict
    result["library"] = "--as-library" in extra
    result["assumed"] = []
    say(f"the probe {'passed' if ok else 'did NOT finish every path'}: {len(paths)} path(s) that commit, {time.time() - t0:.0f} s")
    failed = set() if ok else {k for k in KIND if f"== runs_{k} " in printed}
    if not ok:
        result["probe"]["report"] = printed[:6000]
        failed = failed or set(KIND)
    fields = layout_of(paths)
    # a list of addresses in the data (plugins, extensions): asked again with it well formed, the runs know whom it has
    sizes = {int(n) for n in re.findall(r"^\[check\] \[dict\] (256|264)$", log, re.M)}
    seen = {i: {k for x in paths for q, k in x.fields if q == p} for i, (p, _) in enumerate(fields) if p[1] == 1}
    bits = [i for i, ks in seen.items() if ks & {"0", "1"} and not ks & {"int", "num"}]
    dicts: dict[int, int] = {}
    if given is None and ok and len(sizes) == 1 and len(bits) == 1 and any(
            x.kind == "internal" and not x.who() and not (x.quiet and x.kept_all) for x in paths):
        dicts = {bits[0]: sizes.pop()}
        ok2, _, log2 = ask(code, form_inv(fields, dicts) + any_code + "-- contract-check: rule Tx.Probe\n", work, name + "Probe2",
                                 ["--only", "runs_int", "--progress", *steps, "--timeout", str(left()), "--cut", "0"])
        again = probe_paths(log2)
        if ok2 and any(x.lists for x in again):
            paths = [x for x in paths if x.kind == "external"] + [x for x in again if x.kind == "internal"]
            result["paths"] = [dict(p.j, id=p.id) for p in paths]
        else:
            dicts = {}
        say(f"a list of addresses in field{bits[0]}: " + ("asked again with it" if dicts else "no message is known by it") + f", {time.time() - t0:.0f} s")
    result["dicts"] = {str(i): n for i, n in dicts.items()}
    result["fields"] = [{"place": s, "kind": k} for s, k in fields]
    result["notes"] = notes_on(paths, fields)

    def prove(scope: str) -> dict:
        """The rules of the paths in the scope (`all`, or the messages of one kind) chosen and proved, those that are not shown
        dropped."""
        mine = paths if scope == "all" else [p for p in paths if p.kind == KIND[scope]]
        rules = choose(mine, fields, scope)
        # with a setter of the code the rules are of the transactions while the code is this one
        fixed = not has_code and all(p.code_kept for p in mine)
        form = scope == "all" and given is None and bool(fields)
        part: dict = {"scope": scope, "proved": False, "turns": []}
        module = name if scope == "all" else name + scope.capitalize()
        only = [] if scope == "all" else ["--only", f"runs_{scope},runs_{scope}Old"]
        while time.time() - t0 < budget and len(part["turns"]) < 9:
            now = [r for r in rules if r.status == "chosen"]
            if not now:
                break
            head = "" if fixed or has_code else any_code
            inv = given or (form_inv(fields, dicts) if form else ANY_INV)
            t1 = time.time()
            ok, printed, _ = ask(code, inv + head + rules_text(now), work, module, [*only, *extra, "--timeout", str(left())])
            part["turns"].append({"seconds": round(time.time() - t1), "form": form, "rules": [r.name for r in now], "proved": ok})
            if ok:
                part["proved"], part["module"] = True, str(work / f"{module}.lean")
                result["assumed"] = re.findall(r"^  assumed: (.+)$", printed, re.M)
                for r in now:
                    r.status = "shown"
                break
            bad = not_shown(printed)
            lost = [r for r in now if r.name in bad]
            for r in lost:
                r.status, r.info["runs"] = "NOT shown", bad[r.name]
            dropped = []
            if form and re.search(r"the data left is not shown|stopped", printed):
                form = False
                dropped.append("the form of the data")
            if fixed and "the action list is not shown" in printed:
                fixed = False
                dropped.append("no new code")
            say(f"{scope}, turn {len(part['turns'])}: not shown: " + ", ".join([r.name for r in lost] + dropped))
            if not lost and not dropped:
                part["failure"] = printed[:6000]
                break
        return part | {"rules": [r.json() for r in rules], "form": form and part["proved"], "codeFixed": fixed and part["proved"]}

    parts = [prove("all")] if ok else []
    if not (parts and parts[0]["proved"]):
        # what one kind of message can do, if the other or tick-tock is not followed to its end
        parts += [prove(k) for k in KIND if k not in failed and any(p.kind == KIND[k] for p in paths)]
    if lists and not any(p["proved"] for p in parts) and any(p["proved"] for p in lists["parts"]):
        return end_lists()
    return finish(result, parts, paths, ok, log)
