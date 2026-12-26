"""The counter of the data in the way for large codes (standard_large.py): which number of the data guards what is signed, from what the first run of the engine writes at the ends
of the runs (`[ends]`, `countsJson` of TvmLean/Proofs/Engine/Counter.lean), and the rule for the second (`Tx.CounterBy`, TvmLean/Proofs/Tx/Counter.lean).

A line of the log: the numbers of the data the message carries (`carried`: after which parts of the data, in how many bits, the bits of the body), each with whether it `grows` (`null`: the
engine did not see it here, the data come out of a loop); the numbers that become no smaller (`kept`, `null`: not seen); the parts from which on the data stay as they are (`rest`).

The choice decides nothing: the rule is a theorem or it is not shown."""

from __future__ import annotations

import json
import re
from pathlib import Path

from standard_names import SIGNERS
from standard_rests import covers, sig_of, unsigned


def ends(log: Path) -> list[dict]:
    if not log.exists():
        return []
    return [json.loads(l[7:]) for l in log.read_text(errors="replace").splitlines() if l.startswith("[ends] {")]


def carried(e: dict) -> set[tuple]:
    """The counters an end does not speak against: the message carries the number, and it grows or may grow."""
    return {(tuple(c["after"]), c["width"], c["w"], c["q"]) for c in e["carried"] if c["grows"] is not False}


def follows(after: list, rest: list | None) -> bool:
    """Whether the field after the parts `after` is among what follows the parts `rest`: these are its first, or the last of them, so many bits, is a part of the bits there."""
    if rest is None:
        return False
    n = len(rest)
    if after[:n] == rest:
        return True
    return n > 0 and after[:n - 1] == rest[:-1] and len(after) >= n and isinstance(after[n - 1], int) and isinstance(rest[-1], int) and rest[-1] <= after[n - 1]


def inside(after: list, width, kept: list | None) -> bool:
    """Whether the field is one of `kept` (`[after, width]`), or some of the bits of one."""
    for l, n in kept or []:
        if (l, n) == (after, width):
            return True
        if not isinstance(width, int) or not isinstance(n, int):
            continue
        if l == after and width <= n:
            return True
        k = len(l)
        if after[:k] == l and len(after) == k + 1 and isinstance(after[k], int) and after[k] + width <= n:
            return True
        if k and len(after) == k and after[:-1] == l[:-1] and isinstance(l[-1], int) and isinstance(after[-1], int) and l[-1] <= after[-1] and after[-1] - l[-1] + width <= n:
            return True
    return False


def keeps(e: dict, after: tuple, width: int) -> bool:
    """Whether the number at the place becomes no smaller at this end, or may: not seen."""
    return e["same"] or e["kept"] is None or inside(list(after), width, e["kept"]) or follows(list(after), e["rest"])


def other_signatures(log: str) -> set[str]:
    """The instructions met in a run that can check a signature, but for `CHKSIGNU` and `CHKSIGNS` (`otherSignature?`, TvmLean/Proofs/Check/FastStep.lean): what is signed so, and whether it is in a message
    of another contract, the reports do not see."""
    return set(re.findall(r"^\[check\] \[signature\] (\w+)$", log, re.M))


def signs(r) -> bool:
    """Whether the record is of an internal message on whose way a signature was checked: by the instructions that have run (`signed`), not only by what the conditions say of it."""
    return r.kind == "int" and (getattr(r, "signed", True) or any(w[0] in SIGNERS for w in r.who))


def within(rs: list, kind: str, at: tuple) -> bool | None:
    """Whether the `w` bits at the bit `q` of the body (`at`: `(w, q)`) are part of what is signed, wherever a signed message of the kind does something; None: not seen."""
    mine = [r for r in rs if r.kind == kind and (kind == "ext" or signs(r))]
    said = [[covers(sig_of(w), at[1], at[0]) for w in r.who if w[0] in SIGNERS] for r in mine]
    if mine and all(any(x) for x in said):
        return True
    return False if any(l and all(x is False for x in l) for l in said) else None


def signed_for(es: list[dict], rs: list) -> tuple[list[tuple], bool]:
    """How the contract knows for which account a message was signed: the places of the numbers of the data that every signed message that does something carries in what is signed, compared with the data's, and
    that do not grow; and whether every one has the contract's own address there."""
    signed = [e for e in es if e["kind"] == "ext" or e.get("signed", True)]
    sigs = {k: [sig_of(w) for r in rs if r.kind == k for w in r.who if w[0] in SIGNERS] for k in ("ext", "int")}
    if not signed:
        return [], False

    def of(e: dict) -> set:
        mine = sigs.get(e["kind"], [])
        # (read in the body itself, as the counter is)
        out = {(tuple(c["after"]), c["width"]) for c in e["carried"] if c["grows"] is not True and within(rs, e["kind"], (c["w"], c["q"]))}
        for x in e.get("for", []):
            read, what = x["read"], x["is"]
            itself = any(s[0] != "last" and not read["path"] and s[1] <= read["from"] < s[1] + 512 for s in mine)
            if not mine or itself or any(unsigned(s, read) for s in mine):
                continue
            if what == "me":
                out.add("me")
            elif not what["path"] and isinstance(what["place"]["part"], int):
                out.add((tuple(what["place"]["after"]), what["place"]["part"]))
        return out
    common = set.intersection(*map(of, signed))
    # (a number that grows on some way is a counter; one of a few bits tells no accounts apart)
    counters = {(tuple(c["after"]), c["width"]) for e in es for c in e["carried"] if c["grows"]}
    return sorted((x for x in common - {"me"} if x not in counters and x[1] >= 8), key=str), "me" in common


class Counter:
    """`c`: the counter chosen, `(after, width, w, q)`, the last two of the body of an external message, or none; `at`: these two of an internal one; `who`: who may do something inside
    without it; `bad`: the ends that forbid one; `outside`: whether any external message takes effect;
    `none`: that none does is what is proved (a counter of no bits, which cannot grow: `CounterBy.noExternal`), of a contract that reads signatures inside other messages."""

    def __init__(self, lean_place, lean_list, lean_who):
        self.c, self.at, self.who, self.bad, self.looked, self.dropped, self.outside, self.none = None, (0, 0), [], [], False, False, False, False
        # whether the counter is in what is signed, of external and of internal messages (`within`)
        self.signed = {"replay": None, "inside": None}
        self.lean_place, self.lean_list, self.lean_who = lean_place, lean_list, lean_who

    @property
    def place(self) -> tuple:
        return self.c[0], self.c[1]

    def lean(self) -> str:
        """The line of the Inv file."""
        if self.c is None or self.dropped:
            return ""
        return f"-- contract-check: rule Tx.CounterBy {self.lean_place(self.place)} {self.c[2]} {self.c[3]} {self.at[0]} {self.at[1]} {self.lean_list(self.who, self.lean_who)}\n"

    def lost(self, printed: str) -> bool:
        """Whether the run that did not prove the rules may prove `Tx.Guarded` alone: it was the counter that was not shown. From then on it is not stated."""
        if self.c is None or "counter" not in printed and "an external message that leaves the data as they are" not in printed:
            return False
        self.dropped = True
        return True

    def pays(self) -> dict | None:
        """The rule for who makes the account pay for the gas of an external message (`Tx.Counted`)."""
        return None if self.c is None or not self.outside or self.none else {"place": self.place, "width": self.c[2], "body": self.c[3], "lean": f"Tx.Counted {self.lean_place(self.place)} {self.c[2]} {self.c[3]}"}

    def paths(self) -> list[dict]:
        """A path of the page for every place where a signed message, or any from outside the network, does something with no counter seen."""
        return [{"id": f"uncounted{i}", "kind": "external", "quiet": True, "what": [], "words": (
            f"an external message that takes effect (the run ends at `{p}`): " + en, f"внешнее сообщение, которое срабатывает (конец пути: `{p}`): " + ru)} for i, (p, en, ru) in enumerate(self.bad)]

    def rules(self, proved: bool, signed: bool, Rule) -> list:
        """The rules of the result: `proved`: the run with the rule, if it was stated. None where the ends of the external messages were not all seen."""
        if not self.looked:
            return []
        out = []
        if self.none:
            r = Rule("Guarded.NoExternal", "external", "Tx.ExternalSigned []", none=True)
            r.status = "shown"
            out = [r] if proved and not self.dropped else []
        topics = [("CounterGuard", "replay", self.c and self.c[2:])] * (not self.none) + [("InsideGuard", "inside", self.at)] * signed
        for name, topic, at in topics:
            shown = self.c is not None and not self.dropped and proved and not (topic == "inside" and any(w[0] in ("anyInternal", "anybody") for w in self.who))
            if shown:
                who = f" {self.lean_list(self.who, self.lean_who)}" if topic == "inside" else ""
                r = Rule("Guarded." + name, topic, f"Tx.{name} {self.lean_place(self.place)} {at[0]} {at[1]}{who}", self.who if topic == "inside" else None, place=self.place, width=at[0], body=at[1], signed=self.signed[topic])
            else:
                r = Rule(name, topic, "")
                r.bad = [p["id"] for p in self.paths()] if topic == "replay" else ["signed"]
            r.status = "shown" if shown else "NOT shown"
            out.append(r)
        return out


def find(log: Path, inside: list, rs: list, stopped: dict, choose, lean_place, lean_list, lean_who, others: set = frozenset()) -> Counter:
    """The counter: one that every external message that takes effect carries, and that no run makes smaller. `inside`: whose the internal messages are that do something with no number
    of the data that grows; `rs`: the places of the lists (a run let go of may do anything, with the counter too)."""
    out = Counter(lean_place, lean_list, lean_who)
    es = ends(log)
    ext = [e for e in es if e["kind"] == "ext"]
    # (inside other messages: those that carry such a number)
    counted = [e for e in es if e["kind"] == "int" and carried(e)]
    if stopped or any(r.free for r in rs):
        return out
    if not ext:
        # nothing from outside takes effect: a counter of what is signed inside, or that nothing does (if there are signatures: without them the lists say it)
        if not others and not any(map(signs, [*inside, *rs])):
            return out
        out.looked = out.none = True
        out.c, out.who = ((), 0, 0, 0), [("anyInternal", None)]
        if not counted:
            return out
    out.looked, out.outside = True, bool(ext)
    first = ext or counted
    common = set.intersection(*(carried(e) for e in first))
    if not common:
        if not ext:
            return out
        lone = [e for e in ext if not carried(e)] or first
        out.bad = [(e["place"], "no number of the data that it carries grows", "ни одно число из данных, которое оно несёт, не растёт") for e in lone][:12]
        return out
    at = lambda e, c: {x[2:] for x in carried(e) if x[:2] == c[:2]}
    least = [(c, [e for e in es if e["kind"] != "ext" and not at(e, c) and not keeps(e, c[0], c[1])]) for c in sorted(common, key=str)]
    # (of several that serve, one that is signed)
    c, lost = min(least, key=lambda x: (len(x[1]), bool(ext) and within(rs, "ext", x[0][2:]) is not True))
    if lost and not ext:
        return out
    if lost:
        out.bad = [(e["place"], "an internal message or a tick-tock transaction may make its counter smaller", "внутреннее сообщение или tick-tock может уменьшить его счётчик") for e in lost][:12]
        return out
    out.c, out.none = c, False
    who = choose(inside)
    where = [at(e, c) for e in counted if at(e, c)]
    same = set.intersection(*where) if where else {c[2:]}
    out.at = min(same) if same else c[2:]
    out.signed = {"replay": within(rs, "ext", c[2:]) if ext else None, "inside": within(rs, "int", out.at)}
    # (a message on whose way a signature is checked and that comes with no counter: nothing is said of the messages inside)
    out.who = [("anyInternal", None)] if not same or any(map(signs, inside)) else [w for w in who if w[0] != "clock"]
    return out
