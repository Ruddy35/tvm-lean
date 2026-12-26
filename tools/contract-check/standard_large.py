"""The rules of `contract-check --standard` for a contract too large for its paths to be asked one by one (standard.py): who may do what.

One statement, `Tx.Guarded F M D S T K` (TvmLean/Proofs/Tx/ActsBy.lean): the data change only by a message of one of `D`, a message leaves only by
one of `S`, a code comes only by one of `K`, and the fields `F` of the data (where the addresses asked are) change only by one of `M`; and told by none of `T` the contract sends one message at most, which carries no more than came;
whatever the data are; proved by the engine in one search, in which paths that come together are one. Two runs:

1. **the search for the lists**: `Tx.Guarded` with a mark in the place of each list, and at every place where the contract changes its data, sends or installs a code the engine writes
   in its log what the path knows of whom the message is (`[masters]`, TvmLean/Proofs/Engine/Master.lean) instead of a proof: the sender an address of the
   data, the operation (the first 32 bits of the body), a bounced message. It proves nothing;
2. **the proof** with the lists that cover all of these: those whom the data name first; what is left is done by an operation for everybody, and the
   operation is in the list (`Tx.Who.op`): so the list says all that a stranger can do, too.

A place the engine cannot go past does not stop either run (`later_free`, TvmLean/Proofs/Engine/Contexts.lean): told by one who may do anything the rest need not be
followed. The first run says why (`free`), and whoever told it to is in all lists; so an operation the page says the tool could not follow is one for which anything is
taken to be possible.

The result has the form of standard.py's, for the same pages."""

from __future__ import annotations

import copy
import json
import re
import sys
import time
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "contract-map"))

import words

INV = """-- contract-check: invariant Inv
-- contract-check: code AnyCode

/-- Any data (the rule speaks of data that are an ordinary cell). -/
def Inv (_ : Option Cell) : Prop := True

/-- Any code. -/
def AnyCode (_ : Option Slice) (_ : Cell) : Prop := True

"""

KINDS = ("ext", "int", "tt")
WHAT = {"data": ("changes the data", "меняет данные"), "send": ("makes the contract send", "заставляет контракт отправлять"),
        "code": ("installs a new code", "ставит новый код"),
        "more": ("makes it send more than came, or several messages", "заставляет отправить больше, чем пришло, или несколько сообщений")}
# in the order of the lists of `Tx.Guarded`
LISTS = ("data", "send", "more", "code")


def whose(w) -> tuple:
    """Whose a message is, from the log."""
    if isinstance(w, str):
        return (w, None)
    if "op" in w:
        return ("op", w["op"])
    if "key" in w:
        return ("signer", ((tuple(w["key"]["after"]), w["key"]["part"]), tuple(w["sig"])))
    if "sibling" in w:
        from standard import sibling_of
        x = sibling_of(w["sibling"])
        return "siblingIn", (tuple(w["sibling"]["path"]), x)
    s = (tuple(w["sender"]["after"]), w["sender"]["part"])
    return ("senderIn", (tuple(w["path"]), s)) if w.get("path") else ("sender", s)


class Record:
    """What one place of the code does, and whom it knows the message to be of."""

    def __init__(self, j: dict):
        self.what, self.kind, self.facts, self.place = j["what"], j["kind"], j["facts"], j["place"]
        self.stays, self.carries, self.sent = j.get("stays"), j.get("carries"), j.get("sent")
        # why the run was let go of at this place: what it does from there on was not looked at
        self.free, self.stop = j.get("free"), j.get("stop")
        self.who = [whose(w) for w in j["who"]]
        # one of several (`sender = owner | sender = admin`): for each side those it may be
        self.either = [[whose(w) for w in side] for side in j.get("either") or []]

    def keeps(self, place) -> bool:
        """Whether the new data have the address at the place put back where it was."""
        if not self.stays:
            return False
        after, part = list(place[0]), place[1]
        rest = self.stays["rest"]
        return part == "msgAddr" and after in self.stays["addrs"] or [after, part] in self.stays["nums"] or rest is not None and after[:len(rest)] == rest


NAMED = ("sender", "senderIn", "signer", "listed", "sibling", "siblingIn", "self")


def records(log: Path) -> list[Record]:
    if not log.exists():
        return []
    out = []
    for r in (Record(json.loads(l[10:])) for l in log.read_text(errors="replace").splitlines() if l.startswith("[masters] {")):
        if r.either and all(any(w[0] in NAMED for w in side) for side in r.either) and not any(w[0] in NAMED for w in r.who):
            # a place for each side: the lists hold one of each
            for side in r.either:
                s = copy.copy(r)
                s.who = [w for w in side if w[0] in NAMED]
                out.append(s)
        else:
            out.append(r)
    return out


def choose(rs: list[Record]) -> list:
    """The fewest that cover the places: those with a name first, the most often met first, then the operations of everybody; any message where nothing is known."""
    any_ = {"ext": ("anyExternal", None), "int": ("anyInternal", None), "tt": ("anybody", None)}
    out = [any_[k] for k in KINDS if any(not r.who and r.kind == k for r in rs)]
    todo = [set(r.who) for r in rs if r.who]
    for named in (True, False):
        while True:
            c = Counter(w for t in todo for w in t if (w[0] != "op") == named)
            if not c:
                break
            best = max(sorted(c, key=str), key=lambda w: c[w])
            out.append(best)
            todo = [t for t in todo if best not in t]
    return out


def op_words(n: int) -> str:
    known = words.OPS.get(n)
    return f"0x{n:08x}" + (f" ({known[0]}, {known[1]})" if known else "")


def sent_words(r: Record, places: list) -> tuple[str, str]:
    """A message the contract sends: to whom, with which operation, how much, as far as the engine saw it (`messageJson`, TvmLean/Proofs/Engine/Words.lean)."""
    j = r.sent or {}
    to, mode = j.get("to", "?"), j.get("mode")
    if to == "list":
        return "whatever a list says that came with the message", "всё, что велит список, пришедший с сообщением"
    if to == "given":
        return "a message it was given whole", "сообщение, которое ему дали готовым"
    if isinstance(to, dict):
        s = (tuple(to["place"]["after"]), to["place"]["part"])
        if not to["path"] and s in places:
            dest = (f"to the address in `field{places.index(s)}`", f"на адрес из `field{places.index(s)}`")
        else:
            dest = (("to an address of its data", "на адрес из своих данных") if not to["path"] else
                    (f"to an address of its data (in the reference {'.'.join(map(str, to['path']))})", f"на адрес из своих данных (в ссылке {'.'.join(map(str, to['path']))})"))
    else:
        dest = {"sender": ("back to whom it came from", "обратно отправителю"), "body": ("to an address the message names", "на адрес, названный в сообщении"),
                "constant": ("to an address written in the code", "на адрес, записанный в коде"), "outside": ("to the outside, as a log", "наружу, как запись в журнал"),
                "none": ("to nobody", "никому"), "computed": ("to an address it computes", "на адрес, который вычисляет"),
                "data": ("to an address of its data", "на адрес из своих данных"),
                "read": ("to an address it read", "на прочитанный им адрес")}.get(to, ("to an address the tool did not see", "на адрес, которого инструмент не увидел"))
    op = ("", "") if "op" not in j else (", with no operation (a plain transfer)", ", без операции (простой перевод)") if j["op"] is None else (
        f", with the operation `{op_words(j['op'])}`", f", с операцией `{op_words(j['op'])}`")
    amount = j.get("amount")
    if to == "outside":
        money = ("", "")
    elif r.carries:
        money = (", with no more money than came", ", не больше денег, чем пришло")
    elif mode is not None and mode & 128:
        money = (", with all the money it has, or what it did not reserve before", ", со всеми деньгами, какие есть, или с тем, что не отложено до этого")
    elif isinstance(amount, int):
        money = (f", with {amount / 1e9:g} TON" + (" and what came" if mode is not None and mode & 64 else ""), f", с {amount / 1e9:g} TON" + (" и тем, что пришло" if mode is not None and mode & 64 else ""))
    else:
        money = (", with an amount it computes" + (" and what came" if mode is not None and mode & 64 else ""), ", с суммой, которую вычисляет" + (" и тем, что пришло" if mode is not None and mode & 64 else ""))
    new = (", deploying a contract", ", разворачивая контракт") if j.get("deploys") else ("", "")
    return tuple(dest[i] + op[i] + money[i] + new[i] for i in (0, 1))


def what_words(mine: list[Record], what: list[str], places: list) -> tuple[str, str]:
    """What the places `mine` of the code do, each thing once, with the first place that does it."""
    out: tuple[list, list] = ([], [])
    lost = list(dict.fromkeys(r.free for r in mine if r.free))
    if lost:
        why = "; ".join(lost[:2]) + (" …" if len(lost) > 2 else "")
        return (f"**the tool could not follow what it does** ({why}): take it that it can do anything", f"**инструмент не смог проследить, что она делает** ({why}): считайте, что она может всё")
    where = lambda l: next((r.place for r in l if "SCont" not in r.place), None)
    for k in what:
        if k == "more":  # (said of each message)
            continue
        l = [r for r in mine if r.what == k]
        groups: dict = {}
        for r in l:
            groups.setdefault(sent_words(r, places) if k == "send" and r.sent else ("", ""), []).append(r)
        for w, rs in groups.items():
            at = where(rs)
            for i in (0, 1):
                out[i].append((("sends " if i == 0 else "отправляет ") + w[i] if w[i] else WHAT[k][i]) + (f" (`{at}`)" if at else ""))
    return "; ".join(out[0]), "; ".join(out[1])


def stranger_paths(rs: list[Record], lists: dict[str, list], places: list) -> list[dict]:
    """What everybody can do: a path for every operation in the lists, and for every place where nothing is known of the message."""
    out = []
    ops = sorted({w[1] for l in lists.values() for w in l if w[0] == "op"})
    for n in ops:
        mine = [r for r in rs if ("op", n) in r.who and not any(w[0] != "op" and w in lists[r.what] for w in r.who)]
        if not mine:
            continue
        what = [k for k in WHAT if any(r.what == k for r in mine)]
        first = {k: next((r.place for r in mine if r.what == k and "SCont" not in r.place), "?") for k in what}
        out.append({"id": f"op{n:08x}", "op": n, "kind": "internal", "quiet": "send" not in what, "what": what, "places": first,
                    "words": tuple(("the operation " if i == 0 else "операция ") + f"`{op_words(n)}`: " + what_words(mine, what, places)[i] for i in (0, 1))})
    for kind in KINDS:
        mine = [r for r in rs if not r.who and r.kind == kind]
        if not mine:
            continue
        what = [k for k in WHAT if any(r.what == k for r in mine)]
        places = {k: list(dict.fromkeys(r.place for r in mine if r.what == k and "SCont" not in r.place)) for k in what}
        en, ru = {"ext": ("external", "внешнее"), "int": ("internal", "внутреннее"), "tt": ("tick-tock", "tick-tock")}[kind]
        at = lambda k: ", ".join(f"`{x}`" for x in places[k][:4]) + (" …" if len(places[k]) > 4 else "")
        out.append({"id": f"any-{kind}", "kind": {"ext": "external", "int": "internal", "tt": "tick-tock"}[kind], "quiet": "send" not in what, "what": what,
                    "places": {k: x[0] if x else "?" for k, x in places.items()},
                    "words": (f"some {en} message of which the tool does not see whose it is, nor its operation: " + (what_words(mine, what, places)[0] if any(r.free for r in mine) else "") + ", ".join(f"{WHAT[k][0]} ({at(k)})" for k in what),
                              f"какое-то {ru} сообщение, о котором инструмент не видит ни от кого оно, ни какая в нём операция: " + (what_words(mine, what, places)[1] if any(r.free for r in mine) else "")
                              + ", ".join(f"{WHAT[k][1]} ({at(k)})" for k in what))})
    return out


def stops(printed: str) -> dict[str, list[str]]:
    """The kinds of message that were not followed to their ends, and why."""
    out: dict[str, list[str]] = {}
    for m in re.finditer(r"^== runs_(ext|int|tt)\w* .*?$(.*?)(?=^== |\Z)", printed, re.M | re.S):
        out.setdefault(m[1], []).extend(re.findall(r"^  path: (.+)$", m[2], re.M) or [m[0].splitlines()[0][3:200]])
    for k in re.findall(r"runs_(ext|int|tt)\w*: the proof is not that of the statement|\(kernel\).*?runs_(ext|int|tt)", printed):
        out.setdefault(k[0] or k[1], []).append("an error of the proof")
    return out


def explore(code: str, work: Path, name: str, extra: list[str], left, say, run_check, Rule, lean_who, lean_place, lean_list) -> dict:
    """The lists and their proof: the parts of the result of standard.py that depend on how the code was followed."""
    import os
    t0 = time.time()
    extra = [x for x in extra if x not in ("--engine", "--engine-only")] + ["--engine-only"]
    log = work / f"{name}.masters.log"
    log.unlink(missing_ok=True)

    def ask(lists: tuple[str, ...], module: str, more: list[str], env: dict, share: float = 1) -> tuple[bool, str]:
        old = {k: os.environ.get(k) for k in env}
        os.environ.update(env)
        try:
            ok, printed, _ = run_check(code, INV + "-- contract-check: rule Tx.Guarded " + " ".join(lists) + "\n", work, module, [*extra, *more, "--timeout", str(int(left() * share))])
        finally:
            for k, v in old.items():
                os.environ.pop(k, None) if v is None else os.environ.__setitem__(k, v)
        return ok, printed

    _, printed = ask(("[]", "[]", "[.op 1]", "[.op 2]", "[.op 4]", "[.op 3]"), name + "Masters", [], {"ENGINE_MASTERS": "1", "ENGINE_LOG": str(log)}, 0.4)
    rs, stopped = records(log), stops(printed)
    m = re.search(r"the code ([0-9a-f]{64})", printed)
    complete = not stopped and "rests on `sorry`" in printed or "PROVED (" in printed and "NOT PROVED (" not in printed
    say(f"the search for who may do what: {len(rs)} place(s) of the code that change the data, send or install a code, {time.time() - t0:.0f} s"
        + ("" if complete else "; not followed to the end: " + (", ".join(stopped) or "see the report")))
    lists = {k: choose([r for r in rs if r.what == k]) for k in WHAT}
    out: dict = {"hash": m.group(1) if m else "", "probe": {"complete": complete, "seconds": round(time.time() - t0), "large": True,
                                                              "stopped": {k: v[:20] for k, v in stopped.items()}} | ({} if complete else {"report": printed[:6000]})}
    places = []
    for l in lists.values():
        for kind, x in l:
            s = x if kind == "sender" else x[0] if kind == "signer" else None
            if s is not None and s not in places:
                places.append(s)
    out["fields"] = [{"place": s, "kind": "bits" if s[1] == 256 else "addr"} for s in places]
    # who changes these fields: those with a name that change the data; not shown of a field that somebody else does not put back
    # (not those whose messages put all the fields back where they were: a wallet of the same jetton changes the balance, never the owner)
    masters = [w for w in choose([r for r in rs if r.what == "data" and any(w[0] in NAMED for w in r.who) and not all(r.keeps(s) for s in places)]) if w[0] in NAMED]
    others = [r for r in rs if r.what == "data" and not any(w in masters for w in r.who)]
    lost = {s: [r for r in others if not r.keeps(s)] for s in places}
    kept = [s for s in places if not lost[s]]
    strangers = stranger_paths(rs, lists, places)
    signed = any("signed" in f and not f.startswith("not (") for r in rs for f in r.facts)
    out["paths"] = strangers + ([{"id": "signed", "kind": "internal", "quiet": True, "signature": True,
                                  "words": ("messages with a signature", "сообщения с подписью")}] if signed else [])
    out["pathWords"] = {p["id"]: p.pop("words") for p in out["paths"]}

    def of_place(r: Record) -> list[str]:
        """The paths of the page that speak of the record."""
        return [p["id"] for p in strangers if (("op", p["op"]) in r.who if "op" in p else not r.who and p["id"] == f"any-{r.kind}")]

    def rules(proved: bool, module: str) -> list[dict]:
        made = []
        for i, s in enumerate(places):
            r = Rule(f"Guarded.field{i}", "field", f"Tx.FieldKept {lean_place(s)} {lean_list(masters, lean_who)}", masters, field=i, place=s)
            r.status = "shown" if proved and s in kept else "NOT shown"
            made.append(r.json() | {"paths": list(dict.fromkeys(x for q in lost[s] for x in of_place(q)))})
        for what, topic, lean in (("data", "data", "Tx.DataKept"), ("send", "send", "Tx.SendsBy"), ("more", "within", "Tx.SendsWithin"), ("more", "once", "Tx.SendsOnce"),
                                  ("code", "code", "Tx.CodeBy")):
            who = lists[what]
            if what == "code" and not who and proved:  # (`codeFixed` says it)
                continue
            bad = [p["id"] for p in strangers if what in p["what"]]
            r = Rule(f"Guarded.{topic}", topic, f"{lean} {lean_list(who, lean_who)}", who)
            r.status = "shown" if proved else "NOT shown"
            made.append(r.json() | {"paths": bad})
        # an external message is told by none of the lists but the signers
        ext = [w for w in dict.fromkeys(w for l in lists.values() for w in l) if w[0] == "signer"]
        r = Rule("Guarded.external", "external", "Tx.Guarded", ext, none=not ext, idle=not ext)
        if proved and not any(w[0] in ("anybody", "anyExternal") for l in lists.values() for w in l):
            r.status = "shown"
            made.append(r.json())
        return made

    # the places let go of in the first run: the second does not search them again (whoever leads there is in all the lists)
    known = work / f"{name}.free"
    known.write_text("".join(sorted({f"{r.kind}\t{r.stop}\n" for r in rs if r.free and r.stop})))
    env = {"ENGINE_FREE": str(known)} if known.stat().st_size else {}
    parts = []
    todo = ["all"] if not stopped else [k for k in ("ext", "int") if k not in stopped]
    for scope in todo:
        if left() <= 60:
            break
        t1 = time.time()
        module = name if scope == "all" else name + scope.capitalize()
        only = [] if scope == "all" else ["--only", f"runs_{scope},runs_{scope}Old"]
        ok, printed = ask((lean_list(kept, lean_place), lean_list(masters if kept else [], lean_who), *(lean_list(lists[k], lean_who) for k in LISTS)), module, only, env)
        say(f"who may do what, {'every kind of transaction' if scope == 'all' else scope}: {'PROVED' if ok else 'not proved'}, {time.time() - t1:.0f} s")
        part = {"scope": scope, "proved": ok, "turns": [{"seconds": round(time.time() - t1), "rules": ["Tx.Guarded"], "proved": ok}], "form": False,
                "codeFixed": ok and not lists["code"], "rules": rules(ok, module)}
        if ok:
            part["module"] = str(work / f"{module}.lean")
        else:
            part["failure"] = printed[:6000]
        parts.append(part)
    out["parts"] = parts
    # of whom an external message is for which the account pays: the signers of all that do something
    outside = [r for r in rs if r.kind == "ext"]
    if "ext" not in stopped and all(any(w[0] == "signer" for w in r.who) for r in outside):
        out["payers"] = [w for w in choose(outside) if w[0] == "signer"]
        if out["payers"]:
            # what a run does after it has paid was not looked at: it may fail, and the same message be sent again
            out["paths"].append({"id": "signed-outside", "kind": "external", "quiet": False, "what": []})
            out["pathWords"]["signed-outside"] = ("an external message signed with the key: what happens after the contract has agreed to pay was not looked at",
                                                  "внешнее сообщение с подписью ключа: что происходит после того, как контракт согласился платить, не проверено")
    out["notes"] = []
    return out
