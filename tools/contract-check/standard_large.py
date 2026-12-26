"""The rules of `contract-check --standard` for a contract too large for its paths to be asked one by one (standard.py): who may do what.

One statement, `Tx.Guarded F M D S T K B` (TvmLean/Proofs/Tx/ActsBy.lean): the data change only by a message of one of `D`, a message leaves only by
one of `S`, a code comes only by one of `K`, and the fields `F` of the data (where the addresses asked are) change only by one of `M`; and told by none of `T` the contract sends one message at most, which carries no more than came,
and told by none of `B` it only answers whoever wrote; whatever the data are; proved by the engine in one search, in which paths that come together are one. Two runs:

1. **the search for the lists**: `Tx.Guarded` with a mark in the place of each list, and at every place where the contract changes its data, sends or installs a code the engine writes
   in its log what the path knows of whom the message is (`[masters]`, TvmLean/Proofs/Engine/Master.lean) instead of a proof: the sender an address of the
   data, the operation (the first 32 bits of the body), a bounced message. It proves nothing;
2. **the proof** with the lists that cover all of these: those whom the data name first; what is left is done by an operation for everybody, and the
   operation is in the list (`Tx.Who.op`): so the list says all that a stranger can do, too.

A place the engine cannot go past does not stop either run (`later_free`, TvmLean/Proofs/Engine/Contexts.lean): told by one who may do anything the rest need not be
followed. The first run says why (`free`), and whoever told it to is in all lists; so an operation the page says the tool could not follow is one for which anything is
taken to be possible.

Beside it `Tx.CounterBy s w q who` (TvmLean/Proofs/Tx/Counter.lean) for a contract that external messages make do something (standard_counter.py): the first run writes at every
end of a run which numbers of the data the message carried and whether they grew (`[ends]`), and the second proves both rules in the same search.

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

import standard_counter  # noqa: E402
import standard_orders  # noqa: E402
import standard_rests  # noqa: E402
from standard_names import IN_CELL, SIGNERS, any_chain, configured, in_cell_of, in_dictionary, own_place  # noqa: E402
import words  # noqa: E402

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
        "more": ("makes it send more than came, or several messages", "заставляет отправить больше, чем пришло, или несколько сообщений"),
        "back": ("makes it send to somebody else than whoever wrote", "заставляет отправить не тому, кто написал")}
# in the order of the lists of `Tx.Guarded`
LISTS = ("data", "send", "more", "code", "back")


def whose(w) -> tuple:
    """Whose a message is, from the log."""
    if isinstance(w, str):
        return (w, None)
    if "op" in w:
        return ("op", w["op"])
    if x := in_cell_of(w):
        return x
    if "key" in w:
        return ("signer", ((tuple(w["key"]["after"]), w["key"]["part"]), tuple(w["sig"])))
    if "sibling" in w:
        from standard import sibling_in
        x = sibling_in(w["sibling"])
        return ("siblingOf", x) if "own" in w["sibling"] else ("siblingIn", (tuple(w["sibling"]["path"]), x))
    s = (tuple(w["sender"]["after"]), w["sender"]["part"])
    return ("senderIn", (tuple(w["path"]), s)) if w.get("path") else ("sender", s)


class Record:
    """What one place of the code does, and whom it knows the message to be of."""

    def __init__(self, j: dict):
        self.what, self.kind, self.facts, self.place = j["what"], j["kind"], j["facts"], j["place"]
        self.stays, self.carries, self.sent = j.get("stays"), j.get("carries"), j.get("sent")
        # whether an instruction that checks a signature has run on the way (a log that does not say it: it may have)
        self.signed = j.get("signed", True)
        # whether the way says that the message did not come back (`Tx.Fresh`), by a proof
        self.fresh = bool(j.get("fresh"))
        # of what the conditions of the way speak that name nobody: `sender`, `signature`, `workchain`
        self.unread = j.get("unread") or []
        # why the run was let go of at this place: what it does from there on was not looked at
        self.free, self.stop = j.get("free"), j.get("stop")
        # the new data, piece by piece (`dataJson`, TvmLean/Proofs/Engine/Words.lean)
        self.new = j.get("new")
        self.who = [whose(w) for w in j["who"]]
        # (of an account in a workchain, that it is that account in any is known too)
        bare = lambda w: (w[0], w[1][:2])
        self.who = [w for w in dict.fromkeys(self.who) if not (any_chain(w) and any(bare(v) == bare(w) and v != w for v in self.who if v[0] == w[0]))]
        # one of several (`sender = owner | sender = admin`): for each side those it may be
        self.either = [[whose(w) for w in side] for side in j.get("either") or []]

    def keeps(self, place) -> bool:
        """Whether the new data have the address at the place put back where it was."""
        if not self.stays:
            return False
        after, part = list(place[0]), place[1]
        rest = self.stays["rest"]
        return part == "msgAddr" and after in self.stays["addrs"] or standard_counter.inside(after, part, self.stays["nums"]) or standard_counter.follows(after, rest)


NAMED = ("sender", "senderIn", "signer", "listed", *standard_orders.SIBLINGS, "self", *IN_CELL)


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


op_words = standard_orders.op_words


def sent_words(r: Record, places: list, amount_too: bool = True, op_too: bool = True) -> tuple[str, str]:
    """A message the contract sends: to whom, with which operation (`op_too`), how many TON (`amount_too`), as far as the engine saw it (`messageJson`,
    TvmLean/Proofs/Engine/Words.lean)."""
    j = r.sent or {}
    to, mode = j.get("to", "?"), j.get("mode")
    if to == "list":
        return "whatever a list says that came with the message", "всё, что велит список, пришедший с сообщением"
    if to == "given":
        return "a message the tool could not take apart", "сообщение, которого инструмент не разобрал"
    if isinstance(to, dict):
        s = (tuple(to["place"]["after"]), to["place"]["part"])
        if not to["path"] and s in places:
            dest = (f"to the address in `field{places.index(s)}`", f"на адрес из `field{places.index(s)}`")
        else:
            dest = (("to an address of its data", "на адрес из своих данных") if not to["path"] else
                    (f"to an address of its data (in the reference {'.'.join(map(str, to['path']))})", f"на адрес из своих данных (в ссылке {'.'.join(map(str, to['path']))})"))
    else:
        dest = {"sender": ("back to the sender", "обратно отправителю"), "body": ("to an address the message names", "на адрес, названный в сообщении"),
                "constant": ("to an address written in the code", "на адрес, записанный в коде"), "outside": ("to the outside, as a log", "наружу, как запись в журнал"),
                "none": ("to nobody", "никому"), "computed": ("to an address it works out itself", "на адрес, который вычисляет сам"),
                "data": ("to an address of its data", "на адрес из своих данных"),
                "read": ("to an address it read", "на прочитанный им адрес")}.get(to, ("to an address the tool did not see", "на адрес, которого инструмент не увидел"))
    op = ("", "") if "op" not in j or not op_too else (", with no operation (a plain transfer)", ", без операции (простой перевод)") if j["op"] is None else (
        f", with the operation `{op_words(j['op'])}`", f", с операцией `{op_words(j['op'])}`")
    amount = j.get("amount")
    if to == "outside" or not amount_too:
        money = ("", "")
    elif r.carries:
        money = (", with no more TON than came", ", не больше тонкоинов, чем пришло")
    elif mode is not None and mode & 128:
        money = (", with all the TON it has, or what it did not reserve before", ", со всеми тонкоинами, какие есть, или с тем, что не отложено до этого")
    elif isinstance(amount, int):
        money = (f", with {amount / 1e9:g} TON" + (" and what came" if mode is not None and mode & 64 else ""), f", с {amount / 1e9:g} TON" + (" и тем, что пришло" if mode is not None and mode & 64 else ""))
    elif amount is None:
        money = (", with an amount the tool did not see", ", с суммой, которой инструмент не увидел")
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
        if k in ("more", "back"):  # (said of each message)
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


def place_words(s: tuple, places: list) -> tuple[str, str]:
    """A place of the data in words: its name, or what it is and what is before it."""
    if s in places:
        return (f"`field{places.index(s)}`",) * 2
    kinds = {"coins": ("an amount", "сумма", "сумму"), 267: ("an address", "адрес", "адрес"), "msgAddr": ("an address", "адрес", "адрес"), "optAddr": ("an address", "адрес", "адрес")}
    kind = lambda x, i: kinds[x][i] if x in kinds else (f"{x} bits", f"{x} бит", f"{x} бит")[i]
    return tuple(kind(s[1], 2 * i) + ((" at the start of the data", " в начале данных")[i] if not s[0] else
                                  (" after ", " после: ")[i] + "[" + ", ".join(kind(x, i) for x in s[0]) + "]") for i in (0, 1))


def order_of(r: Record, places: list) -> dict:
    """What a message sent asks of who gets it (standard_orders.py), as far as the engine saw it."""
    j = r.sent or {}
    if j.get("to") == "outside":
        return {"op": None, "to": "outside", "words": ("a log", "запись в журнал"), "said": ([], [])}
    first = j.get("first")
    op = j["op"] if "op" in j else "own" if isinstance(first, dict) and (isinstance(first["of"], dict) or first["of"] == "data") and first["n"] not in (32, None) else "?"
    field = lambda x: None if x.get("path") else place_words((tuple(x["place"]["after"]), x["place"]["part"]), places)[0] if (
        tuple(x["place"]["after"]), x["place"]["part"]) in places else None
    seen = standard_orders.pieces_seen(op, j.get("fields") or [], field)
    said = [standard_orders.said(op, seen, i) for i in (0, 1)]
    return {"op": op, "to": j["to"] if j.get("to") == "sender" else "?", "made": standard_orders.made(j.get("fields")), "said": tuple(standard_orders.says(op, seen, i) for i in (0, 1)), "words": tuple(standard_orders.meaning(op, i) + (f" ({said[i]})" if said[i] else "") for i in (0, 1))}


def asks_words(rs: list[Record]) -> tuple[str, str]:
    """What the places ask of who the message is from, as far as the engine wrote it down: no check, or one it cannot tell whose it is."""
    seen = lambda r: any(f.startswith("sender = an address not of the data") for f in r.facts)
    signed = lambda r: any(f.startswith("signed") for f in r.facts)
    if any(signed(r) for r in rs):
        return ("A signature is checked on the way, but the tool did not find its key in the data.", "По пути проверяется подпись, но её ключа инструмент в данных не нашёл.")
    if all(seen(r) for r in rs):
        return ("The contract compares the sender with an address it works out or reads. Whose address that is, the tool does not know.",
                "Контракт сверяет отправителя с адресом, который вычисляет или читает. Чей это адрес, инструмент не знает.")
    if any(seen(r) for r in rs):
        return ("On some ways the contract compares the sender with an address it works out or reads. On others the tool did not see it check who wrote.",
                "На одних путях контракт сверяет отправителя с адресом, который вычисляет или читает. На других инструмент не увидел проверки, кто пишет.")
    if all(("op", 0x7362d09c) in r.who for r in rs):
        return ("The tool did not see the contract check that this notice comes from its own token wallet. Without that check anybody could tell it of tokens that never came.",
                "Инструмент не увидел проверки, что это уведомление от собственного кошелька жетонов. Без неё кто угодно мог бы сообщить о жетонах, которых не было.")
    if any(r.unread for r in rs):
        return ("There is a check of who wrote here that the tool could not read.", "Здесь есть проверка того, кто пишет, которую инструмент не прочёл.")
    return ("The tool did not see the contract check who wrote.", "Инструмент не увидел проверки, кто пишет.")


def words_of(head: tuple[str, str], mine: list[Record], places: list, said: tuple[str, str] | None) -> dict[str, list]:
    """What the places `mine` do, by the question asked (standard_answers.py): a line and those under it, each in both languages; without the places in the
    code, which `what_words` has. `said`: what is to be said of who writes, if they are of somebody (another contract of the same code) and not of anybody."""
    out: dict = {}
    lost = list(dict.fromkeys(r.free for r in mine if r.free))
    if lost:
        x = ("The tool could not follow what it does: take it that it can do anything.", "Инструмент не смог проследить, что тогда происходит: считайте, что может быть всё что угодно.")
        return {k: [tuple(f"{head[i]}. {x[i]}" for i in (0, 1))] for k in ("orders", "ton", "data", "code")}
    top = lambda rs, then: tuple(f"{head[i]}. {(said or asks_words(rs))[i]} {then[i]}" for i in (0, 1))
    sends = [r for r in mine if r.what == "send"]

    def order_line(d: tuple, op, rs: list[Record]) -> tuple[str, str]:
        """One kind of message: which operation, to whom, what that does, and where the amounts and the new owners in it come from."""
        of: tuple = ({}, {})
        for r in rs:
            for i in (0, 1):
                for k, x in order_of(r, places)["said"][i]:
                    of[i].setdefault(k, {})[x] = None
        out = []
        for i in (0, 1):
            x = f"`{op_words(op)}`, " if isinstance(op, int) else ""
            m = ("**it may be an order to move tokens**", "**это может быть и приказ двигать жетоны**")[i] if all((r.sent or {}).get("to", "?") in ("given", "list", "?") for r in rs) else standard_orders.meaning(op, i) if not isinstance(op, int) or op in standard_orders.MOVES or op in standard_orders.TELLS else ""
            out.append(x + d[i] + (f": {m}" if m else "") + "".join(f". {k[0].upper() + k[1:]}: " + (" or ", " или ")[i].join(v) for k, v in of[i].items()))
        return tuple(out)
    if sends:
        groups: dict = {}
        for r in sends:
            d = sent_words(r, places, False, False) if r.sent else ("something the tool did not see", "что-то, чего инструмент не увидел")
            groups.setdefault((d, order_of(r, places)["op"]), []).append(r)
        order = sorted(groups.items(), key=lambda g: (g[0][1] not in standard_orders.MOVES, g[0][1] != "?", str(g[0])))
        out["orders"] = [top(sends, ("Then the contract sends:", "Тогда контракт отправляет:")), *(order_line(d, op, rs) for (d, op), rs in order)]
        # as an answer to whoever wrote (standard_answers.py): what is in it
        out["answers"] = [tuple(f"{head[i]}: " + ("it answers with ", "отвечает операцией ")[i] + " ".join(dict.fromkeys(f"`{op_words(op)}`" if isinstance(op, int) else ("a message", "сообщением")[i] for (_, op), _ in order)) +
                                (f". {('In the answer', 'В ответе')[i]}: {', '.join(x)}" if (x := list(dict.fromkeys(y[i] for r in sends for y in order_of(r, places).get('made', [])))) else "") + "." for i in (0, 1))]
    more = [r for r in sends if not r.carries]
    if more:
        out["ton"] = [top(more, ("Then the contract sends:", "Тогда контракт отправляет:")), *dict.fromkeys(
            sent_words(r, places) if r.sent else ("something the tool did not see", "что-то, чего инструмент не увидел") for r in more)]
    data = [r for r in mine if r.what == "data"]
    if data:
        out["data"] = [top(data, ("Then the contract changes:", "Тогда контракт меняет:"))] + list(dict.fromkeys(
            tuple(", ".join(dict.fromkeys(x[i] for x in changed(r, places))) or ("the data", "данные")[i] for i in (0, 1)) for r in data))
    code = [r for r in mine if r.what == "code"]
    if code:
        out["code"] = [top(code, ("Then the contract installs a new code.", "Тогда контракт ставит новый код."))]
    return out


def changed(r: Record, places: list) -> list[tuple[str, str]]:
    """The places of the data that the record writes anew, in words; none if the engine did not see them."""
    fixed = lambda b, i: "" if b is None else (" (set to ", " (записывает ")[i] + ("0" if not b.strip("0") else b if len(b) <= 12 else ("bits written in the code", "биты из кода")[i]) + ")"
    return [tuple(place_words((after, part), places)[i] + fixed(b, i) for i in (0, 1)) for after, part, b in standard_orders.rewritten(r.new)] if r.new else []


def made_of(who: tuple, places: list) -> list[tuple[str, str]]:
    """What is known of the data of a contract named by what it is deployed with (`standard_orders.SIBLINGS`), in sentences: whether they name this contract, and what of
    them anybody may choose."""
    _, _, parts, refs = standard_orders.sibling(*who)
    free = standard_orders.free_parts(parts, refs)
    me = standard_orders.names_me(parts, refs)
    out = [("Its data name this contract.", "В его данных записан адрес этого контракта.") if me else
           ("The tool did not see that its data name this contract.", "Что в его данных записан адрес этого контракта, инструмент не увидел.")]
    out.append(("Nothing in them is free to choose.", "Выбрать в них ничего нельзя.") if not free else
               ("Whoever deploys it chooses in them: " + ", ".join(x[0] for x in free) + ".", "Кто его разворачивает, тот сам выбирает в них: " + ", ".join(x[1] for x in free) + "."))
    return out


def stranger_paths(rs: list[Record], lists: dict[str, list], places: list) -> tuple[list[dict], dict[str, set]]:
    """What everybody can do: a path for every operation in the lists, for every place where nothing is known of the message, for a message of its own
    that came back, for one the data name who writes at the word of others, and for every contract that is one of the named by what it is deployed with (which anybody may do); and which records each speaks of."""
    out, of = [], {}

    def add(id: str, mine: list[Record], head: tuple[str, str], kind: str = "internal", said: tuple[str, str] | None = None, **more) -> None:
        what = [k for k in WHAT if any(r.what == k for r in mine)]
        first = {k: next((r.place for r in mine if r.what == k and "SCont" not in r.place), "?") for k in what}
        orders = list({json.dumps(o, sort_keys=True): o for r in mine if r.what == "send" for o in [
            {"op": "?", "to": "?", "words": standard_orders.ANYTHING} if r.free else {k: x for k, x in order_of(r, places).items() if k not in ("said", "made")}]}.values())
        sets = [changed(r, places) for r in mine if r.what == "data"]
        of[id] = {r.n for r in mine}
        out.append({"id": id, "kind": kind, "quiet": "send" not in what, "what": what, "places": first, **more, "orders": orders,
                    "sets": list(dict.fromkeys(x for l in sets for x in l)) if all(sets) else [], "wordsOf": words_of(head, mine, places, said),
                    "words": tuple(head[i] + ": " + what_words(mine, what, places)[i] for i in (0, 1))})

    others = lambda r, *mine: any(w not in mine and w[0] != "op" and w in lists[r.what] for w in r.who)
    for n in sorted({w[1] for l in lists.values() for w in l if w[0] == "op"}):
        mine = [r for r in rs if ("op", n) in r.who and not others(r)]
        if mine:
            add(f"op{n:08x}", mine, (f"**Operation `{op_words(n)}`**", f"**Операция `{op_words(n)}`**"), op=n)
    for x in dict.fromkeys(w for l in lists.values() for w in l if w[0] in standard_orders.SIBLINGS):
        mine = [r for r in rs if x in r.who and x in lists[r.what] and not any(w != x and w[0] in ("sender", "senderIn", "signer", "listed", "self", *IN_CELL) and w in lists[r.what] for w in r.who)]
        if not mine:
            continue
        ops = sorted({w[1] for r in mine for w in r.who if w[0] == "op"})
        code = standard_orders.code_words(*x)
        by = [(f", operation{'s' if len(ops) > 1 else ''} ", f", операци{'и' if len(ops) > 1 else 'я'} ")[i] + ", ".join(f"`{op_words(n)}`" for n in ops) if ops else "" for i in (0, 1)]
        add(f"sib{len(out)}", mine, (f"**A message from a contract with {code[0]}**{by[0]}", f"**Сообщение от контракта с {code[1]}**{by[1]}"),
            said=tuple(" ".join(l) for l in zip(("That the sender is such a contract is checked.", "Что отправитель — такой контракт, проверяется."), *made_of(x, places),
                                                ("What it asks for is up to its code, which the tool did not check.", "Чего он требует, решает его код, а его инструмент не проверял."))), sibling=True)
    # by way of one the data name: a token wallet writes to the contract whenever somebody sends it tokens
    for n, (en, ru) in standard_orders.PASSED_ON.items():
        for x in dict.fromkeys(w for l in lists.values() for w in l if w[0] in ("sender", "senderIn") or w[0] == "account" and not configured(w)):
            mine = [r for r in rs if x in r.who and ("op", n) in r.who and x in lists[r.what]]
            if mine:
                f = place_words(own_place(x), places) if own_place(x) else ("a reference of the data", "ссылки данных")
                add(f"via{len(out)}", mine, (f"**A message from the address in {f[0]}**, operation `{op_words(n)}`", f"**Сообщение от адреса из {f[1]}**, операция `{op_words(n)}`"),
                    said=(f"That the sender is this address is checked. But what makes it write so is {en}.",
                          f"Что отправитель — этот адрес, проверяется. Но пишет он так, когда {ru}."), via=list(x))
    # one the data name by an address, where the contract does not look whether the message only came back (`standard_rests`)
    for x in dict.fromkeys(w for l in lists.values() for w in l if w[0] in standard_rests.WRITERS or w[0] in standard_orders.SIBLINGS):
        mine = [r for r in rs if r.kind == "int" and x in r.who and x in lists[r.what] and not any(w[0] in SIGNERS for w in r.who) and not r.fresh]
        if mine:
            f = place_words(own_place(x), places) if own_place(x) else ("a reference of the data", "ссылки данных")
            add(f"came{len(out)}", mine, (f"**A message that came back from the address in {f[0]}**", f"**Вернувшееся сообщение с адреса из {f[1]}**"),
                said=("It comes from that address, but whoever is there has not written it. The tool did not see the contract look whether a message only came back.",
                      "Оно приходит с этого адреса, но написал его не тот, кто там. Проверки, не вернувшееся ли это сообщение, инструмент не увидел."), cameBack=standard_rests.norm(list(x)))
    twins = [w for w in dict.fromkeys(w for l in lists.values() for w in l) if any_chain(w)]
    mine = [r for r in rs if any(w in twins and w in lists[r.what] for w in r.who) and not others(r, *twins)]
    if mine:
        add("twin", mine, ("**A message from an account known by its number, in any workchain**", "**Сообщение от аккаунта с известным номером, из любого воркчейна**"))
    mine = [r for r in rs if ("bounced", None) in r.who and ("bounced", None) in lists[r.what] and not others(r, ("bounced", None))]
    if mine:
        add("bounced", mine, ("**A message of its own that came back**", "**Вернувшееся сообщение самого контракта**"),
            said=("What such a message says the tool did not check.", "Что в таком сообщении, инструмент не проверял."))
    for kind in KINDS:
        mine = [r for r in rs if not r.who and r.kind == kind]
        if not mine:
            continue
        en, ru = {"ext": ("external", "внешнее"), "int": ("internal", "внутреннее"), "tt": ("tick-tock", "tick-tock")}[kind]
        add(f"any-{kind}", mine, (f"**Some message ({en})**: which operation it has the tool did not see", f"**Какое-то сообщение ({ru})**: какая в нём операция, инструмент не увидел"),
            {"ext": "external", "int": "internal", "tt": "tick-tock"}[kind])
    return out, of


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
    # the instructions met that check a signature in a way the engine does not follow
    unfollowed: set[str] = set()

    def ask(lists: tuple[str, ...], module: str, more: list[str], env: dict, share: float = 1, beside: str = "") -> tuple[bool, str]:
        nonlocal unfollowed
        old = {k: os.environ.get(k) for k in env}
        os.environ.update(env)
        try:
            ok, printed, said = run_check(code, INV + "-- contract-check: rule Tx.Guarded " + " ".join(lists) + "\n" + beside, work, module, [*extra, *more, "--timeout", str(int(left() * share))])
        finally:
            for k, v in old.items():
                os.environ.pop(k, None) if v is None else os.environ.__setitem__(k, v)
        unfollowed |= standard_counter.other_signatures(said)
        return ok, printed

    _, printed = ask(("[]", "[]", "[.op 1]", "[.op 2]", "[.op 4]", "[.op 3]", "[.op 5]"), name + "Masters", [], {"ENGINE_MASTERS": "1", "ENGINE_LOG": str(log)}, 0.4)
    rs, stopped = records(log), stops(printed)
    # (of the ends of the runs, for the counter alone; where gas is asked for or a signature checked, for what the answers rest on)
    inside, beside, rs = [r for r in rs if r.what == "inside"], [r for r in rs if r.what in ("gas", "sign")], [r for r in rs if r.what not in ("inside", "gas", "sign")]
    counter = standard_counter.find(log, inside, rs, stopped, choose, lean_place, lean_list, lean_who, unfollowed)
    for i, r in enumerate(rs):
        r.n = i
    evidence = standard_rests.gather(log.read_text(errors="replace") if log.exists() else "", rs, beside, stopped, op_words)
    # (what `engine_rule` says of a kind of runs that ended before its first step, TvmLean/Proofs/Engine/Rule.lean: of all of them it is no contract that may do anything)
    if {r.kind for r in rs} == set(KINDS) and all((r.free or "").startswith("nothing of these runs was followed") for r in rs):
        from standard import ToolFailed
        raise ToolFailed(rs[0].free)
    m = re.search(r"the code ([0-9a-f]{64})", printed)
    complete = not stopped and "rests on `sorry`" in printed or "PROVED (" in printed and "NOT PROVED (" not in printed
    say(f"the search for who may do what: {len(rs)} place(s) of the code that change the data, send or install a code, {time.time() - t0:.0f} s"
        + ("" if complete else "; not followed to the end: " + (", ".join(stopped) or "see the report")))
    lists = {k: choose([r for r in rs if r.what == k]) for k in WHAT}
    out: dict = {"hash": m.group(1) if m else "", "probe": {"complete": complete, "seconds": round(time.time() - t0), "large": True,
                                                              "stopped": {k: v[:20] for k, v in stopped.items()}} | ({} if complete else {"report": printed[:6000]})}
    places = []
    for l in lists.values():
        for x in l:
            s = own_place(x)
            if s is not None and s not in places:
                places.append(s)
    # who changes these fields: those with a name that change the data; not shown of a field that somebody else does not put back
    # (not those whose messages put all the fields back where they were: a wallet of the same jetton changes the balance, never the owner)
    masters = [w for w in choose([r for r in rs if r.what == "data" and any(w[0] in NAMED for w in r.who) and not all(r.keeps(s) for s in places)]) if w[0] in NAMED]
    others = [r for r in rs if r.what == "data" and not any(w in masters for w in r.who)]
    # the other addresses and keys it asks for: the lists do without them, the question who can change them does not
    for s in dict.fromkeys(own_place(w) for r in rs for w in r.who):
        if s is not None and s not in places:
            places.append(s)
    # the bit of a dictionary: what is in it is a question of all the data (`dictionaries`: no rule of a field speaks of them)
    dictionaries = {own_place(w): "keys" if w[0] == "signerIn" else "list" for r in rs for w in r.who if in_dictionary(w)}
    out["fields"] = [{"place": s, "kind": dictionaries[s] if s in dictionaries else "bits" if isinstance(s[1], int) and s[1] != 267 else "addr"} for s in places]
    # the numbers by which a signed message says for which account it is
    evidence["account"], evidence["me"] = standard_counter.signed_for(standard_counter.ends(log), rs)
    evidence["account"] = [x for x in evidence["account"] if not counter.c or x != counter.place]
    for s in ([counter.place] if counter.c else []) + evidence["account"]:
        if s not in places and not any(f["place"] == s for f in out["fields"]):
            out["fields"].append({"place": s, "kind": "int"})
    out["evidence"] = evidence
    lost = {s: [r for r in others if not r.keeps(s)] for s in places}
    kept = [s for s in places if not lost[s] and s not in dictionaries]
    strangers, spoken = stranger_paths(rs, lists, places)
    signed = bool(unfollowed) or any(map(standard_counter.signs, [*rs, *inside])) or any(r.what == "sign" for r in beside)
    out["paths"] = strangers + ([{"id": "signed", "kind": "internal", "quiet": True, "signature": True,
                                  "words": ("messages with a signature", "сообщения с подписью")}] if signed else [])
    out["paths"] += counter.paths()
    out["pathWords"] = {p["id"]: p.pop("words") for p in out["paths"]}

    def of_place(r: Record) -> list[str]:
        """The paths of the page that speak of the record."""
        return [p["id"] for p in strangers if r.n in spoken[p["id"]]]

    def fresh(w, l: list[Record]) -> bool:
        """Whether every one of these places that rests on the name knows that the message did not come back: then the list says so (`Tx.Who.fresh`)."""
        mine = [r for r in l if w in r.who]
        return (w[0] in standard_rests.WRITERS or w[0] in standard_orders.SIBLINGS) and bool(mine) and all(r.fresh for r in mine)

    def lean_told(who: list, what: str) -> str:
        """The list for Lean: of those who may do `what`."""
        l = [r for r in rs if r.what == what]
        return lean_list(who, lambda w: f".fresh ({lean_who(w)})" if fresh(w, l) else lean_who(w))

    def sure(who: list, what: str) -> dict:
        """For the JSON: which of these names are said so."""
        l = [r for r in rs if r.what == what]
        return {"fresh": [w for w in who if fresh(w, l)]}

    def rules(proved: bool, module: str) -> list[dict]:
        made = []
        for i, s in enumerate(places):
            if s in dictionaries:
                continue
            r = Rule(f"Guarded.field{i}", "field", f"Tx.FieldKept {lean_place(s)} {lean_told(masters, 'data')}", masters, field=i, place=s, **sure(masters, "data"))
            r.status = "shown" if proved and s in kept else "NOT shown"
            made.append(r.json() | {"paths": list(dict.fromkeys(x for q in lost[s] for x in of_place(q)))})
        for what, topic, lean in (("data", "data", "Tx.DataKept"), ("send", "send", "Tx.SendsBy"), ("more", "within", "Tx.SendsWithin"), ("more", "once", "Tx.SendsOnce"), ("back", "back", "Tx.AnswersBy"),
                                  ("code", "code", "Tx.CodeBy")):
            who = lists[what]
            if what == "code" and not who and proved:  # (`codeFixed` says it)
                continue
            bad = [p["id"] for p in strangers if what in p["what"]]
            r = Rule(f"Guarded.{topic}", topic, f"{lean} {lean_told(who, what)}", who, **sure(who, what))
            r.status = "shown" if proved else "NOT shown"
            made.append(r.json() | {"paths": bad})
        # an external message is told by none of the lists but the signers
        ext = [w for w in dict.fromkeys(w for l in lists.values() for w in l) if w[0] in SIGNERS]
        r = Rule("Guarded.external", "external", "Tx.Guarded", ext, none=not ext, idle=not ext)
        if proved and not any(w[0] in ("anybody", "anyExternal") for l in lists.values() for w in l):
            r.status = "shown"
            made.append(r.json())
        return made + [r.json() for r in counter.rules(proved, signed, Rule)]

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
        asked = (lean_list(kept, lean_place), lean_told(masters if kept else [], "data"), *(lean_told(lists[k], k) for k in LISTS))
        ok, printed = ask(asked, module, only, env, beside=counter.lean())
        if not ok and counter.lost(printed):
            say(f"the counter of the data is not shown to guard what is signed, {time.time() - t1:.0f} s: without it")
            ok, printed = ask(asked, module, only, env)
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
    if "ext" not in stopped and all(any(w[0] in SIGNERS for w in r.who) for r in outside):
        out["payers"] = [w for w in choose(outside) if w[0] in SIGNERS]
        if out["payers"] and counter.pays():
            out["counted"] = counter.pays()
        if out["payers"]:
            # what a run does after it has paid was not looked at: it may fail, and the same message be sent again
            out["paths"].append({"id": "signed-outside", "kind": "external", "quiet": False, "what": []})
            out["pathWords"]["signed-outside"] = ("an external message signed with the key: what happens after the contract has agreed to pay was not looked at",
                                                  "внешнее сообщение с подписью ключа: что происходит после того, как контракт согласился платить, не проверено")
    out["notes"] = []
    out["otherSignatures"] = sorted(unfollowed)
    return out
