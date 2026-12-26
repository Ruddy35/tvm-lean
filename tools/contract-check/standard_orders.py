"""What a message a contract sends asks of the contract that gets it, for a person: the tokens, the NFTs, the supply of a contract are moved
by its messages to other contracts, which carry hardly any TON (standard_answers.py, the question `orders`; standard_large.py).

A reading of what the tool saw of the messages: nothing here is proved."""

from __future__ import annotations

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "contract-map"))
import report as rep  # noqa: E402
import words as w  # noqa: E402

# operations that have a name but no standard
NAMED = {0x15: "mint", 0x642b7d07: "mint"}

# those that move something that is worth money, if the contract that gets the message obeys this one: in a few words, and what happens then
MOVES = {
    0x0f8a7ea5: (("**this moves tokens**", "**это двигает жетоны**"),
                 ("A token wallet of this contract that gets `transfer` sends its tokens on.",
                  "Кошелёк жетонов этого контракта, получив `transfer`, отправляет жетоны дальше.")),
    0x178d4519: (("**this moves tokens**", "**это двигает жетоны**"),
                 ("A token wallet that gets `internal_transfer` from its minter, or from another wallet of the same token, adds the tokens to its balance.",
                  "Кошелёк, получив `internal_transfer` от своего минтера или от другого кошелька того же жетона, зачисляет жетоны себе.")),
    0x595f07bc: (("**this burns tokens**", "**это сжигает жетоны**"),
                 ("A token wallet of this contract that gets `burn` burns its tokens.", "Кошелёк жетонов этого контракта, получив `burn`, сжигает свои жетоны.")),
    0x7bdd97de: (("**this lowers the supply of a token**", "**это уменьшает выпуск жетона**"),
                 ("A minter that gets `burn_notification` from a token wallet lowers the supply.", "Минтер, получив `burn_notification` от кошелька, уменьшает выпуск жетона.")),
    0x15: (("**this issues tokens**", "**это выпускает жетоны**"),
           ("A minter that obeys this contract issues tokens when it gets `mint`.", "Минтер, который слушается этого контракта, получив `mint`, выпускает жетоны.")),
    0x642b7d07: (("**this issues tokens**", "**это выпускает жетоны**"),
                 ("A minter that obeys this contract issues tokens when it gets `mint`.", "Минтер, который слушается этого контракта, получив `mint`, выпускает жетоны.")),
    0x5fcc3d14: (("**this gives away an NFT**", "**это отдаёт NFT**"),
                 ("An NFT that belongs to this contract goes to a new owner by `transfer`.", "NFT, который принадлежит этому контракту, по `transfer` уходит новому владельцу.")),
}

MOVES_SHORT = {0x595f07bc: ("burns tokens", "сжигает жетоны"), 0x7bdd97de: ("lowers a supply", "уменьшает выпуск"), 0x15: ("issues tokens", "выпускает жетоны"),
               0x642b7d07: ("issues tokens", "выпускает жетоны"), 0x5fcc3d14: ("gives away an NFT", "отдаёт NFT")}

# those that only tell or ask
TELLS = {
    0x7362d09c: ("a notice that tokens came", "уведомление, что пришли жетоны"),
    0xd53276db: ("the TON that are left over", "остаток тонкоинов"),
    0x05138d91: ("a notice of a new owner", "уведомление о новом владельце"),
    0x2c76b973: ("a question", "вопрос"), 0xd1735400: ("an answer", "ответ"),
    0x2fcb26a2: ("a question", "вопрос"), 0x8b771735: ("an answer", "ответ"),
    0x693d3950: ("a question", "вопрос"), 0xa8cb00ad: ("an answer", "ответ"),
}

# messages a contract writes because somebody else made it: "it writes so when ..."
PASSED_ON = {0x7362d09c: ("anybody at all sending the contract tokens, if it is a token wallet", "кто угодно пришлёт контракту жетоны, если это кошелёк жетонов"),
             0x05138d91: ("anybody at all sending the contract an NFT, if it is one", "кто угодно пришлёт контракту NFT, если это NFT"),
             0x7bdd97de: ("anybody at all burning such a token, if it is a token wallet", "кто угодно сжигает такой жетон, если это кошелёк жетонов")}

ANYTHING = ("**which operation it has the tool did not see: it may be an order to move tokens**", "**какая в нём операция, инструмент не увидел: может быть и приказ двигать жетоны**")

# the fields of a message with such an operation that say how much, and whose it is then
SAYS = {"amount": ("how many", "сколько"), "destination": ("to whom", "кому"), "new_owner": ("to whom", "кому")}


def op_words(n: int) -> str:
    known = w.OPS.get(n)
    return f"0x{n:08x}" + (f" ({known[0]}, {known[1]})" if known else f" ({NAMED[n]})" if n in NAMED else "")


def short(n: int) -> str:
    """The name of an operation, or its number."""
    return w.OPS[n][0] if n in w.OPS else NAMED.get(n, f"0x{n:08x}")


def moves(n: int) -> str:
    return MOVES_SHORT.get(n, ("moves tokens", "двигает жетоны"))[lang()]


def lang() -> int:
    return 1 if w.LANG == "ru" else 0


def harmless(op) -> bool:
    """Whether a message with the operation (`None`: with no body; `own`: with a value the contract put first) orders nothing by the standards."""
    # (a notice that tokens or an NFT came is an order to a contract that pays for them)
    return op in (None, "own") or op in TELLS and op not in PASSED_ON


def meaning(op, i: int) -> str:
    """What a message with the operation `op` does, in the language `i` (`None`: with no body; `?`: the tool did not see it)."""
    if op == "?":
        return ANYTHING[i]
    if op is None:
        return ("TON and nothing else", "только тонкоины")[i]
    if op == "own":
        return ("a value of its own data, with no operation before it", "значение из своих данных, без операции перед ним")[i]
    if op in MOVES:
        return MOVES[op][0][i]
    if op in TELLS:
        return TELLS[op][i]
    return ("an operation of no standard", "операция не из стандартов")[i]


# ---- the pieces of a body after its operation: where each comes from

def said(op, pieces: list, i: int) -> str:
    """Where the amount and the new owner in the body come from, by the fields of the standard; `pieces`: `(bits or None, words in both languages)`."""
    return "; ".join(f"{k}: {x}" for k, x in says(op, pieces, i))


def says(op, pieces: list, i: int) -> list[tuple[str, str]]:
    """`said`, one by one."""
    if op not in w.OPS:
        return []
    out, at = [], 0
    for name, _ in w.OPS[op][2]:
        if at >= len(pieces):
            break
        if name in SAYS:
            out.append((SAYS[name][i], pieces[at][i]))
        at += 1
    return out


FROM = {"body": ("out of the message", "из сообщения"), "sender": ("whoever wrote", "тот, кто написал"), "data": ("from its data", "из своих данных"),
        "computed": ("worked out by the contract", "вычисляет сам контракт"), "read": ("from an unknown place", "неизвестно откуда"),
        "none": ("nobody", "никто")}


def from_words(j, field) -> tuple[str, str]:
    """Where a piece comes from, as the engine wrote it down (`originJson`, TvmLean/Proofs/Engine/Words.lean); `field`: the name of a place of the data."""
    if isinstance(j, dict):
        f = field(j)
        return (f"from {f}", f"из {f}") if f else FROM["data"]
    return FROM.get(j, FROM["read"])


class Pieces:
    """The pieces of a cell the engine wrote down (`pieceJson`): known bits as a string, else `{"n": how many or none, "addr": an address, "of": where from}`."""

    def __init__(self, l: list):
        self.l = [x for x in l if x != ""]

    def known(self, n: int) -> str | None:
        """The first `n` bits, if they are known, taken."""
        if self.l and isinstance(self.l[0], str) and len(self.l[0]) >= n:
            x = self.l.pop(0)
            if len(x) > n:
                self.l.insert(0, x[n:])
            return x[:n]
        return None

    def other(self, want=lambda x: True) -> dict | None:
        return self.l.pop(0) if self.l and isinstance(self.l[0], dict) and want(self.l[0]) else None

    def coins(self):
        """An amount: `(its number,)`, or where it comes from; none if there is no amount."""
        if (k := self.known(4)) is not None:
            v = self.known(8 * int(k, 2)) if int(k, 2) else "0"
            return None if v is None else (int(v, 2),)
        if self.other(lambda x: x["n"] == 4 and not x["addr"]) is None:
            return None
        x = self.other(lambda x: not x["addr"])
        return None if x is None else x["of"]

    def address(self):
        x = self.other(lambda x: x["addr"] or x["n"] == 267)
        if x is not None:
            return x["of"]
        tag = self.known(2)
        if tag == "00":
            return "none"
        if tag == "10" and self.known(9) is not None and (x := self.other()) is not None:
            return x["of"]
        return None


def made(l: list | None) -> list[tuple[str, str]]:
    """What a body is made of after its operation: where its pieces come from, in words, each once; one that says nothing if the tool did not see it."""
    words = {"body": ("what the message itself brought", "то, что пришло в самом сообщении"), "sender": ("the address of whoever wrote", "адрес написавшего"),
             "data": ("something of its data", "что-то из его данных"), "computed": ("something the contract works out", "то, что контракт вычислил"),
             "none": ("no address", "пустой адрес"), "constant": ("bits written in the code", "биты, записанные в коде")}
    if l is None:
        return [("the tool did not see what", "что именно, инструмент не увидел")]
    of = ["constant" if isinstance(x, str) else "data" if isinstance(x["of"], dict) else x["of"] for x in l if x != ""]
    return list(dict.fromkeys(words.get(x, ("something from an unknown place", "что-то неизвестно откуда")) for x in of))


def pieces_seen(op, l: list, field) -> list:
    """`pieces_of`, of what the engine wrote down."""
    out, p = [], Pieces(l)
    for _, width in w.OPS.get(op, ("", "", []))[2]:
        if width == w.C:
            x = p.coins()
        elif width == w.A:
            x = p.address()
        elif (k := p.known(width)) is not None:
            x = (int(k, 2),)
        else:
            y = p.other(lambda x: x["n"] == width)
            x = None if y is None else y["of"]
        if x is None:
            break
        out.append((str(x[0]),) * 2 if isinstance(x, tuple) else from_words(x, field))
    return out


def written(new: list) -> list[tuple[tuple, object, object]]:
    """The fields of the new data the engine wrote down: `(the parts before it, the part, where it comes from)`, a run of bits as one part before others."""
    out, after, p = [], [], Pieces(new)

    def add(part, of) -> None:
        out.append((tuple(after), part, of))
        if isinstance(part, int) and after and isinstance(after[-1], int):
            after[-1] += part
        else:
            after.append(part)
    while p.l:
        x = p.l[0]
        if isinstance(x, str):
            add("coins" if x == "0000" else len(x), (p.known(len(x)),))  # (four zeros: an amount of 0, most likely)
        elif x["addr"]:
            add("msgAddr", p.address())
        elif x["n"] == 4 and len(p.l) > 1 and isinstance(p.l[1], dict) and p.l[1]["n"] is None and not p.l[1]["addr"]:
            add("coins", p.coins())
        elif x["n"] is not None:
            add(x["n"], p.other()["of"])
        else:
            break  # (of unknown length: where the rest is cannot be said)
    return out


def rewritten(new: list) -> list[tuple[tuple, object, str | None]]:
    """Of these the fields that are not put back as they were, those the contract sets to bits written in the code (they may be the same as before) with these."""
    def same(after: tuple, part, of) -> bool:
        if not isinstance(of, dict) or of["path"]:
            return False
        there = tuple(of["place"]["after"])
        return there == after if part != "coins" else there in (after, (*after, 4)) or bool(after) and isinstance(after[-1], int) and there == (*after[:-1], after[-1] + 4)
    return [(after, part, of[0] if isinstance(of, tuple) and isinstance(of[0], str) else None) for after, part, of in written(new) if not same(after, part, of)]


# ---- a contract known by what it is deployed with (`Tx.InitPart`, `Tx.InitCells`)

SIBLINGS = ("sibling", "siblingIn", "siblingOf")


def sibling(kind: str, x) -> tuple[list, object, list, list]:
    """Of one of `SIBLINGS`: the references that lead to the cell with its code, which reference of that it is (`siblingOf`: the contract's own code, `code` or `codeCell`, or a cell of it, as Lean writes it), the parts and
    the references of its data."""
    path, (code, parts, refs) = x if kind == "siblingIn" else ((), x)
    return list(path), code, parts, refs


def code_words(kind: str, x) -> tuple[str, str]:
    """Which code it has."""
    path, code, _, _ = sibling(kind, x)
    at = ".".join(map(str, [*path, code]))
    if kind == "siblingOf" and code not in ("code", "codeCell"):
        at = ".".join(re.findall(r"\d+", code.split("[")[-1]))
        return f"the code written in the code of this one (reference {at})", f"кодом, записанным в коде этого (ссылка {at})"
    return ("the same code as this one", "тем же кодом, что у этого") if kind == "siblingOf" else (f"the code in reference {at} of the data", f"кодом из ссылки {at} данных")


def init_parts(parts, refs) -> list[tuple]:
    """The parts of its data, those of the cells in it too; a reference of which nothing is said as `("ref",)`."""
    out = list(parts)
    for x in refs:
        x = ("any",) if x is None else ("data", (), x) if isinstance(x, int) else tuple(x)
        out += init_parts(x[1], x[2]) if x[0] == "cell" else [("ref",)] if x[0] == "any" else [] if x[0] == "me" else [x]
    return out


def names_me(parts, refs) -> bool:
    return any(p[0] == "me" for p in init_parts(parts, refs))


def free_parts(parts, refs) -> list[tuple[str, str]]:
    """What of its data whoever deploys it may choose, as far as the tool saw, in words."""
    l = init_parts(parts, refs)
    n = {k: sum(p[0] == k for p in l) for k in ("addr", "ref")}
    bits = [p[1] for p in l if p[0] == "any"]
    some = lambda k, en, ru: [] if not n[k] else [(f"one {en[0]}", ru[0])] if n[k] == 1 else [(f"{n[k]} {en[1]}", f"{ru[1]} ({n[k]})")]
    return (some("addr", ("address", "addresses"), ("один адрес", "адреса")) + some("ref", ("cell", "cells"), ("одну ячейку", "ячейки")) +
            [(f"a number of {b} bits", f"число ({b} бит)") for b in dict.fromkeys(bits)] +
            [("something the tool could not name", "то, чего инструмент не разобрал")] * any(p[0] == "free" for p in l))


# ---- of a path followed step by step (standard.py), by the trees of tools/contract-map

def body_of(msg: dict) -> tuple:
    """The operation of a message (`None`: no body; `?`: not seen) and what follows it."""
    segs = msg.get("segments")
    if segs is None:
        return "?", []
    b = rep.Bits([list(s) for s in segs])
    if not b.left():
        return (None if not msg.get("bodyRefs") else "?"), []
    if b.peek(32) is None:
        # (a value of the contract's own, not of the width of an operation: no operation it writes)
        ln, t = b.items[0][1:] if b.items[0][0] == "t" else (0, None)
        return ("own" if t is not None and w.tag(t) == "f" and str(t[1]).startswith("data") and ln not in (32, None) and t[3] != "rest" else "?"), b
    op = int(b.take(32), 2)
    return op, b


def tree_words(t) -> tuple[str, str]:
    old = w.LANG
    out = []
    for w.LANG in ("en", "ru"):
        x = rep.short(rep.expr(t))
        out.append({"en": "whoever wrote", "ru": "тот, кто написал"}[w.LANG] if t == w.SENDER else w.T("out of the message", "из сообщения") if rep.from_request(t) else
                   (w.T("from its data", "из своих данных") if w.tag(t) == "f" and str(t[1]).startswith("data") else w.T("worked out by the contract", "вычисляет сам контракт")) + f" (`{x}`)")
    w.LANG = old
    return tuple(out)


def pieces_of(op, b) -> list:
    """The fields of the standard for `op`, each with where it comes from, as far as they are fields of the body one by one."""
    out = []
    try:
        for _, width in w.OPS.get(op, ("", "", []))[2]:
            if width == w.C and b.peek(4) is not None:
                n = int(b.take(4), 2)
                v = int(b.take(8 * n), 2) if n else 0
                out.append((str(v), str(v)))
            elif width == w.A and b.peek(2) == "00":
                b.take(2)
                out.append(FROM["none"])
            elif width == w.A and b.peek(11) is not None:
                b.take(11)
                out.append(tree_words(b.term()[1]))
            elif isinstance(width, int) and b.peek(width) is not None:
                v = int(b.take(width), 2)
                out.append((str(v), str(v)))
            else:
                out.append(tree_words(b.term()[1]))
    except ValueError:
        pass
    return out


def orders_of(p: dict) -> list[dict]:
    """The messages a path sends (`rep.prepare` was run on it): the operation, whether back to the sender, words in both languages."""
    out = []
    for a in p.get("outcome", {}).get("actions", []):
        if a["kind"] == "list":
            if w.tag(a.get("from")) == "v":
                out.append({"op": "?", "to": "?", "words": ("messages put together in a loop: " + ANYTHING[0], "сообщения, собранные в цикле: " + ANYTHING[1])})
            continue
        if a["kind"] != "send":
            continue
        msg = rep.parse_message(a["message"])
        if msg is None:
            out.append({"op": "?", "to": "?", "words": ANYTHING})
            continue
        if msg.get("external"):
            continue
        op, b = body_of(msg)
        more = pieces_of(op, b) if isinstance(op, int) else []
        words = tuple(meaning(op, i) + (f" ({x})" if (x := said(op, more, i)) else "") for i in (0, 1))
        if isinstance(op, int):
            words = tuple(f"`{op_words(op)}`: " + x for x in words)
        out.append({"op": op, "to": "sender" if msg["dest"] == w.SENDER else "?", "words": words})
    return out
