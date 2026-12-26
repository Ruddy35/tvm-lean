"""The transactions the gates look at: states of the account and messages, drawn from what the file of rules says of the contract, from the numbers of
its code and from messages given (the author's own, those of the paths of a map).

Nothing here decides anything: a message nobody thought of is a transaction not looked at, and the report counts the places of the code no message
came to. Every message has the neighbours of its kind: another sender, each field at its bounds and beside, other amounts, bounced, a body cut short."""
from __future__ import annotations

import base64
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path

TOOLS = Path(__file__).resolve().parent.parent
for d in ("contract-map", "boc2lean"):
    if str(TOOLS / d) not in sys.path:
        sys.path.append(str(TOOLS / d))
import boc2lean  # noqa: E402
import cases  # noqa: E402
from cases import Cell, Unknown, coins_bits, num_bits  # noqa: E402

import lang  # noqa: E402
import say  # noqa: E402

STRANGER = "0:" + "e5" * 32
OTHER = "0:" + "7a" * 32
TON = 10 ** 9
MAX_CASES = 1500
SUPPLY = 5 * 10 ** 18         # about all the TON there are: no message brings more


class NoData(Exception):
    pass


def of_boc(raw: bytes) -> Cell:
    cells, roots = boc2lean.parse_boc(raw)
    made: dict[int, Cell] = {}
    for i in reversed(range(len(cells))):
        c = cells[i]
        if c.special:
            raise NoData("a cell of the data is an exotic one: the runs do not know those")
        made[i] = Cell("".join("1" if b else "0" for b in c.bits), [made[r] for r in c.refs])
    return made[roots[0]]


def b64(c: Cell) -> str:
    return base64.b64encode(c.boc()).decode()


# ---- values and cells by the types of the language ---------------------------------------------------------------------

def adr_bits(a: str | None) -> str:
    if a is None:
        return "00"
    w, h = a.split(":")
    return "100" + num_bits(int(w), 8) + num_bits(int(h, 16), 256)


def bits_adr(b: str) -> str:
    return "%d:%064x" % (int(b[3:11], 2) - (256 if b[3] == "1" else 0), int(b[11:267], 2))


class Reader:
    def __init__(self, c: Cell):
        self.bits, self.refs = c.bits, list(c.refs)

    def take(self, n: int) -> str:
        if n > len(self.bits):
            raise NoData("the cell ends before the field")
        r, self.bits = self.bits[:n], self.bits[n:]
        return r

    def ref(self) -> Cell:
        if not self.refs:
            raise NoData("the cell has no reference for the field")
        return self.refs.pop(0)

    def field(self, f: lang.Field):
        ty = f.ty
        if ty == "coins":
            return int(self.take(8 * int(self.take(4), 2)) or "0", 2)
        if ty == "addr":
            b = self.take(267)
            if b[:3] != "100":
                raise NoData("no standard address in `%s`" % f.name)
            return bits_adr(b)
        if ty == "optAddr":
            if self.bits[:2] == "00":
                self.take(2)
                return None
            return self.field(lang.Field(f.name, "addr", f.line))
        if ty == "cell":
            c = self.ref()
            return read(f.sub, c) if f.sub else c
        if "uint" in ty:
            return int(self.take(ty["uint"]["n"]), 2)
        if "int" in ty:
            n = ty["int"]["n"]
            x = int(self.take(n), 2)
            return x - (1 << n) if x >> (n - 1) else x
        return self.ref() if self.take(1) == "1" else None


def read(fs: lang.Fields, c: Cell) -> dict:
    """The values of the fields, `NoData` if the cell is not so."""
    r = Reader(c)
    out = {f.name: r.field(f) for f in fs.items}
    if fs.exact and (r.bits or r.refs):
        raise NoData("%d bits and %d references are left after the last field" % (len(r.bits), len(r.refs)))
    out[""] = (r.bits, r.refs)
    return out


def write(fs: lang.Fields, vals: dict) -> Cell:
    bits, refs = "", []
    for f in fs.items:
        v, ty = vals[f.name], f.ty
        if ty == "coins":
            bits += coins_bits(v)
        elif ty in ("addr", "optAddr"):
            bits += adr_bits(v)
        elif ty == "cell":
            refs.append(write(f.sub, v) if f.sub else v)
        elif "uint" in ty or "int" in ty:
            bits += num_bits(v, next(iter(ty.values()))["n"])
        elif v is None:
            bits += "0"
        else:
            bits += "1"
            refs.append(v)
    b, r = vals.get("", ("", []))
    return Cell(bits + b, refs + r)


# ---- what messages are made of -----------------------------------------------------------------------------------------

@dataclass
class Msg:
    kind: str                       # internal, external, tick, tock
    body: Cell = field(default_factory=Cell)
    sender: str = STRANGER
    value: int = TON
    bounce: bool = True
    bounced: bool = False
    what: str = ""                  # in words: `withdraw{amount = 5}`
    source: str = "tool"
    state: int = 0

    def json(self) -> dict:
        if self.kind == "internal":
            return {"kind": self.kind, "state": self.state, "from": self.sender, "value": self.value, "bounce": self.bounce, "bounced": self.bounced, "body": b64(self.body)}
        return {"kind": self.kind, "state": self.state, "body": b64(self.body)}


@dataclass
class State:
    data: Cell
    balance: int
    what: str
    people: dict[str, str] = field(default_factory=dict)      # who the data name

    def json(self) -> dict:
        return {"data": b64(self.data), "balance": self.balance}


def numbers(fs: lang.Fields, vals: dict) -> list[int]:
    out = []
    for f in fs.items:
        v = vals[f.name]
        if f.ty == "cell" and f.sub:
            out += numbers(f.sub, v)
        elif isinstance(v, int):
            out.append(v)
    return out


def addresses(fs: lang.Fields, vals: dict, prefix="") -> dict[str, str]:
    """The addresses of the data by the paths of their fields."""
    out = {}
    for f in fs.items:
        v = vals[f.name]
        if f.ty == "cell" and f.sub:
            out |= addresses(f.sub, v, prefix + f.name + ".")
        elif f.ty in ("addr", "optAddr") and v:
            out[prefix + f.name] = v
    return out


def width(ty) -> int:
    return (1 << 120) - 1 if ty == "coins" else (1 << ty["uint"]["n"]) - 1


def of_map(m: dict, per_path=3) -> list[tuple[Cell, int, Msg]]:
    """Messages that take the paths of a map of the code (tools/contract-map), each with the data it was drawn with: (data, balance, message)."""
    out = []
    for kind in m["maps"]:
        k = kind["namespace"].split(".")[-1]
        if k not in ("ext", "int"):
            continue
        for c in cases.cases(kind, k == "ext", per_path):
            try:
                msg, data = of_boc(bytes.fromhex(c["msg"])), of_boc(bytes.fromhex(c["data"]))
            except (NoData, ValueError):
                continue
            what = "path %d of the map" % c["path"]
            if k == "ext":
                out.append((data, c["balance"], Msg("external", msg.refs[0], what=what, source="map")))
            elif msg.bits[4:7] == "100":
                out.append((data, c["balance"], Msg("internal", msg.refs[0], bits_adr(msg.bits[4:271]), min(c["value"], SUPPLY), msg.bits[2] == "1", msg.bits[3] == "1", what, "map")))
    return out


class Maker:
    """The states and the messages for one contract and one file of rules."""

    def __init__(self, f: lang.File, data: Cell, balance: int, me: str, drawn: list = ()):
        self.f, self.me = f, me
        self.vals = read(f.data, data)
        self.states = [State(data, balance, "the account as it is")]
        self.people = {"a stranger": STRANGER, **{k: v for k, v in addresses(f.data, self.vals).items()}, "the contract itself": me}
        self.nums = numbers(f.data, self.vals)
        # the numbers the rules speak of, and those beside them
        said = [k for c in [x for r in f.rules.values() for x in (r.premise, r.concl)] + [a[0] for a in (*f.always.values(), *f.assumes.values())] for _, k in say.literals(c)]
        self.close = list(dict.fromkeys(m for k in said for m in (k, k + 1, max(k - 1, 0)) if m < 1 << 120))[:12]
        self.made_states(balance)
        self.mine = len(self.states)
        # those of the paths of the map, each in its own state; where the data have the form of the file
        self.drawn = []
        for d, b, m in drawn:
            try:
                vals = read(f.data, d)
            except NoData:
                continue
            names = {k: v for k, v in addresses(f.data, vals).items()}
            self.drawn.append(Msg(**{**m.__dict__, "state": len(self.states)}))
            self.states.append(State(d, b, "other data of the same form", names))

    def people_of(self, state: int) -> dict[str, str]:
        """Who can write, in this state: a stranger, those the data name, the contract itself."""
        s = self.states[state]
        return self.people if not s.people else {"a stranger": STRANGER, **s.people, "the contract itself": self.me}

    def made_states(self, balance: int) -> None:
        """Other data of the same form: each number at 0, small, large; a small and a large balance. `fixed` fields too: the theorems are of any."""
        def variants(fs: lang.Fields, vals: dict, prefix: str):
            for x in fs.items:
                v = vals[x.name]
                if x.ty == "cell" and x.sub:
                    for w, what in variants(x.sub, v, prefix + x.name + "."):
                        yield {**vals, x.name: w}, what
                elif lang.is_num(x.ty) and isinstance(v, int) and x.ty != {"uint": {"n": 256}}:
                    for w in dict.fromkeys([0, 1, 1000, 10 * TON, width(x.ty) // 2, width(x.ty)] + self.close):
                        if w != v and w <= width(x.ty):
                            yield {**vals, x.name: w}, "%s%s = %d" % (prefix, x.name, w)
        for vals, what in variants(self.f.data, self.vals, ""):
            try:
                self.states.append(State(write(self.f.data, vals), balance, what))
            except Unknown:
                pass
        for b in (TON // 10, 1000 * TON):
            if b != balance:
                self.states.append(State(self.states[0].data, b, "balance %d" % b))

    # -- bodies
    def values_of(self, x: lang.Field, base: bool) -> list:
        """Values of a field of a message; the first is the plain one."""
        ty = x.ty
        if ty == "coins":
            v = [TON, 0, 1, TON + 1, 5 * TON, self.states[0].balance, (1 << 100)] + [k for n in self.nums[:4] for k in (n, n + 1, max(n - 1, 0))] + self.close
        elif ty in ("addr", "optAddr"):
            v = [STRANGER, OTHER] + [a for k, a in self.people.items() if a != STRANGER] + ([None] if ty == "optAddr" else [])
        elif ty == "cell":
            v = [Cell("0" * 32), Cell("")]
        elif "uint" in ty:
            m = width(ty)
            v = [min(5, m), 0, 1, m, m - 1, m // 2] + [k for n in self.nums[:4] for k in (n, n + 1, max(n - 1, 0)) if k <= m] + [k for k in self.close if k <= m]
        elif "int" in ty:
            v = [1, 0, -1]
        else:
            v = [None, Cell("0" * 8)]
        return v[:1] if base else list(dict.fromkeys(v)) if all(not isinstance(k, Cell) for k in v) else v

    def body(self, m: lang.Message, vals: dict) -> Cell:
        c = write(lang.Fields(m.fields.items, True), vals)
        return c if m.op is None else Cell(num_bits(m.op, 32) + c.bits, c.refs)

    @staticmethod
    def said(m: lang.Message, vals: dict) -> str:
        def v(x):
            return "none" if x is None else "cell" if isinstance(x, Cell) else str(x)
        return m.name + "{" + ", ".join("%s = %s" % (k, v(x)) for k, x in vals.items()) + "}"

    def bodies(self, m: lang.Message) -> list[tuple[Cell, str]]:
        """The plain body, and those with one field otherwise."""
        base = {x.name: self.values_of(x, True)[0] for x in m.fields.items}
        out = [base]
        for x in m.fields.items:
            out += [{**base, x.name: v} for v in self.values_of(x, False)[1:]]
        r = []
        for vals in out:
            try:
                r.append((self.body(m, vals), self.said(m, vals)))
            except (Unknown, KeyError):
                pass
        return r

    def messages(self, ops: list[int]) -> list[Msg]:
        """`ops`: numbers of the code that may be operations."""
        out = []

        def add(**k):
            out.append(Msg(**k))
        people = list(self.people.values())
        for m in self.f.messages.values():
            bs = self.bodies(m)
            if m.op is None:
                for b, w in bs:
                    add(kind="external", body=b, what=w)
                continue
            for who in people:
                for b, w in bs:
                    add(kind="internal", body=b, sender=who, what=w)
                for v in dict.fromkeys([0, 1, TON // 20, 100 * TON] + [min(k, SUPPLY) for k in self.close]):
                    add(kind="internal", body=bs[0][0], sender=who, value=v, what=bs[0][1])
            b, w = bs[0]
            for who in people:
                add(kind="internal", body=b, sender=who, bounced=True, what=w + ", bounced")
                add(kind="internal", body=Cell(b.bits[:-1], b.refs), sender=who, what=w + ", a bit short")
                add(kind="internal", body=Cell(b.bits + "1", b.refs), sender=who, what=w + ", a bit too many")
            # in the other states
            for i in range(1, self.mine):
                for who in people:
                    for b, w in bs[:4]:
                        add(kind="internal", body=b, sender=who, what=w, state=i)
        for who in people:
            add(kind="internal", sender=who, what="an empty body")
            add(kind="internal", body=Cell(num_bits(0, 32)), sender=who, what="a text comment")
            for op in ops:
                if all(m.op != op for m in self.f.messages.values()):
                    for tail, w in (("", ""), (num_bits(0, 64), ", then 64 zeros"), (num_bits(0, 64) + coins_bits(TON) + adr_bits(STRANGER) + adr_bits(STRANGER) + "0", ", then a query, an amount, two addresses")):
                        add(kind="internal", body=Cell(num_bits(op, 32) + tail), sender=who, what="the undescribed operation 0x%08x%s" % (op, w))
        for m in self.drawn:
            out.append(m)
            if m.kind == "internal":
                for who in self.people_of(m.state).values():
                    add(kind="internal", body=m.body, sender=who, value=m.value, bounce=m.bounce, bounced=m.bounced, what=m.what + ", from another", state=m.state)
                # the same as the account is now
                for who in people:
                    add(kind="internal", body=m.body, sender=who, value=m.value, bounce=m.bounce, bounced=m.bounced, what=m.what + ", from another")
                if len(m.body.bits) >= 32:
                    m.what += " (operation 0x%08x)" % int(m.body.bits[:32], 2)
        add(kind="external", body=Cell(""), what="an empty body")
        add(kind="external", body=Cell("0" * 512 + "1" * 64), what="any bits")
        add(kind="tick", what="tick")
        add(kind="tock", what="tock")
        seen, r = set(), []
        for m in out:
            k = (m.kind, m.state, m.sender, m.value, m.bounced, m.body.hash)
            if k not in seen:
                seen.add(k)
                r.append(m)
        return r[:MAX_CASES]


def code_numbers(places: list[dict]) -> list[int]:
    """Numbers of the code that may be operations: those pushed or compared with, of 32 bits at most."""
    out = []
    for p in places:
        m = re.search(r"(?:PUSHINT|EQINT|NEQINT)\D*(\d+)", p["instr"])
        x = re.search(r"SDBEGINS\w* x\{([0-9a-fA-F]{8})\}", p["instr"])
        n = int(m[1]) if m else int(x[1], 16) if x else 0
        if 0 < n < 1 << 32 and n not in out:
            out.append(n)
    return out[:40]


def compared(places: list[dict]) -> list[int]:
    """The numbers of 32 bits the code compares the start of a message with, as far as it is seen: a constant prefix, a number before a comparison."""
    out = []
    for p, q in zip(places, places[1:] + [None]):
        x = re.search(r"SDBEGINS\w* x\{([0-9a-fA-F]{8})\}", p["instr"])
        m = re.search(r"^PUSHINT (\d+)", p["instr"]) if q and q["path"] == p["path"] and re.match(r"(EQUAL|NEQ)\b", q["instr"]) else re.search(r"^(?:EQINT|NEQINT)\D*(\d+)", p["instr"])
        n = int(x[1], 16) if x else int(m[1]) if m else 0
        if 255 < n < 1 << 32 or x:
            if n not in out:
                out.append(n)
    return out
