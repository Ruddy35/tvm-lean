"""The language of rules of the pipeline: a text of an agent parsed into the types of TvmLean/Proofs/Pipe/Rule.lean.

`parse(text)` gives a `File`: the shape of the data, the messages, what is always true, the assumptions, the rules, each with its
conditions as trees in the JSON the Lean side reads (`{"eq": {"a": ..., "b": ...}}`). Everything that is not a word of the language is a
`Bad`, with its line: no text of the agent goes any further than its quoted words (`note`, `because`, `gap`).
The grammar is in tools/pipeline/README.md."""
from __future__ import annotations

import re
from dataclasses import dataclass, field


class Bad(Exception):
    def __init__(self, line: int, msg: str):
        super().__init__("line %d: %s" % (line, msg))
        self.line, self.msg = line, msg


WORDS = set("""data end rest messages always assume rule gap under when then note because fixed authority external internal ticktock bounced
message signed sends every unchanged only changes installs present absent others but not and or new out msg my sender me none now""".split())
TOKEN = re.compile(r'[ \t\r\n]+|#[^\n]*|(?P<str>"[^"\n]*")|(?P<addr>-?\d+:[0-9a-fA-F]{64})|(?P<num>0x[0-9a-fA-F]+|\d[\d_]*)|(?P<name>[A-Za-z_][A-Za-z0-9_]*)'
                   r'|(?P<op><=|>=|!=|[-+*/=<>(){}\[\]:,.?%])')
MAX_TEXT, MAX_NEST, MAX_RULES = 40000, 40, 60


@dataclass
class Tok:
    kind: str
    text: str
    line: int


@dataclass
class Field:
    """A field of the data (or of a record, a message): `ty` in the JSON of `Ty`, `sub` the fields of the cell or of a record it holds."""
    name: str
    ty: object
    line: int
    fixed: bool = False
    authority: bool = False
    slot: int = -1
    sub: "Fields | None" = None
    key: str = ""               # of a dictionary: "num", "address", "account"


@dataclass
class Fields:
    items: list[Field]
    exact: bool


@dataclass
class Message:
    name: str
    op: int | None              # None: an external message
    fields: Fields
    line: int


@dataclass
class Rule:
    name: str
    line: int
    premise: object
    concl: object
    under: list[str]
    note: str
    text: str


@dataclass
class File:
    data: Fields
    slots: list[Field]          # all the fields of the data and of the cells in it, by their numbers
    paths: list[str]
    shape: list[dict]
    messages: dict[str, Message]
    always: dict[str, tuple]    # name -> (condition, line, text)
    assumes: dict[str, tuple]   # name -> (condition, reason, line, text)
    rules: dict[str, Rule]
    gaps: list[str]
    text: str


def lex(text: str) -> list[Tok]:
    if len(text) > MAX_TEXT:
        raise Bad(1, "the text is longer than %d characters" % MAX_TEXT)
    out, i, line = [], 0, 1
    while i < len(text):
        m = TOKEN.match(text, i)
        if not m:
            raise Bad(line, "%r is no sign of the language%s" % (text[i], ": a text in quotes ends on its line" if text[i] == '"' else ""))
        if m.lastgroup:
            out.append(Tok(m.lastgroup, m.group(), line))
        line += m.group().count("\n")
        i = m.end()
    out.append(Tok("end", "the end of the text", line))
    return out


# ---- types --------------------------------------------------------------------------------------------------

def is_num(ty) -> bool:
    return ty == "coins" or isinstance(ty, dict) and "uint" in ty


def is_adr(ty) -> bool:
    return ty in ("addr", "optAddr")


def node(k: str, **args):
    return {k: args} if args else k


class Implicit(dict):
    """An `and` the text has not: an atom that speaks of a field of a message is true of that message only."""


def conj(cs: list):
    r = cs[-1] if cs else "tru"
    for c in reversed(cs[:-1]):
        r = node("and", a=c, b=r)
    return r


class Parser:
    def __init__(self, text: str):
        self.text, self.toks, self.i = text, lex(text), 0
        self.lines = text.split("\n")
        self.slots, self.paths, self.shape, self.messages = [], [], [], {}
        self.nest, self.where, self.inside = 0, "", False
        self.asked: list[str] = []      # the messages whose fields the atom at hand speaks of

    # -- tokens
    @property
    def t(self) -> Tok:
        return self.toks[self.i]

    def bad(self, msg: str, tok: Tok | None = None):
        raise Bad((tok or self.t).line, msg)

    def at(self, *texts: str) -> bool:
        return all(self.i + k < len(self.toks) and self.toks[self.i + k].text == x and self.toks[self.i + k].kind != "str"
                   for k, x in enumerate(texts))

    def take(self, *texts: str) -> bool:
        if self.at(*texts):
            self.i += len(texts)
            return True
        return False

    def need(self, text: str, what: str = "") -> Tok:
        if not self.at(text):
            self.bad("`%s` expected%s, not `%s`" % (text, " " + what if what else "", self.t.text))
        self.i += 1
        return self.toks[self.i - 1]

    def name(self, what: str) -> Tok:
        if self.t.kind != "name" or self.t.text in WORDS:
            self.bad("the name of %s expected, not `%s`%s" % (what, self.t.text, ", a word of the language" if self.t.text in WORDS else ""))
        self.i += 1
        return self.toks[self.i - 1]

    def string(self, what: str) -> str:
        if self.t.kind != "str":
            self.bad("%s in quotes expected" % what)
        self.i += 1
        s = self.toks[self.i - 1].text[1:-1].strip()
        if not s:
            self.bad("%s is empty" % what, self.toks[self.i - 1])
        return s

    def number(self, what: str) -> int:
        if self.t.kind != "num":
            self.bad("%s expected, not `%s`" % (what, self.t.text))
        self.i += 1
        s = self.toks[self.i - 1].text.replace("_", "")
        return int(s, 16) if s.startswith("0x") else int(s)

    # -- fields
    def type_(self, f: Field, data: bool) -> None:
        t = self.t
        m = re.fullmatch(r"(uint|int|bits)(\d+)", t.text)
        if m:
            self.i += 1
            n = int(m[2])
            if not 0 < n <= 1023 or m[1] == "int" and n > 257:
                self.bad("a field of %d bits" % n, t)
            f.ty = {"int" if m[1] == "int" else "uint": {"n": n}}
        elif self.take("coins"):
            f.ty = "coins"
        elif self.take("bool"):
            f.ty = {"uint": {"n": 1}}
        elif self.take("address"):
            f.ty = "optAddr" if self.take("?") else "addr"
        elif self.take("cell"):
            f.ty = "cell"
            if self.take("?"):
                f.ty, f.key = {"dict": {"key": 0}}, "maybe"
            elif self.at("{"):
                f.sub = self.braces(data)
        elif self.take("dict") or re.fullmatch(r"dict\d+", t.text):
            if t.text != "dict":
                self.i += 1
                f.key, n = "num", int(t.text[4:])
            elif self.take("address"):
                f.key, n = "address", 267
            elif self.take("account"):
                f.key, n = "account", 256
            else:
                f.key, n = "num", self.number("the bits of the key (or `address`, `account`)")
            if not 0 < n <= 1023:
                self.bad("keys of %d bits" % n, t)
            f.ty = {"dict": {"key": n}}
            if self.at("{"):
                f.sub = self.braces(False)
        else:
            self.bad("a type expected (uint32, int8, coins, bool, address, address?, bits256, cell, cell?, dict 32 {...}), not `%s`" % t.text)

    def braces(self, data: bool) -> Fields:
        self.need("{")
        self.deeper()
        r = self.fields(data, ("}",))
        self.need("}")
        self.nest -= 1
        return r

    def deeper(self) -> None:
        self.nest += 1
        if self.nest > MAX_NEST:
            self.bad("nested too deep")

    def fields(self, data: bool, ends: tuple) -> Fields:
        items, seen = [], set()
        while True:
            if self.take("rest"):
                if not any(self.at(e) for e in ends):
                    self.bad("nothing comes after `rest`")
                return Fields(items, False)
            if any(self.at(e) for e in ends):
                return Fields(items, True)
            tok = self.name("a field")
            if tok.text in seen:
                self.bad("two fields `%s`" % tok.text, tok)
            seen.add(tok.text)
            self.need(":", "after the name of a field")
            f = Field(tok.text, None, tok.line)
            self.type_(f, data)
            while data and (self.at("fixed") or self.at("authority")):
                if self.take("fixed"):
                    if f.sub and f.ty == "cell":
                        self.bad("`fixed` stands with the fields inside a cell, or with a cell whose fields are not named", tok)
                    f.fixed = True
                else:
                    self.need("authority")
                    if not (is_adr(f.ty) or f.ty == {"uint": {"n": 256}}):
                        self.bad("an authority is an address or a key of 256 bits (`uint256`)", tok)
                    f.authority = True
            self.take(",")
            items.append(f)

    def number_slots(self, fs: Fields, slot: int | None, prefix: str) -> None:
        self.shape.append({"slot": slot, "tys": [f.ty for f in fs.items], "exact": fs.exact})
        for f in fs.items:
            f.slot = len(self.slots)
            self.slots.append(f)
            self.paths.append(prefix + f.name)
        for f in fs.items:
            if f.ty == "cell" and f.sub:
                self.number_slots(f.sub, f.slot, prefix + f.name + ".")

    # -- terms
    def slot(self, new: bool) -> Field | None:
        """A field of the data by its path, at the names here."""
        p, k = self.t.text, 1
        if self.t.kind != "name" or p not in self.paths:
            return None
        while self.toks[self.i + k].text == "." and p + "." + self.toks[self.i + k + 1].text in self.paths:
            p += "." + self.toks[self.i + k + 1].text
            k += 2
        self.i += k
        return self.slots[self.paths.index(p)]

    def message_field(self) -> tuple | None:
        """`MSG.f`: (the message, the types before the field, the field)."""
        if not (self.t.text in self.messages and self.toks[self.i + 1].text == "."):
            return None
        m = self.messages[self.t.text]
        self.i += 2
        tok = self.name("a field of the message `%s`" % m.name)
        for k, f in enumerate(m.fields.items):
            if f.name == tok.text:
                if m.name not in self.asked:
                    self.asked.append(m.name)
                return m, [g.ty for g in m.fields.items[:k]], f
        self.bad("the message `%s` has no field `%s`" % (m.name, tok.text), tok)

    def key(self, d: Field):
        """The key in `d[...]`."""
        self.need("[")
        t = self.t
        if d.key == "num":
            x = self.num()
            r = node("num", bits=d.ty["dict"]["key"], x=x)
        else:
            a = self.adr()
            if a is None:
                self.bad("the keys of `%s` are addresses: `sender`, a field, or an address expected, not `%s`" % (d.name, t.text))
            r = node("adr" if d.key == "address" else "hash", a=a)
        self.need("]")
        return r

    def record(self, new: bool) -> tuple | None:
        """`d[key]`, and `.f` if it follows: (the dictionary, its key, the types before the field, the field)."""
        if self.t.kind != "name" or self.toks[self.i + 1].text not in ("[", "."):
            return None
        i = self.i
        d = self.slot(new)
        if d is None or not self.at("["):
            self.i = i
            return None
        if "dict" not in d.ty or d.ty["dict"]["key"] == 0:
            self.bad("`%s` is no dictionary" % d.name)
        k = self.key(d)
        if self.take("."):
            tok = self.name("a field of the records of `%s`" % d.name)
            if not d.sub:
                self.bad("the records of `%s` are not described: `%s : dict N { ... }`" % (d.name, d.name), tok)
            for j, f in enumerate(d.sub.items):
                if f.name == tok.text:
                    return d, k, [g.ty for g in d.sub.items[:j]], f
            self.bad("the records of `%s` have no field `%s`" % (d.name, tok.text), tok)
        return d, k, None, None

    def adr(self):
        """An address, or None (nothing taken)."""
        t, i = self.t, self.i
        if self.take("sender"):
            self.data_only(t)
            return "sender"
        if self.take("me"):
            self.data_only(t)
            return "me"
        if self.take("none"):
            return "none"
        if t.kind == "addr":
            self.i += 1
            w, h = t.text.split(":")
            if not -128 <= int(w) < 128:
                self.bad("the workchain of an address", t)
            return node("lit", workchain=int(w), hash=int(h, 16))
        if self.at("out", ".", "to"):
            self.out(t)
            self.i += 3
            return "outDest"
        new = self.new()
        r = self.record(new)
        if r and r[3] is not None and is_adr(r[3].ty):
            self.bad("an address in a record of a dictionary cannot be spoken of yet: say so with `gap`", t)
        self.i = i + (2 if new else 0)
        f = self.slot(new)
        if f and is_adr(f.ty) and not self.at("["):
            return node("slot", new=new, i=f.slot)
        self.i = i
        asked = list(self.asked)
        m = self.message_field()
        if m and is_adr(m[2].ty):
            self.data_only(t)
            return node("msg", op=m[0].op is not None, skip=m[1], t=m[2].ty)
        self.i, self.asked = i, asked
        return None

    def new(self) -> bool:
        t = self.t
        if self.take("new", "."):
            if self.where in ("always", "assume"):
                self.bad("`new.` in %s: it speaks of the data %s" % (self.where, "after any transaction" if self.where == "always"
                         else "before the transaction and of the message only, else it would assume what is to be shown"), t)
            return True
        return False

    def data_only(self, t: Tok) -> None:
        if self.where == "always":
            self.bad("`%s` in `always`: it speaks of the fields of the data only" % t.text, t)

    def out(self, t: Tok) -> None:
        if not self.inside:
            self.bad("`out.` stands inside `every sent ( ... )` only", t)

    def num(self):
        a = self.product()
        while True:
            t = self.t
            if self.take("+"):
                a = node("add", a=a, b=self.product())
            elif self.at("-") or self.at("/") or self.at("%"):
                self.bad("there is no `%s`: numbers are natural, so write `a + b = c` for `a = c - b`, and multiply both sides instead of dividing" % t.text)
            else:
                return a

    def product(self):
        a = self.unit()
        while self.take("*"):
            a = node("mul", a=a, b=self.unit())
        return a

    def unit(self):
        t = self.t
        if t.kind == "num":
            return node("lit", n=self.number("a number"))
        if self.take("("):
            self.deeper()
            a = self.num()
            self.need(")")
            self.nest -= 1
            return a
        for w, texts in (("value", ("msg", ".", "value")), ("balance", ("my", ".", "balance")), ("now", ("now",))):
            if self.take(*texts):
                self.data_only(t)
                return w
        if self.at("out", ".", "value"):
            self.out(t)
            self.i += 3
            return "outValue"
        new = self.new()
        r = self.record(new)
        if r:
            d, k, skip, f = r
            if f is None:
                self.bad("a field of the record expected: `%s[...].f`" % d.name)
            if not is_num(f.ty):
                self.bad("`%s` is no number" % f.name, t)
            return node("recd", new=new, d=d.slot, key=k, skip=skip, t=f.ty)
        f = self.slot(new)
        if f:
            if not is_num(f.ty):
                self.bad("`%s` is no number%s" % (f.name, " (a signed one cannot be calculated with yet: say so with `gap`)"
                         if isinstance(f.ty, dict) and "int" in f.ty else ""), t)
            return node("slot", new=new, i=f.slot)
        if new:
            self.bad("a field of the data expected after `new.`, not `%s`" % self.t.text)
        m = self.message_field()
        if m:
            self.data_only(t)
            if not is_num(m[2].ty):
                self.bad("`%s` is no number" % m[2].name, t)
            return node("msg", op=m[0].op is not None, skip=m[1], t=m[2].ty)
        self.bad("a number expected (a field, `new.` a field, a field of a message, `msg.value`, `my.balance`, `now`), not `%s`%s"
                 % (t.text, "" if t.kind != "name" or t.text in WORDS else ", which is no field described above"))

    # -- conditions
    def cond(self):
        self.deeper()
        a = self.conjunction()
        while self.take("or"):
            a = node("or", a=a, b=self.conjunction())
        self.nest -= 1
        return a

    def conjunction(self):
        a, given = self.atom(), self.given
        if not self.take("and"):
            return a
        self.given = given + [a]
        a = node("and", a=a, b=self.conjunction())
        self.given = given
        return a

    def atom(self):
        """An atom that speaks of a field of a message is true of that message only."""
        before, self.asked = self.asked, []
        c = self.atom_()
        for m in reversed(self.asked):
            if self.message(self.messages[m]) not in self.given:
                c = Implicit(node("and", a=self.message(self.messages[m]), b=c))
        self.asked = before
        return c

    def message(self, m: Message):
        return "external" if m.op is None else node("message", op=m.op)

    def side(self, says: bool, t: Tok, what: str) -> None:
        if self.says != says:
            self.bad(what, t)

    def atom_(self):
        t = self.t
        if self.take("not"):
            self.says, given, self.given = not self.says, self.given, []
            c = self.atom()
            self.says, self.given = not self.says, given
            return node("not", c=c)
        if self.at("("):
            # a condition in parentheses, or a number
            i, asked = self.i, list(self.asked)
            try:
                self.i += 1
                c = self.cond()
                self.need(")")
                if self.t.text not in ("=", "!=", "<", "<=", ">", ">=", "+", "*"):
                    return c
                raise Bad(t.line, "")
            except Bad as e:
                first = e
            self.i, self.asked = i, asked
            try:
                return self.compare()
            except Bad:
                raise first if first.msg else Bad(t.line, "a condition or a number expected")
        for w, c in (("external", "external"), ("internal", "internal"), ("ticktock", "tickTock"), ("bounced", "bounced")):
            if self.take(w):
                self.data_only(t)
                return c
        if self.take("message"):
            self.data_only(t)
            tok = self.name("a message")
            if tok.text not in self.messages:
                self.bad("no message `%s` is described" % tok.text, tok)
            return self.message(self.messages[tok.text])
        if self.take("signed"):
            self.data_only(t)
            self.need("by")
            f = self.slot(False)
            if not f or f.ty != {"uint": {"n": 256}}:
                self.bad("a field `uint256` with the key expected")
            sig = node("after", q=0)
            if self.take("at"):
                if self.take("end"):
                    sig = "last"
                elif not self.take("start"):
                    sig = node("after", q=self.number("`start`, `end` or the bit of the body where the signature is"))
            return node("signed", key=node("slot", new=False, i=f.slot), sig=sig)
        if self.take("sends"):
            self.no_effect(t)
            if self.take("nothing"):
                self.side(True, t, "`sends nothing` can only be what a rule says: in `when` write what the transaction is, not what it does not do")
                return "quiet"
            if self.take("once"):
                self.side(True, t, "`sends once` can only be what a rule says")
                return "once"
            self.side(False, t, "`sends` can only be a premise (`when sends then ...`): that a message arrives is not something the tool can show")
            return "sends"
        if self.take("every"):
            self.need("sent")
            self.no_effect(t)
            if self.inside:
                self.bad("`every sent` inside `every sent`", t)
            self.side(True, t, "`every sent` can only be what a rule says; in `when` there is `sends`")
            self.need("(")
            self.inside = True
            c = self.cond()
            self.inside = False
            self.need(")")
            return node("everySent", c=c)
        if self.take("installs"):
            self.no_effect(t)
            self.need("code")
            self.side(False, t, "`installs code` can be a premise, or denied: `not installs code`")
            return "installs"
        if self.take("unchanged"):
            self.no_effect(t)
            if self.take("data"):
                return "sameData"
            return conj([c for f in self.names() for c in self.same(f, t)])
        if self.take("only"):
            self.no_effect(t)
            fs = self.names()
            self.need("changes")
            if not all(p["exact"] for p in self.shape):
                self.bad("`only ... changes` needs the data described to their end: there is a `rest`", t)
            named = {g.slot for f in fs for g in self.leaves(f)}
            others = [node("same", i=f.slot) for f in self.slots if f.slot not in named and not (f.ty == "cell" and f.sub)]
            if not others:
                self.bad("`only ... changes` names every field: it says nothing", t)
            return conj(others)
        if self.at("present") or self.at("absent"):
            self.i += 1
            new = self.new()
            r = self.record(new)
            if not r or r[3] is not None:
                self.bad("a record expected: `%s d[key]`" % t.text)
            c = node("present", new=new, d=r[0].slot, key=r[1])
            return c if t.text == "present" else node("not", c=c)
        if self.take("others"):
            self.no_effect(t)
            self.side(True, t, "`others of ... unchanged` can only be what a rule says")
            self.need("of")
            d = self.slot(False)
            if not d or "dict" not in d.ty or d.ty["dict"]["key"] == 0:
                self.bad("a dictionary expected")
            self.need("unchanged")
            ks = []
            if self.take("but"):
                ks.append(self.key(d))
                while self.at("["):
                    ks.append(self.key(d))
            return node("othersSame", d=d.slot, bits=d.ty["dict"]["key"], keys=ks)
        if self.at("out", ".", "bounce") or self.at("out", ".", "external"):
            self.out(t)
            self.i += 3
            return "outBounce" if self.toks[self.i - 1].text == "bounce" else "outExternal"
        if self.at("out", ".", "op"):
            self.out(t)
            self.i += 3
            if not (self.at("=") or self.at("!=")):
                self.bad("`out.op = 0x...` expected")
            neg = self.t.text == "!="
            self.i += 1
            n = self.number("the 32 bits of an operation")
            if n >= 1 << 32:
                self.bad("an operation has 32 bits", t)
            c = node("outOp", op=n)
            return node("not", c=c) if neg else c
        return self.compare()

    def no_effect(self, t: Tok) -> None:
        if self.where in ("always", "assume"):
            self.bad("`%s` in `%s`: %s" % (t.text, self.where, "it speaks of the fields of the data only" if self.where == "always"
                     else "an assumption is about the message and the data before it, else it would assume what is to be shown"), t)

    def names(self) -> list[Field]:
        r = []
        while True:
            f = self.slot(False)
            if not f:
                self.bad("a field of the data expected, not `%s`" % self.t.text)
            r.append(f)
            if not self.take(","):
                return r

    def leaves(self, f: Field) -> list[Field]:
        return [f] + ([g for h in f.sub.items for g in self.leaves(h)] if f.ty == "cell" and f.sub else [])

    def same(self, f: Field, t: Tok) -> list:
        return [node("same", i=f.slot)]

    def compare(self):
        t = self.t
        a = self.adr()
        if a is not None:
            neg = self.t.text == "!="
            if not (self.take("=") or self.take("!=")):
                self.bad("`=` or `!=` expected after an address")
            b = self.adr()
            if b is None:
                self.bad("an address expected (`sender`, `me`, `none`, `out.to`, a field, 0:<64 hexadecimal digits>), not `%s`" % self.t.text)
            if a == b:
                self.bad("the same on both sides", t)
            if "sender" in (a, b):
                o = b if a == "sender" else a
                c = node("sender", a=o) if o != "outDest" else node("and", a="internal", b=node("adrEq", a="outDest", b="sender"))
            else:
                c = node("adrEq", a=a, b=b)
            return node("not", c=c) if neg else c
        a = self.num()
        op = self.t.text
        if op not in ("=", "!=", "<", "<=", ">", ">="):
            self.bad("a comparison expected, not `%s`" % op)
        self.i += 1
        b = self.num()
        if a == b:
            self.bad("the same on both sides", t)
        one = node("lit", n=1)
        c = {"=": lambda: node("eq", a=a, b=b), "!=": lambda: node("not", c=node("eq", a=a, b=b)), "<=": lambda: node("le", a=a, b=b),
             ">=": lambda: node("le", a=b, b=a), "<": lambda: node("le", a=node("add", a=a, b=one), b=b),
             ">": lambda: node("le", a=node("add", a=b, b=one), b=a)}[op]()
        if self.t.text in ("=", "!=", "<", "<=", ">", ">="):
            self.bad("one comparison at a time: `a <= b and b <= c`")
        return c

    def condition(self, where: str, says: bool, given: object = "tru"):
        """`given`: what is known where it stands (the premise of a rule)."""
        self.where, self.says, self.inside, self.asked, self.nest, self.given = where, says, False, [], 0, []
        while isinstance(given, dict) and "and" in given:
            self.given.append(given["and"]["a"])
            given = given["and"]["b"]
        self.given.append(given)
        return self.cond()

    # -- the file
    def source(self, first: Tok) -> str:
        last = self.toks[self.i - 1].line
        return " ".join(re.sub(r"#.*", "", x).strip() for x in self.lines[first.line - 1:last]).strip()

    def file(self) -> File:
        self.need("data", "first")
        data = self.fields(True, ("end", "messages", "rule", "always", "assume", "gap"))
        self.take("end")
        if not data.items:
            self.bad("the data have no field")
        self.number_slots(data, None, "")
        if self.take("messages"):
            while self.t.kind == "name" and self.t.text not in ("always", "assume", "rule", "gap", "end"):
                tok = self.name("a message")
                if tok.text in self.messages or tok.text in self.paths:
                    self.bad("the name `%s` is taken" % tok.text, tok)
                self.need("=")
                op = None if self.take("external") else self.number("the first 32 bits of the body, or `external`,")
                if op is not None and op >= 1 << 32:
                    self.bad("an operation has 32 bits", tok)
                for m in self.messages.values():
                    if m.op == op:
                        self.bad("`%s` and `%s` are the same message" % (m.name, tok.text), tok)
                self.messages[tok.text] = Message(tok.text, op, self.braces(False) if self.at("{") else Fields([], False), tok.line)
            self.take("end")
        always, assumes, rules, gaps, seen = {}, {}, {}, [], set(self.paths) | set(self.messages)

        def fresh(what: str) -> Tok:
            tok = self.name(what)
            if tok.text in seen:
                self.bad("the name `%s` is taken" % tok.text, tok)
            seen.add(tok.text)
            return tok
        while self.t.kind != "end":
            t = self.t
            if self.take("always"):
                n = fresh("what is always true")
                self.need(":")
                c = self.condition("always", True)
                always[n.text] = (c, t.line, self.source(t))
            elif self.take("assume"):
                n = fresh("an assumption")
                self.need(":")
                c = self.condition("assume", False)
                src = self.source(t)
                self.need("because", "with the reason of the assumption")
                assumes[n.text] = (c, self.string("the reason"), t.line, src)
            elif self.take("rule"):
                n = fresh("a rule")
                under = []
                if self.take("under"):
                    while True:
                        a = self.name("an assumption")
                        if a.text not in assumes:
                            self.bad("no assumption `%s` before this rule" % a.text, a)
                        under.append(a.text)
                        if not self.take(","):
                            break
                self.take(":")
                p = self.condition("rule", False) if self.take("when") else "tru"
                self.need("then")
                c = self.condition("rule", True, p)
                src = self.source(t)
                note = self.string("the note") if self.take("note") else ""
                rules[n.text] = Rule(n.text, t.line, p, c, under, note, src)
                if len(rules) > MAX_RULES:
                    self.bad("more than %d rules" % MAX_RULES, t)
            elif self.take("gap"):
                gaps.append(self.string("what the language cannot say"))
            else:
                self.bad("`rule`, `always`, `assume` or `gap` expected, not `%s`" % t.text)
        for a in assumes:
            if not any(a in r.under for r in rules.values()):
                raise Bad(assumes[a][2], "no rule is `under %s`: an assumption stands with the rules that need it" % a)
        return File(data, self.slots, self.paths, self.shape, self.messages, always, assumes, rules, gaps, self.text)


def parse(text: str) -> File:
    return Parser(text).file()


def assumed(f: File, r: Rule):
    return conj([f.assumes[a][0] for a in r.under])


def rule_json(f: File, r: Rule) -> dict:
    return {"shape": f.shape, "assumed": assumed(f, r), "premise": r.premise, "concl": r.concl}


def always_json(f: File) -> dict:
    return {"shape": f.shape, "cond": conj([c for c, _, _ in f.always.values()])}
