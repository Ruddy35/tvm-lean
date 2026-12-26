"""A rule of the pipeline said again from its tree, not from the text of the agent: in the words of the language, and in English and Russian for the page."""
from __future__ import annotations

import lang


class Say:
    def __init__(self, f: lang.File):
        self.f = f
        self.ops = {m.op: n for n, m in f.messages.items() if m.op is not None}
        self.ext = next((n for n, m in f.messages.items() if m.op is None), None)

    def msg(self, a: dict) -> str:
        """The field of a message by the types before it."""
        for n, m in self.f.messages.items():
            if (m.op is not None) == a["op"]:
                for k, g in enumerate(m.fields.items):
                    if g.ty == a["t"] and [h.ty for h in m.fields.items[:k]] == a["skip"] and (not self.of or n in self.of):
                        return "%s.%s" % (n, g.name)
        return "a field of the message"

    of: tuple = ()

    def key(self, k) -> str:
        t = next(iter(k))
        return self.num(k[t]["x"]) if t == "num" else self.adr(k[t]["a"])

    def rec(self, new: bool, d: int, key) -> str:
        return "%s%s[%s]" % ("new." if new else "", self.f.paths[d], self.key(key))

    def num(self, x, inner=False) -> str:
        if isinstance(x, str):
            return {"value": "msg.value", "balance": "my.balance", "now": "now", "outValue": "out.value"}[x]
        k = next(iter(x))
        a = x[k]
        if k == "lit":
            return str(a["n"])
        if k == "slot":
            return ("new." if a["new"] else "") + self.f.paths[a["i"]]
        if k == "msg":
            return self.msg(a)
        if k == "recd":
            return self.rec(a["new"], a["d"], a["key"]) + "." + self.f.slots[a["d"]].sub.items[len(a["skip"])].name
        if k == "mul":
            return "%s * %s" % (self.num(a["a"], True), self.num(a["b"], True))
        s = "%s + %s" % (self.num(a["a"]), self.num(a["b"]))
        return "(%s)" % s if inner else s

    def adr(self, x) -> str:
        if isinstance(x, str):
            return {"sender": "sender", "me": "me", "none": "none", "outDest": "out.to"}[x]
        k = next(iter(x))
        a = x[k]
        if k == "slot":
            return ("new." if a["new"] else "") + self.f.paths[a["i"]]
        if k == "msg":
            return self.msg(a)
        return "%d:%064x" % (a["workchain"], a["hash"])

    def cond(self, c, level=0) -> str:
        """`level`: 0 anywhere, 1 inside `and`, 2 after `not`."""
        if isinstance(c, str):
            return {"tru": "true", "external": "external", "internal": "internal", "tickTock": "ticktock", "bounced": "bounced", "sameData": "unchanged data",
                    "sends": "sends", "quiet": "sends nothing", "once": "sends once", "outBounce": "out.bounce", "outExternal": "out.external", "installs": "installs code"}[c]
        k = next(iter(c))
        a = c[k]
        if k == "eq":
            return "%s = %s" % (self.num(a["a"]), self.num(a["b"]))
        if k == "le":
            x = a["a"]
            if isinstance(x, dict) and "add" in x and x["add"]["b"] == {"lit": {"n": 1}}:
                return "%s < %s" % (self.num(x["add"]["a"]), self.num(a["b"]))
            return "%s <= %s" % (self.num(x), self.num(a["b"]))
        if k == "adrEq":
            return "%s = %s" % (self.adr(a["a"]), self.adr(a["b"]))
        if k == "sender":
            return "sender = " + self.adr(a["a"])
        if k == "message":
            return "message " + self.ops.get(a["op"], "0x%08x" % a["op"])
        if k == "signed":
            s = a["sig"]
            return "signed by " + self.num(a["key"]) + ("" if s == {"after": {"q": 0}} else " at end" if s == "last" else " at %d" % s["after"]["q"])
        if k == "same":
            return "unchanged " + self.f.paths[a["i"]]
        if k == "present":
            return "present " + self.rec(a["new"], a["d"], a["key"])
        if k == "othersSame":
            return "others of %s unchanged%s" % (self.f.paths[a["d"]], " but " + " ".join("[%s]" % self.key(x) for x in a["keys"]) if a["keys"] else "")
        if k == "everySent":
            return "every sent ( %s )" % self.cond(a["c"])
        if k == "outOp":
            return "out.op = 0x%08x" % a["op"]
        if k == "not":
            d = a["c"]
            if isinstance(d, dict) and next(iter(d)) in ("eq", "adrEq", "sender", "outOp"):
                return self.cond(d).replace(" = ", " != ", 1)
            if isinstance(d, dict) and "present" in d:
                return "absent " + self.rec(d["present"]["new"], d["present"]["d"], d["present"]["key"])
            return "not " + self.cond(d, 2)
        if k == "and":
            if isinstance(c, lang.Implicit):
                return self.cond(a["b"], level)
            s = "%s and %s" % (self.cond(a["a"], 1), self.cond(a["b"], 1))
            return "(%s)" % s if level == 2 else s
        s = "%s or %s" % (self.cond(a["a"]), self.cond(a["b"]))
        return "(%s)" % s if level else s

    def rule(self, r: lang.Rule) -> str:
        return "%sthen %s" % ("when %s " % self.cond(r.premise) if r.premise != "tru" else "", self.cond(r.concl))


# ---- the parts of a condition -----------------------------------------------------------------------------------------

FALSE = {"not": {"c": "tru"}}


def atoms(c, says: bool):
    """Every atom of a condition, with the condition in which it is struck out so that the rule says more: `says` is whether it stands where the
    rule says something (then false is more), else where it takes something for granted (then true is). (atom, the stronger condition)"""
    if isinstance(c, dict):
        k = next(iter(c))
        a = c[k]
        if k == "not":
            for x, d in atoms(a["c"], not says):
                yield x, {"not": {"c": d}}
            return
        if k == "everySent":
            for x, d in atoms(a["c"], says):
                yield x, {"everySent": {"c": d}}
            return
        if k in ("and", "or") and not isinstance(c, lang.Implicit):
            for x, d in atoms(a["a"], says):
                yield x, {k: {"a": d, "b": a["b"]}}
            for x, d in atoms(a["b"], says):
                yield x, {k: {"a": a["a"], "b": d}}
            return
    if isinstance(c, lang.Implicit):
        # (the message the part speaks of stays)
        yield c, lang.Implicit(lang.node("and", a=c["and"]["a"], b=FALSE if says else "tru"))
    elif c != "tru":
        yield c, FALSE if says else "tru"


def literals(c, path=()):
    """The places of the numbers written in a condition, but for the `+ 1` of `<`: (path, number)."""
    if isinstance(c, dict):
        if "lit" in c and "n" in c["lit"]:
            yield path, c["lit"]["n"]
            return
        for k, v in c.items():
            if k == "le" and isinstance(v["a"], dict) and "add" in v["a"] and v["a"]["add"]["b"] == {"lit": {"n": 1}}:
                yield from literals(v["a"]["add"]["a"], path + (k, "a", "add", "a"))
                yield from literals(v["b"], path + (k, "b"))
            elif k not in ("sig", "t", "skip"):
                yield from literals(v, path + (k,))
    elif isinstance(c, list):
        for i, x in enumerate(c):
            yield from literals(x, path + (i,))


def put(c, path, n: int):
    """The condition with another number at a place of `literals`."""
    if not path:
        return {"lit": {"n": n}}
    if isinstance(c, list):
        return [put(x, path[1:], n) if i == path[0] else x for i, x in enumerate(c)]
    return type(c)({k: put(v, path[1:], n) if k == path[0] else v for k, v in c.items()})


def conjuncts(c) -> list:
    """What a conclusion says, one by one; of every message sent, one by one too."""
    if isinstance(c, dict) and not isinstance(c, lang.Implicit):
        if "and" in c:
            return conjuncts(c["and"]["a"]) + conjuncts(c["and"]["b"])
        if "everySent" in c:
            return [{"everySent": {"c": x}} for x in conjuncts(c["everySent"]["c"])]
    return [c]
