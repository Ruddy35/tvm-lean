"""The Lean text of a parsed file of rules (tools/pipeline/lang.py).

* `inv_text`: the `Inv.lean` for `contract-check`: an invariant and a definition for each rule, in the forms its runs close;
* `meaning_text`: a module beside the one `contract-check` checked: every rule as data (`Pipe.Rule`), and theorems that the
  definition proved implies what the rule means (`Pipe.Rule.Holds`), so that this file is not trusted."""
from __future__ import annotations

import lang

BINDER = {"uint": "Nat", "int": "Int", "coins": "Nat", "addr": "Layout.Addr", "optAddr": "Option Layout.Addr", "cell": "Cell",
          "dict": "Option Cell"}
VAL = {"uint": "num", "int": "int", "coins": "num", "addr": "addr", "optAddr": "optAddr", "cell": "cell", "dict": "dict"}
class NoText(Exception):
    """The rule is a word of the language, but there is no form of it yet that `contract-check` proves."""


def head(ty) -> str:
    return ty if isinstance(ty, str) else next(iter(ty))


def bits(n: int, w: int) -> str:
    return "#[" + ", ".join("true" if c == "1" else "false" for c in format(n, "0%db" % w)) + "]"


def deep(x) -> str:
    """A tree of `lang` as a Lean term of its type."""
    if isinstance(x, bool):
        return "true" if x else "false"
    if x is None:
        return "none"
    if isinstance(x, int):
        return str(x) if x >= 0 else "(%d)" % x
    if isinstance(x, str):
        return "." + x
    if isinstance(x, list):
        return "[" + ", ".join(deep(y) for y in x) + "]"
    if set(x) == {"slot", "tys", "exact"}:
        return "{ slot := %s, tys := %s, exact := %s }" % ("none" if x["slot"] is None else "some %d" % x["slot"], deep(x["tys"]), deep(x["exact"]))
    k = next(iter(x))
    return "(.%s%s)" % (k, "".join(" (%s := %s)" % (a, deep(b)) for a, b in x[k].items()))


class Emit:
    def __init__(self, f: lang.File, loose: set[int] = frozenset()):
        """`loose`: the numbers of the fields that are said to be `fixed` and are not (the contract changes them): of any value here."""
        self.f = f
        self.names = {}
        used = set()
        for i, p in enumerate(f.paths):
            n = "f_" + p.replace(".", "_")
            while n in used:
                n += "_"
            used.add(n)
            self.names[i] = n
        self.fixed = [i for i, s in enumerate(f.slots) if s.fixed and i not in loose]
        self.free = [i for i in range(len(f.slots)) if i not in self.fixed]

    def var(self, i: int, new: bool) -> str:
        return self.names[i] + ("'" if new and i not in self.fixed else "")

    # -- the data
    def field(self, i: int, new: bool) -> str:
        ty, v = self.f.slots[i].ty, self.var(i, new)
        h = head(ty)
        return {"uint": lambda: ".uint %d %s" % (ty["uint"]["n"], v), "int": lambda: ".int %d %s" % (ty["int"]["n"], v),
                "coins": lambda: ".coins " + v, "addr": lambda: ".stdAddr " + v, "optAddr": lambda: ".optStdAddr " + v,
                "cell": lambda: ".ref " + v, "dict": lambda: ".dict " + v}[h]()

    def reads(self, cell: str, new: bool) -> str:
        """That the fields of `cell` (`data`: of the data cell, an account may have none) have the values of the variables: a conjunct for each cell."""
        out, i = [], 0
        for p in self.f.shape:
            n = len(p["tys"])
            of = ("Exactly", "At")
            if p["slot"] is not None:
                c = self.var(p["slot"], new)
            elif cell == "data":
                c, of = cell, ("Is", "Starts")
            else:
                c = cell
            out.append("Layout.%s %s [%s]" % (of[0] if p["exact"] else of[1], c, ", ".join(self.field(j, new) for j in range(i, i + n))))
            i += n
        return " ∧ ".join(out)

    def exists(self, which: list[bool]) -> str:
        r = "".join(" (%s : %s)" % (self.var(i, new), BINDER[head(self.f.slots[i].ty)]) for new in which for i in self.free)
        return "∃%s, " % r if r else ""

    def params(self) -> str:
        return "".join(" (%s : %s)" % (self.names[i], BINDER[head(self.f.slots[i].ty)]) for i in self.fixed)

    def args(self) -> str:
        return "".join(" " + self.names[i] for i in self.fixed)

    def values(self, new: bool) -> str:
        return "[" + ", ".join(".%s %s" % (VAL[head(s.ty)], self.var(i, new)) for i, s in enumerate(self.f.slots)) + "]"

    # -- the terms, as the definitions of `Pipe.Num.eval` and the like unfold
    def skip(self, tys: list, s: str) -> str:
        for t in tys:
            h = head(t)
            if h in ("uint", "int"):
                s = "(%s.advanceBits %d)" % (s, t[h]["n"])
            elif h == "addr":
                s = "(%s.advanceBits 267)" % s
            elif h == "coins":
                s = "(%s.advanceBits (4 + 8 * bitsToNat (%s.readBits 4)))" % (s, s)
            else:
                raise NoText("a field of a message after one of the type `%s`" % {"optAddr": "address?", "dict": "cell?"}.get(h, h))
        return s

    def msg(self, m: dict) -> tuple[str, object]:
        return self.skip(m["skip"], "(e.body.advanceBits 32)" if m["op"] else "e.body"), m["t"]

    def num(self, x) -> str:
        if isinstance(x, str):
            return {"value": "e.value", "balance": "e.balance", "now": "e.now", "outValue": "o.value.grams"}[x]
        k = next(iter(x))
        a = x[k]
        if k == "lit":
            return str(a["n"])
        if k == "slot":
            return self.var(a["i"], a["new"])
        if k == "msg":
            s, t = self.msg(a)
            return "Layout.coins %s" % s if t == "coins" else "bitsToNat (%s.readBits %d)" % (s, t["uint"]["n"])
        if k in ("add", "mul"):
            return "(%s %s %s)" % (self.num(a["a"]), {"add": "+", "mul": "*"}[k], self.num(a["b"]))
        raise NoText("a field of a record of a dictionary")

    def adr(self, x) -> str:
        if isinstance(x, str):
            return {"me": "e.myAddr.bits", "none": "#[false, false]", "sender": "e.sender", "outDest": "o.dest"}[x]
        k = next(iter(x))
        a = x[k]
        if k == "slot":
            v = self.var(a["i"], a["new"])
            return "%s.bits" % v if self.f.slots[a["i"]].ty == "addr" else "(match %s with | some a => a.bits | none => #[false, false])" % v
        if k == "msg":
            s, t = self.msg(a)
            if t != "addr":
                raise NoText("a field `address?` of a message")
            return "%s.readBits 267" % s
        return "(Layout.Addr.mk (%d) %d).bits" % (a["workchain"], a["hash"])

    def low(self, c, says=True) -> bool:
        """The condition says that a message carries at least so much."""
        if not isinstance(c, dict):
            return False
        k = next(iter(c))
        a = c[k]
        if k in ("eq", "le"):
            has = [has_out_value(a["a"]), has_out_value(a["b"])]
            return any(has) if k == "eq" else has[1] if says else has[0]
        return any(self.low(x, says != (k == "not")) for x in a.values() if isinstance(x, dict))

    def cond(self, c) -> str:
        if isinstance(c, str):
            r = {"tru": "True", "external": "e.kind = .external", "internal": "e.kind = .internal", "tickTock": "(e.kind = .tick ∨ e.kind = .tock)",
                 "bounced": "(e.kind = .internal ∧ e.bounced = true)", "sameData": "new = old", "sends": "(∃ o, Tx.Sent e actions o)",
                 "quiet": "(∀ o, ¬Tx.Sent e actions o)", "once": "Tx.OneSend actions", "outBounce": "o.bounce = true", "outExternal": "o.external = true",
                 # (`contract-check` proves of every run that it installs none, whatever the rules: `up` and `down` use it)
                 "installs": "False"}
            return r[c]
        k = next(iter(c))
        a = c[k]
        if k in ("eq", "le"):
            return "%s %s %s" % (self.num(a["a"]), {"eq": "=", "le": "≤"}[k], self.num(a["b"]))
        if k == "adrEq":
            return "%s = %s" % (self.adr(a["a"]), self.adr(a["b"]))
        if k == "sender":
            return "(e.kind = .internal ∧ e.sender = %s)" % self.adr(a["a"])
        if k == "message":
            return "(e.kind = .internal ∧ e.bounced = false ∧ e.body.bitPos + 32 ≤ e.body.cell.bits.size ∧ e.body.readBits 32 = %s)" % bits(a["op"], 32)
        if k == "same":
            return "%s = %s" % (self.var(a["i"], True), self.var(a["i"], False))
        if k == "everySent":
            return "(∀ o, Tx.Sent e actions o → %s)" % self.cond(a["c"])
        if k == "not":
            return "¬(%s)" % self.cond(a["c"])
        if k in ("and", "or"):
            return "(%s %s %s)" % (self.cond(a["a"]), {"and": "∧", "or": "∨"}[k], self.cond(a["b"]))
        raise NoText({"signed": "a signature", "present": "a record of a dictionary", "othersSame": "the other records of a dictionary",
                      "outOp": "the operation of a message sent"}[k])

    def rule_body(self, r: lang.Rule) -> str:
        """assumed → premise → conclusion; a premise that begins with `sends` speaks of each message sent."""
        a, p, c = lang.assumed(self.f, r), r.premise, r.concl
        if self.low(c):
            raise NoText("a bound of `out.value` from below: the fees that go off it are of the network, so only `out.value <= ...` can be proved")
        cs = conjuncts(p)
        if "sends" in cs:
            rest = lang.conj([x for x in cs if x != "sends"])
            p = "∀ o, Tx.Sent e actions o → %s → " % self.cond(rest)
        else:
            p = self.cond(p) + " → "
        return "%s → %s%s" % (self.cond(a), p, self.cond(c))

    def rule_def(self, name: str, r: lang.Rule) -> str:
        return "def %s%s (e : Tx.Env) (old new actions : Cell) : Prop :=\n  %s%s ∧\n    %s ∧\n    (%s)\n" % (
            name, self.params(), self.exists([False, True]), self.reads("old", False), self.reads("new", True), self.rule_body(r))

    def inv_def(self) -> str:
        c = [self.cond(x) for x, _, _ in self.f.always.values()]
        reads = self.reads("data", False)
        wf = ["Dict.WF %s %d" % (self.var(i, False), s.ty["dict"]["key"]) for i, s in enumerate(self.f.slots)
              if head(s.ty) == "dict" and s.ty["dict"]["key"]]
        return "def Inv%s (data : Option Cell) : Prop :=\n  %s%s\n" % (self.params(), self.exists([False]), " ∧ ".join([reads] + c + wf))

    def inv_text(self, rules: list[str]) -> str:
        """The file for `contract-check`, with these rules."""
        out = ["import TvmLean.Proofs.Pipe.Close", "-- Written by tools/pipeline from a file of rules.", "-- contract-check: invariant Inv%s" % self.args()]
        out += ["-- contract-check: rule R_%s%s" % (n, self.args()) for n in rules]
        if self.fixed:
            out.append("-- contract-check: params %s" % self.params().strip())
        out += ["", "/-- The data have their fields, and what is always true of them. -/", self.inv_def()]
        for n in rules:
            out += ["/-- The rule `%s`. -/" % n, self.rule_def("R_" + n, self.f.rules[n])]
        return "\n".join(out)

    # -- from the text to the meaning: the two are the same but for `same`, of the value there and of the field here
    def plain(self, c) -> bool:
        return c != "installs" and not (isinstance(c, dict) and ("same" in c or any(not self.plain(x) for x in c[next(iter(c))].values() if isinstance(x, (dict, str)))))

    def up(self, c, h: str, n=0) -> str:
        """A proof of the meaning of the condition from one of its text."""
        if self.plain(c):
            return h
        if c == "installs":
            return "(False.elim %s)" % h
        k = next(iter(c))
        a = c[k]
        if k == "same":
            return "(congrArg Val.%s %s)" % (VAL[head(self.f.slots[a["i"]].ty)], h)
        x = "x%d" % n
        if k == "and":
            return "(And.imp (fun %s => %s) (fun %s => %s) %s)" % (x, self.up(a["a"], x, n + 1), x, self.up(a["b"], x, n + 1), h)
        if k == "or":
            return "(Or.imp (fun %s => %s) (fun %s => %s) %s)" % (x, self.up(a["a"], x, n + 1), x, self.up(a["b"], x, n + 1), h)
        if k == "not":
            return "(fun %s => %s %s)" % (x, h, self.down(a["c"], x, n + 1))
        if k == "everySent":
            return "(fun o ho%d => %s)" % (n, self.up(a["c"], "(%s o ho%d)" % (h, n), n + 1))
        raise NoText("`unchanged` there")

    def down(self, c, h: str, n=0) -> str:
        """A proof of the text of the condition from one of its meaning."""
        if self.plain(c):
            return h
        if c == "installs":
            return "(hi %s)" % h
        k = next(iter(c))
        a = c[k]
        x = "x%d" % n
        if k == "same":
            return "(Val.%s.inj %s)" % (VAL[head(self.f.slots[a["i"]].ty)], h)
        if k == "and":
            return "(And.imp (fun %s => %s) (fun %s => %s) %s)" % (x, self.down(a["a"], x, n + 1), x, self.down(a["b"], x, n + 1), h)
        if k == "or":
            return "(Or.imp (fun %s => %s) (fun %s => %s) %s)" % (x, self.down(a["a"], x, n + 1), x, self.down(a["b"], x, n + 1), h)
        if k == "not":
            return "(fun %s => %s (%s))" % (x, h, self.up(a["c"], x, n + 1))
        raise NoText("`unchanged` there")

    # -- what it means
    def meaning_text(self, module: str, rules: list[str]) -> str:
        """The module that ties the checked one, `TvmLean.Contracts.Checked.<module>`, to the meaning of the rules."""
        ns = "TvmLean.Contracts.Checked." + module
        shape = "[" + ", ".join(deep(p) for p in self.f.shape) + "]"
        A = self.args()
        parts = len(self.f.shape)
        out = ["import ContractCheckWhole", "import TvmLean.Proofs.Pipe.Link", "", "set_option maxRecDepth 4096", "set_option linter.unusedVariables false", "", "namespace %s" % ns, "", "open TvmLean TvmLean.Pipe", "",
               "def shape : Shape := %s" % shape, "",
               "def always : Always := { shape := shape, cond := %s }" % deep(lang.always_json(self.f)["cond"]), ""]
        olds, news = [self.var(i, False) for i in self.free], [self.var(i, True) for i in self.free]
        hs = lambda s: ["%s%d" % (s, k) for k in range(parts)]

        def shown(new: bool, h: str) -> str:
            """`Shape.Reads` from the layouts of its parts."""
            r = "rfl"
            for x in reversed(hs(h)):
                r = "⟨⟨_, rfl, _, rfl, %s⟩, %s⟩" % (x, r)
            return r
        hc = ["hc%d" % k for k in range(len(self.f.always))]
        nwf = sum(1 for s in self.f.slots if head(s.ty) == "dict" and s.ty["dict"]["key"])
        out += ["/-- What is proved of the data after every transaction implies what the file says is always true of them. -/",
                "theorem always_link%s (data : Option Cell) (h : Inv%s data) : always.Holds (data.getD Cell.empty) := by" % (self.params(), A),
                "  obtain ⟨%s⟩ := h" % ", ".join(olds + hs("ho") + hc + ["_"] * nwf),
                "  exact ⟨%s, %s, %s⟩" % (self.values(False), shown(False, "ho"), "trivial" if not hc else hc[0] if len(hc) == 1 else "⟨%s⟩" % ", ".join(hc)), ""]
        for n in rules:
            r = self.f.rules[n]
            sends = "sends" in conjuncts(r.premise)
            cs = conjuncts(r.premise)
            if sends:
                # the premise as it stands: a tuple with the message in the place of `sends`
                pat = [("⟨o, ho⟩" if c == "sends" else "p%d" % k) for k, c in enumerate(cs)]
                ps = ["p%d" % k for k, c in enumerate(cs) if c != "sends"]
                arg = "trivial" if not ps else ps[0] if len(ps) == 1 else "⟨%s⟩" % ", ".join(ps)
                rest = lang.conj([c for c in cs if c != "sends"])
                pr = "fun ha %s => %s" % ("⟨%s⟩" % ", ".join(pat) if len(pat) > 1 else pat[0], self.up(r.concl, "(h ha o ho %s)" % self.down(rest, arg)))
            else:
                pr = "fun ha hp => %s" % self.up(r.concl, "(h ha %s)" % self.down(r.premise, "hp"))
            out += ["/-- The rule `%s`, as data. -/" % n,
                    "def rule_%s : Rule :=" % n, "  { shape := shape, assumed := %s,\n    premise := %s,\n    concl := %s }" % (deep(lang.assumed(self.f, r)), deep(r.premise), deep(r.concl)), "",
                    "theorem link_%s%s (e : Tx.Env) (old new actions : Cell) (hi : ¬∃ c, Tx.Installs actions c) (h : R_%s%s e old new actions) : rule_%s.Holds e old new actions := by" % (n, self.params(), n, A, n),
                    "  obtain ⟨%s⟩ := h" % ", ".join(olds + news + hs("ho") + hs("hn") + ["h"]),
                    "  exact ⟨%s, %s, %s, %s, %s⟩" % (self.values(False), self.values(True), shown(False, "ho"), shown(True, "hn"), pr), ""]
        if rules:
            conj = " ∧ ".join("rule_%s.Holds e old new actions" % n for n in rules)
            pat = "⟨%s⟩" % ", ".join("h%d" % k for k in range(len(rules))) if len(rules) > 1 else "h0"
            val = "⟨%s⟩" % ", ".join("link_%s%s _ _ _ _ hi h%d" % (n, A, k) for k, n in enumerate(rules)) if len(rules) > 1 else "link_%s%s _ _ _ _ hi h0" % (rules[0], A)
            out += ["/-- **Every rule, in the meaning of the language, of every committed run of the code** from data that satisfy the invariant. -/",
                    "theorem meaning%s : Tx.KeepsRule code (Inv%s) (fun _ _ => False) (fun e old new actions => %s) :=" % (self.params(), A, conj),
                    "  Pipe.keepsRule_mono (keepsRule%s) fun e old new actions hi %s => %s" % (A, pat, val), ""]
        out += ["end %s" % ns, ""]
        return "\n".join(out)


def has_out_value(x) -> bool:
    return x == "outValue" or isinstance(x, dict) and any(has_out_value(y) for y in x[next(iter(x))].values() if isinstance(y, (dict, str)))


def conjuncts(c) -> list:
    if isinstance(c, dict) and "and" in c and not isinstance(c, lang.Implicit):
        return [c["and"]["a"]] + conjuncts(c["and"]["b"])
    return [c]
