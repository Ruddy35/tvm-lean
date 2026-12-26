"""The only door between the author of the rules and the tool: an MCP server on standard input and output with six calls.

    python3 tools/pipeline/server.py PACKAGE JOURNAL [--submissions N] [--proofs N] [--runs N] [--proof-seconds S]

The author has no shell, no files and no network (drive.py starts it so); what it sends is a text of the language, the parts of a message to
try, a search word, an expression of integers. Each is parsed here by a grammar of its own, and none reaches a shell, a file name or a Lean source
as it is. The journal is written here and never shown."""
from __future__ import annotations

import argparse
import ast
import base64
import json
import re
import sys
import time
import traceback
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gates  # noqa: E402
import lang  # noqa: E402
import prove  # noqa: E402
import runs  # noqa: E402
import submit  # noqa: E402

DOCS = {"map": ("map.md", "every way a transaction can take effect: conditions, new data, messages (proved complete, but for the places it names)"),
        "standard": ("standard.md", "the general questions: who can do what, as far as the tool sees"),
        "listing": ("listing.txt", "the instructions of the code, `cell:bit instruction`"),
        "data": ("data.txt", "the cells of the account's data now")}
MAX_LINES, MAX_CHARS = 250, 14000


class Refused(Exception):
    """What the author asked cannot be done; the text says why."""


def words(s: object, n: int = 40000) -> str:
    if not isinstance(s, str):
        raise Refused("a text expected")
    if len(s) > n:
        raise Refused("too long: at most %d characters" % n)
    return s


def fits(schema: dict, x: object, what: str) -> None:
    """The arguments are what the call says it takes, and nothing else."""
    kinds = {"object": dict, "array": list, "string": str, "integer": int, "boolean": bool}
    if type(x) is not kinds[schema["type"]]:
        raise Refused("%s: %s expected" % (what, schema["type"]))
    if "enum" in schema and x not in schema["enum"]:
        raise Refused("%s: one of %s" % (what, ", ".join(schema["enum"])))
    if schema["type"] == "object":
        odd, miss = set(x) - set(schema["properties"]), set(schema.get("required", [])) - set(x)
        if odd or miss:
            raise Refused("%s are %s%s" % (what, ", ".join(schema["properties"]), "; missing: " + ", ".join(sorted(miss)) if miss else ""))
        for k, v in x.items():
            fits(schema["properties"][k], v, "%s, `%s`" % (what, k))
    if schema["type"] == "array":
        if len(x) > schema.get("maxItems", 100):
            raise Refused("%s: at most %d" % (what, schema.get("maxItems", 100)))
        for v in x:
            fits(schema["items"], v, what)


# ---- exact integers -------------------------------------------------------------------------------------------------------

def calc(text: str) -> int:
    def up(a, b):
        return -((-a) // b)
    fs = {"muldiv": lambda a, b, c: a * b // c, "muldivc": lambda a, b, c: up(a * b, c), "muldivr": lambda a, b, c: (2 * a * b + c) // (2 * c), "divc": up,
          "divr": lambda a, b: (2 * a + b) // (2 * b), "min": min, "max": max}

    def ev(x, depth=0):
        if depth > 60:
            raise Refused("nested too deep")
        if isinstance(x, ast.Expression):
            return ev(x.body, depth)
        if isinstance(x, ast.Constant) and type(x.value) is int:
            return x.value
        if isinstance(x, ast.UnaryOp) and isinstance(x.op, ast.USub):
            return -ev(x.operand, depth + 1)
        if isinstance(x, ast.BinOp):
            a, b = ev(x.left, depth + 1), ev(x.right, depth + 1)
            if isinstance(x.op, ast.Add):
                return a + b
            if isinstance(x.op, ast.Sub):
                return a - b
            if isinstance(x.op, ast.Mult):
                return a * b
            if isinstance(x.op, (ast.FloorDiv, ast.Div)):
                return a // b
            if isinstance(x.op, ast.Mod):
                return a % b
            if isinstance(x.op, ast.Pow) and 0 <= b <= 1024 and abs(a) <= 1 << 257:
                return a ** b
        if isinstance(x, ast.Call) and isinstance(x.func, ast.Name) and x.func.id in fs and not x.keywords:
            return fs[x.func.id](*[ev(y, depth + 1) for y in x.args])
        raise Refused("integers, + - * // % **, muldiv(a, b, c), muldivc (up), muldivr (nearest), divc, divr, min, max")
    try:
        r = ev(ast.parse(words(text, 2000).strip(), mode="eval"))
    except (SyntaxError, ZeroDivisionError, TypeError, ValueError, OverflowError) as e:
        raise Refused("%s" % e)
    if abs(r) >= 1 << 4096:
        raise Refused("a number too large")
    return r


# ---- a body in words --------------------------------------------------------------------------------------------------------

def body(text: str, names: dict[str, str | None]) -> runs.Cell:
    """`uint32 2, coins 5000000000, address sender, ref (uint8 1), maybe none, bits 0101, hex 0AFF`."""
    toks = re.findall(r"[(),]|[^\s(),]+", text)
    i = 0

    def cell(end: str | None) -> runs.Cell:
        nonlocal i
        bits, refs = "", []
        while i < len(toks) and toks[i] != ")":
            t = toks[i]
            i += 1
            if t == ",":
                continue
            if i >= len(toks):
                raise Refused("`%s` without a value" % t)
            v = toks[i]
            i += 1
            m = re.fullmatch(r"(uint|int)(\d{1,3})", t)
            if t in ("ref", "maybe") and v == "(":
                refs.append(cell(")"))
                if i >= len(toks) or toks[i] != ")":
                    raise Refused("`)` missing")
                i += 1
                bits += "1" if t == "maybe" else ""
            elif t == "maybe" and v == "none":
                bits += "0"
            elif m or t in ("coins", "bool"):
                n = int(m[2]) if m else 1
                try:
                    x = int(v, 0)
                except ValueError:
                    raise Refused("`%s` is no number" % v)
                if t == "coins":
                    bits += runs.coins_bits(x)
                elif not (-(1 << (n - 1)) if m and m[1] == "int" else 0) <= x < 1 << (n - 1 if m and m[1] == "int" else n):
                    raise Refused("%d is not in %s" % (x, t))
                else:
                    bits += runs.num_bits(x, n)
            elif t == "address":
                bits += runs.adr_bits(address(v, names))
            elif t == "bits" and re.fullmatch(r"[01]+", v):
                bits += v
            elif t == "hex" and re.fullmatch(r"[0-9a-fA-F]+", v):
                bits += "".join(format(int(c, 16), "04b") for c in v)
            else:
                raise Refused("`%s %s`: a field is `uint32 5`, `int8 -1`, `coins 5000000000`, `bool 1`, `address ...`, `bits 0101`, `hex 0AFF`, `ref ( ... )`, `maybe none`, `maybe ( ... )`" % (t, v))
        if end is None and i < len(toks):
            raise Refused("`)` without `(`")
        try:
            return runs.Cell(bits, refs)
        except runs.Unknown:
            raise Refused("a cell holds at most 1023 bits and 4 references")
    try:
        return cell(None)
    except runs.Unknown as e:
        raise Refused("%s" % e)


def address(v: str, names: dict[str, str | None]) -> str | None:
    if v in names:
        return names[v]
    if re.fullmatch(r"-?\d{1,3}:[0-9a-fA-F]{64}", v):
        return v.lower()
    raise Refused("`%s` is no address: 0:<64 hexadecimal digits>, or one of %s" % (v, ", ".join(sorted(names))))


# ---- the calls --------------------------------------------------------------------------------------------------------------

class Door:
    def __init__(self, a):
        self.p = submit.Package(a.package)
        self.j = submit.Journal(a.journal, self.p, a.submissions, a.proofs, a.proof_seconds)
        self.runs = a.runs
        self.guide = (Path(__file__).resolve().parent / "skill" / "LANGUAGE.md").read_text()

    def tools(self) -> list[dict]:
        def t(name, text, props, need=()):
            return {"name": name, "description": text, "inputSchema": {"type": "object", "properties": props, "required": list(need), "additionalProperties": False}}
        s, n = {"type": "string"}, {"type": "integer"}
        docs = ", ".join("%s: %s" % (k, v[1]) for k, v in DOCS.items() if (self.p.dir / v[0]).exists())
        return [
            t("read", "Read a document about the contract. language: the reference of the language of rules; %s. By lines (`from`, `lines`), or only the lines with a word (`find`), with some lines around." % docs,
              {"document": {"type": "string", "enum": ["language"] + [k for k, v in DOCS.items() if (self.p.dir / v[0]).exists()]}, "from": n, "lines": n, "find": s, "around": n}, ["document"]),
            t("calc", "Exact integers: + - * // % **, muldiv(a, b, c), muldivc (rounded up), muldivr (nearest), divc, divr, min, max.", {"expression": s}, ["expression"]),
            t("run", "Try messages on a copy of the account: each on the state the last one left. Nothing is sent anywhere. A run says what the contract does with a message from this sender, and only that: "
              "you may write from any address here, also from one nobody but its owner can use. What you try is also looked at when your rules are checked.",
              {"messages": {"type": "array", "maxItems": 8, "items": {"type": "object", "additionalProperties": False, "required": ["body"], "properties": {
                  "kind": {"type": "string", "enum": ["internal", "external"]}, "from": {"type": "string", "description": "0:<64 hex digits>, `stranger`, `me`, or an address found in the data: see `names` in an answer"},
                  "value": {"type": "string", "description": "nanoTON, an integer"}, "bounced": {"type": "boolean"},
                  "body": {"type": "string", "description": "fields in order: `uint32 2, coins 5000000000, address stranger, ref ( uint8 1 ), maybe none, bits 01, hex 0AFF`; empty for an empty body"}}}}}, ["messages"]),
            t("submit", "Submit your file of rules. The tool parses it, tries each rule on many transactions, refuses what checks nothing, breaks the code in many ways to see what your rules notice, and proves what is left. "
              "Takes minutes; the proofs %d s at most. Every submission stays in the report." % prove.most(self.j.proof_time), {"rules": s}, ["rules"]),
            t("status", "How many submissions, proofs and runs are left, and the answer to the last submission again.", {}),
            t("finish", "End the work: the last submission is the one the report is about. `summary`: at most 150 words for the owner, quoted as your words. `concluded`: for every rule the contract ever broke, also one you have "
              "changed since, what you concluded: `flaw` (the contract does what it owes its people not to do), `mistake` (you had misread it: the rule asked for what nobody promised), `unclear` (only its owner can say); `why`: who loses and "
              "how much, or what you had misread.",
              {"summary": s, "concluded": {"type": "array", "maxItems": 60, "items": {"type": "object", "additionalProperties": False, "required": ["rule", "conclusion", "why"], "properties": {
                  "rule": s, "conclusion": {"type": "string", "enum": list(CONCLUSIONS)}, "why": s}}}}, ["summary", "concluded"])]

    def names(self, data: runs.Cell) -> dict[str, str | None]:
        """Addresses a message may be written from: those standard ones found at the start of any bit of the data cells, by where they are."""
        out: dict[str, str | None] = {"stranger": runs.STRANGER, "me": self.p.contract.address, "none": None}
        last = self.j.last()
        if last:
            try:
                f = lang.parse(last["text"])
                out |= runs.addresses(f.data, runs.read(f.data, data))
            except (lang.Bad, runs.NoData):
                pass
        seen, todo = 0, [("data", data)]
        while todo and seen < 40:
            path, c = todo.pop(0)
            seen += 1
            for m in re.finditer(r"(?=1000{8}|10011111111)", c.bits):
                if len(c.bits) >= m.start() + 267 and re.search("1", c.bits[m.start() + 11:m.start() + 100] or "0"):
                    out.setdefault("%s:%d" % (path, m.start()), runs.bits_adr(c.bits[m.start():m.start() + 267]))
            todo += [("%s.%d" % (path, i), r) for i, r in enumerate(c.refs)]
        return dict(list(out.items())[:24])

    def call(self, name: str, a: dict) -> str:
        if self.j.log["end"]:
            raise Refused("the work is ended")
        return getattr(self, "do_" + name)(**a)

    def do_read(self, document: str, find: str | None = None, lines: int = 120, around: int = 2, **k) -> str:
        start = k.get("from", 1)
        text = self.guide if document == "language" else (self.p.dir / DOCS[document][0]).read_text()
        ls = text.split("\n")
        if find:
            w = words(find, 200).lower()
            hits = [i for i, l in enumerate(ls) if w in l.lower()]
            show = sorted({j for i in hits for j in range(max(0, i - around), min(len(ls), i + around + 1)) if j >= start - 1})
            head = "%d lines of %d have `%s`" % (len(hits), len(ls), find)
        else:
            show = list(range(max(0, start - 1), min(len(ls), start - 1 + max(1, lines))))
            head = "%d lines" % len(ls)
        out, n, last, done = [], 0, None, []
        for i in show[:MAX_LINES]:
            l = "%d  %s" % (i + 1, ls[i][:2000])
            if n + len(l) > MAX_CHARS:
                break
            if last is not None and i != last + 1:
                out.append("...")
            out.append(l)
            n += len(l)
            last = i
            done.append(i)
        read = set(self.j.log["read"].get(document, [])) | set(done)
        self.j.log["read"][document] = sorted(read)
        self.j.log.setdefault("lines", {})[document] = len(ls)
        self.j.save()
        more = "" if len(done) == len(show) else "\n(%d more: `from` %d)" % (len(show) - len(done), (done[-1] if done else 0) + 2)
        return head + "\n" + "\n".join(out) + more

    def do_calc(self, expression: str) -> str:
        return str(calc(expression))

    def do_run(self, messages: list) -> str:
        used = self.j.log.setdefault("tried", 0)
        if used + len(messages) > self.runs:
            raise Refused("no runs are left (%d were allowed)" % self.runs)
        self.j.log["tried"] = used + len(messages)
        data, balance, out = runs.of_boc(self.p.contract.data), self.p.contract.balance, []
        for k, m in enumerate(messages):
            names = self.names(data)
            kind = m.get("kind", "internal")
            try:
                value = min(int(words(m.get("value", "1000000000"), 60)), runs.SUPPLY)
            except ValueError:
                raise Refused("`value` is a number of nanoTON")
            sender = address(m.get("from", "stranger"), names) if kind == "internal" else runs.STRANGER
            if sender is None:
                raise Refused("a message has a sender")
            msg = runs.Msg(kind, body(words(m["body"], 20000), names), sender, max(0, value), True, bool(m.get("bounced")), "a message of the author's: " + " ".join(m["body"].split())[:120], "author")
            job = {"states": [{"data": runs.b64(data), "balance": balance}], "cases": [msg.json()], "always": {"shape": [], "cond": "tru"}, "rules": [], "full": True}
            r = gates.ask_runs(self.p.contract, job, self.j.dir / "work")["runs"][0]
            self.j.add_run(data, balance, msg)
            who = "anybody, an external message" if kind == "external" else sender + "".join(" (%s)" % n for n, v in names.items() if v == sender and n != sender)
            out.append("%d. from %s, %d nanoTON: %s" % (k + 1, who, value if kind == "internal" else 0, "accepted, exit code %s" % r["exit"] if r["effect"] == "done" else
                       "refused: %s, exit code %s; nothing changes" % (r["why"], r.get("exit")) if r["effect"] == "none" else "%s, exit code %s; nothing changes" % (r["why"], r.get("exit"))))
            if r["effect"] == "done":
                out += ["   sends %s nanoTON to %s, bounce %s%s" % (submit.amount(o["value"]), o["to"] + "".join(" (%s)" % n for n, v in names.items() if v == o["to"]), "yes" if o["bounce"] else "no", ", operation 0x" + o["op"] if o["op"] else "")
                        for o in r["outs"]] or ["   sends nothing"]
                new = runs.of_boc(base64.b64decode(r["data"]))
                out.append("   the data stay as they are" if new.hash == data.hash else "   the data are now " + "; ".join(prepare_cells(new)))
                data = new
                balance = max(0, r["balance"] - r["fees"] - sum(o["value"] for o in r["outs"]))
        self.j.save()
        out.append("names you can use for addresses: " + ", ".join("%s = %s" % (n, v) for n, v in self.names(data).items() if v))
        return "\n".join(out)

    def do_submit(self, rules: str) -> str:
        return self.j.submit(words(rules))

    def do_status(self) -> str:
        l = self.j.log
        out = ["%d of %d submissions, %d of %d proofs, %d of %d runs used. The proofs of one submission take %d s at most." % (len(l["submissions"]), self.j.limit, l.get("proofs", 0), self.j.proofs, l.get("tried", 0), self.runs, prove.most(self.j.proof_time))]
        if l.get("answer"):
            out.append(l["answer"])
        return "\n\n".join(out)

    def do_finish(self, summary: str, concluded: list = ()) -> str:
        if not self.j.last():
            raise Refused("nothing was submitted that could be read")
        broken, said = self.j.broken(), {x["rule"].strip("` "): x for x in concluded}
        away = [n for n in said if n not in broken]
        if away:
            raise Refused("the contract never broke " + ", ".join("`%s`" % n for n in away))
        left = [n for n in broken if n not in said or not said[n]["why"].strip()]
        if left:
            raise Refused("the contract broke these rules, and you have not said what you concluded of each, with a reason (`concluded`): " + "; ".join("`%s` (submission %s)" % (n, ", ".join(str(x["n"]) for x in broken[n])) for n in left))
        self.j.log["end"] = {"at": int(time.time()), "summary": words(summary, 4000), "concluded": {n: {"conclusion": x["conclusion"], "why": words(x["why"], 1500)} for n, x in said.items()}}
        self.j.save()
        return "The work is ended. The report is written by the tool."


CONCLUSIONS = ("flaw", "mistake", "unclear")


class Critic(Door):
    """The second agent: it reads the contract and the rules another one wrote and the tool accepted, and looks for what they all allow and somebody loses by.
    An objection is a transaction of the contract, or an outcome a broken contract could have; the tool looks whether it is so and whether no rule forbids it."""

    def __init__(self, a):
        super().__init__(a)
        journal = json.loads((a.critic.resolve() / "journal.json").read_text())
        self.of = next(s for s in reversed(journal["submissions"]) if s.get("rules") is not None)
        self.f = lang.parse(self.of["text"])
        pr = (self.of.get("proof") or {}).get("rules", {})
        self.names_ = [n for n in self.of["passed"] if pr.get(n, {}).get("state") != "refused"]
        fixed = [i for i, x in enumerate(self.f.slots) if x.fixed and self.f.paths[i] not in self.of.get("loose", [])]
        self.asked = [(n, lang.rule_json(self.f, self.f.rules[n])) for n in self.names_] + [
            ("%s : fixed" % self.f.paths[i], {"shape": self.f.shape, "assumed": "tru", "premise": "tru", "concl": {"same": {"i": i}}}) for i in fixed]
        broken = [x["rule"] for x in self.of["findings"] if x["kind"] != "assumption"]
        self.rules_text = "\n".join(["The data and the messages, as the author says:", "", self.of["text"].split("\nrule ")[0].strip(), "", "The rules the tool accepted (the contract breaks none of them in the transactions tried; `proved`: in none at all):", ""] +
                                    ["%s %s   # %s" % (n, self.of["said"][n], pr.get(n, {}).get("state", "not proved")) for n in self.names_] + ["%s   # proved" % n for n, _ in self.asked[len(self.names_):]] +
                                    (["", "The rules the contract breaks (found already):", ""] + ["%s %s" % (n, self.of["said"].get(n, "")) for n in broken] if broken else []) +
                                    (["", "The author could not say:", ""] + ["- " + g for g in self.of["gaps"]] if self.of["gaps"] else []))

    def tools(self) -> list[dict]:
        keep = {t["name"]: t for t in super().tools() if t["name"] in ("read", "calc", "run", "status", "finish")}
        keep["read"]["inputSchema"]["properties"]["document"]["enum"].append("rules")
        keep["read"]["description"] += " rules: what the author wrote and the tool accepted."
        keep["finish"]["description"] = "End the work. `summary`: at most 150 words: what of your objections matters most."
        keep["finish"]["inputSchema"] = {"type": "object", "properties": {"summary": {"type": "string"}}, "required": ["summary"], "additionalProperties": False}
        run = keep["run"]["inputSchema"]["properties"]["messages"]
        s = {"type": "string"}
        return list(keep.values()) + [{"name": "object", "description": "An objection: somebody loses, and no rule forbids it. `messages`: as in `run`; the last one is the one you mean. Without `instead`: the contract itself does it. "
                "With `instead`: what a broken contract could do with this last message and no rule would notice: the messages it sends, and the fields that are then otherwise. The tool looks whether the rules allow it, and records it.",
                "inputSchema": {"type": "object", "additionalProperties": False, "required": ["messages", "who_loses", "why"], "properties": {"messages": run, "who_loses": s, "why": s, "instead": {
                    "type": "object", "additionalProperties": False, "required": ["sends", "fields"], "properties": {
                        "sends": {"type": "array", "maxItems": 4, "items": {"type": "object", "additionalProperties": False, "required": ["to", "value"], "properties": {"to": s, "value": s}}},
                        "fields": {"type": "array", "maxItems": 20, "items": {"type": "object", "additionalProperties": False, "required": ["field", "value"], "properties": {"field": s, "value": s}}}}}}}}]

    def do_read(self, document: str, **k) -> str:
        if document == "rules":
            return self.rules_text
        return super().do_read(document, **k)

    def do_finish(self, summary: str) -> str:
        self.j.log["end"] = {"at": int(time.time()), "summary": words(summary, 4000)}
        self.j.save()
        return "The work is ended. The report is written by the tool."

    def said_step(self, data: runs.Cell, m: runs.Msg, r: dict) -> dict:
        """A step of an objection as the page says a run: the sender and the receivers by their names in the data, the fields that change."""
        def fields(c: runs.Cell) -> dict:
            try:
                return flat(self.f.data, runs.read(self.f.data, c))
            except runs.NoData:
                return {}
        names = {v: n for n, v in fields(data).items() if isinstance(v, str)}
        old, new = fields(data), fields(runs.of_boc(base64.b64decode(r["data"]))) if r.get("data") else {}
        return {"from": "anybody (an external message)" if m.kind == "external" else "the contract itself" if m.sender == self.p.contract.address else "the `%s` of the data" % names[m.sender] if m.sender in names else "a stranger",
                "sender": m.sender if m.kind == "internal" else None, "message": gates.described(self.f, m).split("author's: ", 1)[-1], "value": m.value if m.kind == "internal" else 0, "bounced": m.bounced, "effect": r["effect"], "exit": r.get("exit"),
                "sent": r.get("outs", []) if r["effect"] == "done" else [], "changed": {p: [v, new[p]] for p, v in old.items() if p in new and new[p] != v} if r["effect"] == "done" else {}}

    def do_object(self, messages: list, who_loses: str, why: str, instead: dict | None = None) -> str:
        if not messages:
            raise Refused("an objection is about a transaction: `messages`")
        if len(self.j.log.setdefault("objections", [])) >= 12:
            raise Refused("no objections are left (12 were allowed)")
        text = self.do_run(messages)
        data, balance, last = self.j.given[-1]
        job = {"states": [{"data": runs.b64(d), "balance": b} for d, b, _ in self.j.given[-len(messages):]], "always": lang.always_json(self.f), "rules": [r for _, r in self.asked], "full": True,
               "cases": [{**m.json(), "state": i} for i, (_, _, m) in enumerate(self.j.given[-len(messages):])]}
        if instead:
            try:
                vals = runs.read(self.f.data, data)
            except runs.NoData as e:
                raise Refused("the data are not as the author says: %s" % e)
            names = self.names(data)
            for x in instead["fields"]:
                self.put(vals, x["field"], x["value"], names)
            outs = []
            for x in instead["sends"]:
                to = address(x["to"], names)
                if to is None or not re.fullmatch(r"\d{1,40}", x["value"]):
                    raise Refused("a message sent has an address and a number of nanoTON")
                outs.append({"to": to, "value": int(x["value"]), "bounce": False})
            try:
                job["outcomes"] = [{"case": len(messages) - 1, "data": runs.b64(runs.write(self.f.data, vals)), "outs": outs}]
            except (runs.Unknown, TypeError, ValueError) as e:
                raise Refused("such data cannot be written: %s" % e)
        a = gates.ask_runs(self.p.contract, job, self.j.dir / "work")
        steps = a["runs"]
        if instead:
            o = a["outcomes"][0]
            if o.get("why"):
                raise Refused("the last message is no transaction")
            hit = [self.asked[k][0] for k in o["broken"]] + ([] if o["always"] else ["the form of the data"])
            if sum(x["value"] for x in outs) > o["balance"]:
                raise Refused("it would send more than the balance (%d)" % o["balance"])
        else:
            hit = sorted({self.asked[k][0] for r in steps for k in r["broken"]})
            if steps[-1]["effect"] != "done":
                return text + "\n\nNot recorded: the contract refuses the last message. Say with `instead` what a broken one could do."
        if hit:
            return text + "\n\nNot recorded: this is forbidden already, by " + ", ".join("`%s`" % n for n in hit)
        self.j.log["objections"].append({"real": not instead, "messages": messages, "instead": instead and {**instead, "sends": [{"to": o["to"], "value": o["value"]} for o in outs]}, "who loses": words(who_loses, 1000), "why": words(why, 2000), "run": text,
                                           "steps": [self.said_step(d, m, r) for (d, _, m), r in zip(self.j.given[-len(messages):], steps)]})
        self.j.save()
        return text + "\n\nRecorded: no rule forbids it" + (", and the contract does it." if not instead else "; the contract does not do it, a broken one could.")

    def put(self, vals: dict, path: str, value: str, names: dict) -> None:
        fs, at = self.f.data, vals
        parts = path.split(".")
        for i, p in enumerate(parts):
            x = next((y for y in fs.items if y.name == p), None)
            if x is None:
                raise Refused("the data have no field `%s`" % path)
            if i < len(parts) - 1:
                if not x.sub or x.ty != "cell":
                    raise Refused("`%s` has no fields" % p)
                fs, at = x.sub, at[p]
            elif lang.is_num(x.ty) and re.fullmatch(r"\d{1,80}", value) and int(value) <= runs.width(x.ty):
                at[p] = int(value)
            elif lang.is_adr(x.ty):
                at[p] = address(value, names)
            else:
                raise Refused("`%s`: a number within its width, or an address" % path)


def flat(fs: lang.Fields, vals: dict, pre="") -> dict:
    """The fields of the data as they are read, by their paths; a dictionary or a cell not looked into is left out."""
    out: dict = {}
    for x in fs.items:
        v = vals.get(x.name)
        if x.sub and x.ty == "cell" and isinstance(v, dict):
            out |= flat(x.sub, v, pre + x.name + ".")
        elif isinstance(v, (int, str)):
            out[pre + x.name] = v
    return out


def prepare_cells(c: runs.Cell) -> list[str]:
    import prepare
    return [x.split(": ", 1)[0] + " " + x.rsplit(" ", 1)[1] if "b" not in x.rsplit(": ", 1)[1] else x for x in prepare.cells(c)[:12]]


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("package", type=Path)
    ap.add_argument("journal", type=Path)
    ap.add_argument("--submissions", type=int, default=12)
    ap.add_argument("--proofs", type=int, default=8)
    ap.add_argument("--runs", type=int, default=120)
    ap.add_argument("--proof-seconds", type=int, default=900)
    ap.add_argument("--critic", type=Path, metavar="JOURNAL", help="the calls of the critic of the rules in this journal")
    a = ap.parse_args()
    a.package, a.journal = a.package.resolve(), a.journal.resolve()
    door, out = (Critic if a.critic else Door)(a), sys.stdout
    sys.stdout = sys.stderr         # (nothing but the protocol goes out)
    calls = open(a.journal / "calls.jsonl", "a")

    def send(x: dict) -> None:
        out.write(json.dumps(x, ensure_ascii=False) + "\n")
        out.flush()
    for line in sys.stdin:
        try:
            q = json.loads(line)
        except ValueError:
            continue
        if "id" not in q:
            continue
        m, r = q.get("method"), {"jsonrpc": "2.0", "id": q["id"]}
        if m == "initialize":
            send({**r, "result": {"protocolVersion": q["params"].get("protocolVersion", "2025-06-18"), "capabilities": {"tools": {}}, "serverInfo": {"name": "contract", "version": "1"}}})
        elif m == "ping":
            send({**r, "result": {}})
        elif m == "tools/list":
            send({**r, "result": {"tools": door.tools()}})
        elif m == "tools/call":
            t0, bad = time.time(), False
            name, args = q["params"].get("name", ""), q["params"].get("arguments") or {}
            try:
                tool = next((t for t in door.tools() if t["name"] == name), None)
                if tool is None:
                    raise Refused("there is no such call")
                fits(tool["inputSchema"], args, "the arguments of `%s`" % name)
                text = door.call(name, args)
                if name == "submit":
                    door.j.log["answer"] = text
                    door.j.save()
            except Refused as e:
                text, bad = str(e), True
            except Exception:       # an error of the tool: the author is told so, the journal has it
                (a.journal / "errors.txt").open("a").write(traceback.format_exc() + "\n")
                text, bad = "the tool itself failed at this; it says nothing about the contract. Try something else", True
            calls.write(json.dumps({"at": round(t0, 1), "seconds": round(time.time() - t0, 1), "call": name, "arguments": args, "answer": text, "error": bad}, ensure_ascii=False) + "\n")
            calls.flush()
            send({**r, "result": {"content": [{"type": "text", "text": text}], "isError": bad}})
        else:
            send({**r, "error": {"code": -32601, "message": "no such method"}})
    return 0


if __name__ == "__main__":
    sys.exit(main())
