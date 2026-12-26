"""The gates a file of rules goes through before anything is proved (0 to 3, 5, what a role says), and what it is worth afterwards (4, 6).

Every answer comes from transactions of the model and from `Rule.check` (TvmLean/Proofs/Pipe/Check.lean), run by `tvm-lean-pipe`; this file asks
the questions and reads the answers. A refusal names the gate, the rule and what was seen. A rule the contract itself breaks is no refusal but a finding."""
from __future__ import annotations

import base64
import json
import subprocess
from dataclasses import dataclass, field
from pathlib import Path

import lang
import runs
import say

ROOT = Path(__file__).resolve().parent.parent.parent
BIN = ROOT / ".lake" / "build" / "bin" / "tvm-lean-pipe"


def boc(source: str) -> bytes:
    """A BOC by a file (its bytes, hexadecimal or base64), or another source of tools/boc2lean, as one the program of the gates reads."""
    raw = runs.boc2lean.load_source(source if source.split(":")[0] in ("list", "b64", "hex", "file") else "file:" + source)
    return runs.of_boc(raw).boc()


@dataclass
class Contract:
    code: bytes
    data: bytes
    balance: int = 10 * runs.TON
    address: str = "0:" + "11" * 32
    now: int = 1_790_000_000
    gv: int = 13
    config: Path = ROOT / "tools" / "txoracle" / "testnet-config.b64"


@dataclass
class Refusal:
    gate: str
    rule: str
    text: str
    witness: dict | None = None


@dataclass
class Result:
    refusals: list[Refusal] = field(default_factory=list)
    findings: list[dict] = field(default_factory=list)      # rules the contract breaks, with the run
    warnings: list[Refusal] = field(default_factory=list)   # what is accepted, but says less than it could
    rules: list[str] = field(default_factory=list)          # those that passed
    seen: dict = field(default_factory=dict)                # how many runs, how much of the code
    mutants: dict | None = None
    table: list[dict] = field(default_factory=list)


def ask(job: dict, work: Path, timeout=600) -> dict:
    work.mkdir(parents=True, exist_ok=True)
    (work / "job.json").write_text(json.dumps(job))
    r = subprocess.run([str(BIN), str(work / "job.json"), str(work / "answer.json")], capture_output=True, text=True, timeout=timeout)
    if r.returncode:
        raise RuntimeError("tvm-lean-pipe: " + (r.stderr or r.stdout)[-600:])
    return json.loads((work / "answer.json").read_text())


def world(c: Contract) -> dict:
    return {"code": base64.b64encode(c.code).decode(), "config": c.config.read_text().strip(), "gv": c.gv, "address": c.address, "now": c.now}


def ask_runs(c: Contract, job: dict, work: Path) -> dict:
    return ask({**world(c), **job}, work)


def listing(c: Contract, work: Path) -> list[dict]:
    return ask({"what": "dis", "code": base64.b64encode(c.code).decode()}, work)["places"]


def after(c):
    """A condition on the data, of the data after the transaction."""
    if isinstance(c, dict):
        return {k: {a: (True if a == "new" else after(b)) for a, b in v.items()} for k, v in c.items()}
    return [after(x) for x in c] if isinstance(c, list) else c


def described(f: lang.File, m: runs.Msg) -> str:
    """A message in words; of one drawn from the map or tried by the author, by the fields its body has."""
    if m.what.startswith(("path ", "a message of the author's")) and m.kind == "internal":
        x = next((x for x in f.messages.values() if x.op is not None and m.body.bits[:32] == runs.num_bits(x.op, 32)), None)
        if x:
            try:
                vals = runs.read(x.fields, runs.Cell(m.body.bits[32:], m.body.refs))
                return runs.Maker.said(x, {k: v for k, v in vals.items() if k}) + (", bounced" if m.bounced else "")
            except runs.NoData:
                pass
    return m.what


class Gates:
    def __init__(self, c: Contract, f: lang.File, work: Path, given: list = (), places: list[dict] | None = None,
                 drawn: list = ()):
        """`given`: messages the author tried, `drawn`: those of the paths of the map; each with the data and the balance it is of."""
        self.c, self.f, self.work, self.r = c, f, work, Result()
        self.say = say.Say(f)
        self.given, self.places, self.drawn = list(given), places, drawn

    # -- in words
    def who(self, m: runs.Msg) -> str:
        if m.kind != "internal":
            return {"external": "anybody (an external message)", "tick": "the network", "tock": "the network"}[m.kind]
        names = [k for k, v in self.maker.people_of(m.state).items() if v == m.sender]
        return " = ".join("the `%s` of the data" % n if n in self.f.paths else n for n in names) or m.sender

    def stranger(self, m: runs.Msg) -> bool:
        """The sender can be anybody: nobody the data name, nor the contract itself."""
        return m.kind == "external" or m.kind == "internal" and all(v != m.sender for k, v in self.maker.people_of(m.state).items() if k != "a stranger")

    def run_said(self, i: int, **more) -> dict:
        m, a = self.msgs[i], self.a["runs"][i]
        s = self.maker.states[m.state]
        # (a run whose actions fail changes nothing and sends nothing, whatever it committed)
        done = a["effect"] == "done"
        r = {"from": self.who(m), "sender": m.sender if m.kind == "internal" else None, "stranger": self.stranger(m), "message": described(self.f, m), "value": m.value if m.kind == "internal" else 0,
             "state": s.what, "exit": a.get("exit"), "effect": a["effect"], "why": a.get("why", ""), "sent": a.get("outs", []) if done else [], "body": runs.b64(m.body), "bounced": m.bounced}
        if a.get("changed") and done:
            old = self.a["states"][m.state]["fields"]
            r["changed"] = {p: [o, n] for p, o, n in zip(self.f.paths, old, a.get("news", [])) if o != n}
        return {**r, **more}

    def operation(self, m: runs.Msg) -> str:
        b = m.body.bits
        if len(b) < 32:
            return "an empty body" if not b else "a body under 32 bits"
        n = int(b[:32], 2)
        return next((x.name for x in self.f.messages.values() if x.op == n), "0x%08x" % n) + (", bounced" if m.bounced else "")

    # -- the questions
    def variants(self) -> list[dict]:
        """The rules asked: each rule, what a `fixed` field says, each thing a rule says alone, then each rule with one part struck out."""
        f, out = self.f, []
        shape, tru = f.shape, "tru"
        self.names = list(f.rules)
        for n, r in f.rules.items():
            out.append(("rule", n, None, lang.rule_json(f, r)))
        for i, s in enumerate(f.slots):
            if s.fixed:
                out.append(("fixed", f.paths[i], None, {"shape": shape, "assumed": tru, "premise": tru, "concl": {"same": {"i": i}}}))
        for n, (c, _, _) in f.always.items():
            out.append(("always", n, None, {"shape": shape, "assumed": tru, "premise": tru, "concl": after(c)}))
        for n, r in f.rules.items():
            cs = say.conjuncts(r.concl)
            for c in cs if len(cs) > 1 else []:
                out.append(("part", n, c, {**lang.rule_json(f, r), "concl": c}))
        self.main = len(out)
        for n, r in f.rules.items():
            j = lang.rule_json(f, r)
            for x, d in say.atoms(r.premise, False):
                out.append(("strong", n, ("when", x), {**j, "premise": d}))
            for x, d in say.atoms(r.concl, True):
                out.append(("strong", n, ("then", x), {**j, "concl": d}))
            for path, k in say.literals(r.concl):
                for m in (k - 1, k + 1):
                    if m >= 0:
                        out.append(("loose", n, (k, m), {**j, "concl": say.put(r.concl, path, m)}))
            for a in r.under:
                rest = lang.conj([f.assumes[b][0] for b in r.under if b != a])
                out.append(("without", n, a, {**j, "assumed": rest}))
        for n, (c, _, _) in f.always.items():
            for x, d in say.atoms(c, True):
                out.append(("strong", n, ("always", x), {"shape": shape, "assumed": tru, "premise": tru, "concl": after(d)}))
            for path, k in say.literals(c):
                for m in (k - 1, k + 1):
                    if m >= 0:
                        out.append(("loose", n, (k, m), {"shape": shape, "assumed": tru, "premise": tru, "concl": after(say.put(c, path, m))}))
        for a, (c, _, _, _) in f.assumes.items():
            # the assumption is true, or not, of a run
            out.append(("assumed", a, True, {"shape": shape, "assumed": tru, "premise": c, "concl": tru}))
        return out

    def run(self, stub=True, mutants=True) -> Result:
        f, c, r = self.f, self.c, self.r
        # gate 1, first: do the data of the account have the form at all?
        try:
            self.maker = runs.Maker(f, runs.of_boc(c.data), c.balance, c.address, [*self.given, *self.drawn])
        except runs.NoData as e:
            r.refusals.append(Refusal("1", "data", "the data of the account are not so: %s" % e))
            return r
        if self.places is None:
            self.places = listing(c, self.work)
        self.msgs = self.maker.messages(runs.code_numbers(self.places))
        self.asked = self.variants()
        self.a = ask({**world(c), "states": [s.json() for s in self.maker.states], "cases": [m.json() for m in self.msgs], "always": lang.always_json(f),
                      "rules": [j for _, _, _, j in self.asked], "main": self.main, "stub": stub, "mutants": mutants}, self.work)
        a = self.a
        if not a["states"][0]["always"]:
            bad = [n for n, (x, _, _) in f.always.items()]
            r.refusals.append(Refusal("1", ", ".join(bad) or "data", "it is not true of the data of the account: " + ", ".join(
                "%s = %s" % (p, v) for p, v in zip(f.paths, a["states"][0]["fields"]))))
            return r
        # the runs from data of which the theorems speak
        self.good = [i for i, m in enumerate(self.msgs) if a["states"][m.state]["always"] and a["runs"][i]["effect"] != "none"]
        self.base = [i for i, m in enumerate(self.msgs) if a["states"][m.state]["always"]]
        bad = [i for i, m in enumerate(self.msgs) if a["runs"][i].get("same") is False]
        if bad:
            raise RuntimeError("the runs of the gates are not those of the model: %d" % len(bad))
        # (a get-method is run by no message)
        a["places"] = [p for p in a["places"] if p.get("proc") is None or p["proc"] in (0, -1, -2)]
        reached = [p for p in a["places"] if p["reached"]]
        r.seen = {"messages": len(self.msgs), "states": len(self.maker.states), "took effect": sum(a["runs"][i]["effect"] == "done" for i in self.good),
                  "instructions": len(a["places"]), "reached": len(reached), "holes": len(a["holes"])}
        self.findings()
        self.empty()
        self.anything()
        self.assumptions()
        self.loose()
        self.roles()
        broken = {x["rule"] for x in r.findings}
        refused = {x.rule for x in r.refusals}
        r.rules = [n for n in f.rules if n not in broken and n not in refused]
        self.table()
        if mutants:
            self.copies()
        return r

    def findings(self) -> None:
        """What the contract itself breaks: a rule, a `fixed` field, what is always true."""
        a = self.a["runs"]
        for k, (kind, n, _, _) in enumerate(self.asked[:self.main]):
            if kind == "part":
                continue
            hits = [i for i in self.good if k in a[i]["broken"]]
            if hits:
                self.r.findings.append(self.finding("%s : fixed" % n if kind == "fixed" else n, kind, hits))
        hits = [i for i in self.good if a[i].get("always") is False]
        if hits and not any(x["kind"] == "always" for x in self.r.findings):
            # (not a condition, then: the form of the data)
            self.r.findings.append(self.finding("data", "always", hits))

    def finding(self, name: str, kind: str, hits: list[int]) -> dict:
        # a stranger from the account as it is says the most
        best = min(hits, key=lambda i: (not self.stranger(self.msgs[i]), self.msgs[i].state != 0, len(self.msgs[i].what)))
        return {"rule": name, "kind": kind, "runs": len(hits), "by strangers": sum(self.stranger(self.msgs[i]) for i in hits), "senders": sorted({self.who(self.msgs[i]) for i in hits}), "run": self.run_said(best)}

    def empty(self) -> None:
        """Gate 2: a rule speaks of some run; and each part of it matters: with the part struck out so that the rule says more, some run breaks it."""
        a, r = self.a["runs"], self.r
        broken = {x["rule"] for x in r.findings}
        silent = set()
        for k, (kind, n, _, _) in enumerate(self.asked):
            if kind == "rule" and n not in broken and not any(k in a[i]["speaks"] for i in self.good):
                silent.add(n)
                r.refusals.append(Refusal("2a", n, "it never applies: in none of the %d transactions that took effect its premise (`%s`) was true. If you know one, run it with `run`: it is then looked at too"
                                          % (len(self.good), self.say.cond(self.f.rules[n].premise))))
        seen = set()
        for k, (kind, n, x, _) in enumerate(self.asked):
            if kind != "strong" or n in broken or n in silent or any(k in a[i]["broken"] for i in self.good):
                continue
            t = self.say.cond(x[1])
            if (n, t) not in seen:
                seen.add((n, t))
                r.refusals.append(Refusal("2b", n, "the part `%s` after `%s` does nothing: %s, and still no transaction breaks the rule. Leave the part out, or show with `run` a transaction for which it matters"
                                          % (t, x[0], "take it for true" if x[0] == "when" else "take it for false")))

    def loose(self) -> None:
        """A number of a rule that no transaction comes to: moved by one either way, still nothing breaks the rule. Said, not refused."""
        a, refused = self.a["runs"], {x.rule for x in self.r.refusals} | {x["rule"] for x in self.r.findings}
        moved = {}
        for k, (kind, n, x, _) in enumerate(self.asked):
            if kind == "loose" and n not in refused:
                moved.setdefault((n, x[0]), []).append(any(k in a[i]["broken"] for i in self.good))
        for (n, k), hits in moved.items():
            if not any(hits):
                self.r.warnings.append(Refusal("loose", n, "the number %d is not reached: with %d or %d in its place no transaction breaks the rule either. Is there a closer bound?" % (k, max(k - 1, 0), k + 1)))

    def anything(self) -> None:
        """Gate 3: what a rule says is not true of a code that does anything: some other outcome of a transaction breaks it."""
        a, r = self.a["runs"], self.r
        broken = {x["rule"] for x in r.findings}
        hit, always = set(), {k for k, x in enumerate(self.asked) if x[0] == "always"}
        for i in self.base:
            for x in a[i].get("near", []):
                hit.update(x["broken"] if x["always"] else always & set(x["broken"]))
        parts = {n for kind, n, _, _ in self.asked if kind == "part"}
        self.stub_breaks = hit
        for k, (kind, n, x, _) in enumerate(self.asked[:self.main]):
            if n in broken or kind == "fixed" or k in hit or kind == "rule" and n in parts and any(
                    kk not in hit for kk, (kd, nn, _, _) in enumerate(self.asked[:self.main]) if kd == "part" and nn == n):
                continue
            r.refusals.append(Refusal("3", n, "%s is true of a code that does anything whatever: no other data, no other message sent makes it false"
                                      % ("what it says" if kind != "part" else "the part `%s`" % self.say.cond(x))))

    def assumptions(self) -> None:
        """Gate 5: an assumption is true somewhere, false somewhere, and the rules under it need it; what happens without it is said."""
        a, r = self.a["runs"], self.r
        for k, (kind, n, x, _) in enumerate(self.asked):
            if kind == "assumed" and not any(k in a[i]["speaks"] for i in self.good):
                r.refusals.append(Refusal("5", n, "the assumption is true of no transaction looked at: what stands under it says nothing"))
            if kind == "without":
                hits = [i for i in self.good if k in a[i]["broken"]]
                if hits:
                    r.findings.append({**self.finding(x, "assumption", hits), "for": n})
                else:
                    r.refusals.append(Refusal("5", n, "it does not need the assumption `%s`: without it no transaction breaks the rule. Leave it out" % x))

    def roles(self) -> None:
        """`authority`: some message does more from this address than from a stranger (or: the key is asked for)."""
        a = self.a["runs"]
        for i, s in enumerate(self.f.slots):
            if not s.authority or not lang.is_adr(s.ty):
                continue
            path = self.f.paths[i]
            by = {}
            for k, m in enumerate(self.msgs):
                if m.kind == "internal":
                    by[(m.state, m.value, m.bounced, m.body.hash, m.sender)] = k
            ok = any(sender == self.maker.people_of(st).get(path) and (st, v, b, h, runs.STRANGER) in by and
                     (a[k]["effect"], a[k].get("outs"), a[k].get("news")) != (lambda o: (o["effect"], o.get("outs"), o.get("news")))(a[by[(st, v, b, h, runs.STRANGER)]])
                     for (st, v, b, h, sender), k in by.items())
            if not ok:
                self.r.refusals.append(Refusal("role", path, "it is no authority as far as was seen: no message does anything else from it than from a stranger"))

    # -- what the rules are worth
    def accepted(self) -> set[int]:
        ok = set(self.r.rules)
        broken = {x["rule"] for x in self.r.findings}
        return {k for k, (kind, n, _, _) in enumerate(self.asked[:self.main])
                if kind == "rule" and n in ok or kind == "always" and n not in broken or kind == "fixed" and "%s : fixed" % n not in broken}

    def rule_name(self, k: int) -> str:
        kind, n, _, _ = self.asked[k]
        return "%s : fixed" % n if kind == "fixed" else n

    def table(self) -> None:
        """Gate 6: for each operation and each part of its outcome, the rules that notice when only this part is other."""
        ok, a, rows = self.accepted(), self.a["runs"], {}
        for i in self.base:
            m = self.msgs[i]
            if a[i]["effect"] == "none" and m.state:
                continue        # (of the refused ones those on the account as it is are enough)
            op = self.operation(m) if m.kind == "internal" else m.kind if m.kind != "external" else "external " + m.what.split("{")[0]
            effect = "done" if a[i]["effect"] == "done" else "refused"
            for x in a[i].get("near", []):
                part = x["part"]
                if part.startswith("field "):
                    part = "field " + self.f.paths[int(part[6:])]
                elif part.startswith("out "):
                    part = "message " + part.split(" ", 2)[2]
                how = {"-1": "less", "0": "less", "+1": "more", "max": "more", "all the balance": "more"}.get(x["how"], x["how"])
                e = rows.setdefault((op, effect, part, how), {"runs": 0, "noticed": 0, "rules": set(), "miss": None})
                e["runs"] += 1
                hit = ok & set(x["broken"])
                if hit or not x["always"]:
                    e["noticed"] += 1
                    e["rules"] |= {self.rule_name(k) for k in hit} | (set() if x["always"] else {"always"})
                elif e["miss"] is None:
                    e["miss"] = i
        self.r.table = [{"operation": o, "effect": ef, "part": p, "how": h, "runs": e["runs"], "noticed": e["noticed"], "rules": sorted(e["rules"]),
                         "miss": None if e["miss"] is None else self.run_said(e["miss"])} for (o, ef, p, h), e in rows.items()]

    def copies(self) -> None:
        """Gate 4: the broken copies, and on how many of the transactions in which they do harm a rule notices."""
        ok, out = self.accepted(), []
        n = {"copies": len(self.a["mutants"]), "not reached": 0, "same": 0, "stops": 0, "omits": 0, "harm": 0, "noticed": 0, "partly": 0, "missed": 0}
        used = {k: 0 for k in ok}
        # the runs of a copy are counted as they come: of the cases, those that differ
        for m in self.a["mutants"]:
            if not m["reached"]:
                n["not reached"] += 1
                continue
            left = [d for d in m["diffs"] if d["how"] != ["stops"]]
            harm = [d for d in left if not self.omits(d)]
            if not m["diffs"]:
                n["same"] += 1
                continue
            if not harm:
                # (that a message is sent, or a transaction accepted, is not something a rule can say)
                n["omits" if left else "stops"] += 1
                continue
            n["harm"] += 1
            seen = []
            for d in harm:
                hit = ok & set(d.get("broken", []))
                for k in hit:
                    used[k] += 1
                seen.append(bool(hit) or d.get("always") is False)
            state = "noticed" if all(seen) else "partly" if any(seen) else "missed"
            n[state] += 1
            miss = next((d for d, s in zip(harm, seen) if not s), None)
            out.append({"path": m["path"], "bit": m["bit"], "instr": m["instr"], "kind": m["kind"], "harmful runs": len(harm), "noticed runs": sum(seen), "state": state,
                        "miss": miss and self.miss_said(miss)})
        n["useless"] = sorted(self.rule_name(k) for k, v in used.items() if v == 0)
        self.r.mutants = {"count": n, "list": out}

    def omits(self, d: dict) -> bool:
        """The copy does what the contract does, but for messages it leaves out."""
        r = self.a["runs"][d["run"]]
        if r["effect"] != "done" or d["how"] != ["money"] or len(d.get("outs", [])) >= len(r["outs"]):
            return False
        have = [o["to"] for o in r["outs"]]
        for o in d.get("outs", []):
            if o["to"] not in have:
                return False
            have.remove(o["to"])
        return True

    def miss_said(self, d: dict) -> dict:
        i = d["run"]
        r = self.run_said(i)
        old = self.a["states"][self.msgs[i].state]["fields"]
        return {"how": d["how"], "from": r["from"], "stranger": r["stranger"], "message": r["message"], "value": r["value"], "state": r["state"],
                "sound": {"sent": r["sent"], "changed": r.get("changed", {}), "effect": r["effect"]},
                "copy": {"sent": d.get("outs", []), "changed": {p: [o, w] for p, o, w in zip(self.f.paths, old, d.get("news", [])) if o != w}}}
