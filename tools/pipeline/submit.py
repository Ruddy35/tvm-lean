"""One submission of the author: the text recorded, the gates, the proof, the answer in words. The journal is the tool's: the author neither sees nor
changes it, and what was withdrawn or weakened stays in it."""
from __future__ import annotations

import hashlib
import json
import re
import time
from dataclasses import asdict
from pathlib import Path

import gates
import lang
import prove
import runs
import say
import version

TON = runs.TON


def amount(n: int) -> str:
    return "%d (%g TON)" % (n, n / TON) if n >= TON // 1000 else str(n)


class Package:
    """What is given of a contract: code.boc, data.boc, contract.json, and what the tool found before the author began (prepare.py)."""

    def __init__(self, d: Path):
        self.dir = d
        self.meta = json.loads((d / "contract.json").read_text())
        self.contract = gates.Contract(gates.boc(str(d / "code.boc")), gates.boc(str(d / "data.boc")), self.meta["balance"], self.meta["address"], self.meta["now"], self.meta["gv"])
        m = d / "map.json"
        self.drawn = runs.of_map(json.loads(m.read_text())) if m.exists() else []


def said_run(r: dict) -> list[str]:
    """A run in words."""
    out = ["a message from %s, %s nanoTON, %s%s (state: %s)" % (r["from"], amount(r["value"]), r["message"], ", bounced" if r.get("bounced") and "bounced" not in r["message"] else "", r["state"])]
    if r["effect"] != "done":
        out.append(("its actions fail" if r["effect"] == "committed" else "the contract refuses it") + " (exit code %s): nothing changes, nothing is sent" % r["exit"])
    for o in r["sent"]:
        out.append("it sends %s nanoTON to %s%s%s" % (amount(o["value"]), o["to"], ", with the operation 0x" + o["op"] if o["op"] else "", ", bouncing" if o["bounce"] else ""))
    for p, (a, b) in r.get("changed", {}).items():
        out.append("`%s` becomes %s (it was %s)" % (p, b, a))
    if r["effect"] == "done" and not r["sent"] and not r.get("changed"):
        out.append("it is accepted; nothing is sent, no described field changes")
    return out


class Journal:
    def __init__(self, d: Path, package: Package, limit=12, proofs=8, proof_time=900):
        self.dir, self.p, self.limit, self.proofs, self.proof_time = d, package, limit, proofs, proof_time
        d.mkdir(parents=True, exist_ok=True)
        self.file = d / "journal.json"
        self.log = json.loads(self.file.read_text()) if self.file.exists() else {"submissions": [], "runs": [], "read": {}, "end": None, "version": version.versions()}
        self.given = [(runs.of_boc(bytes.fromhex(x["data"])), x["balance"], runs.Msg(**{**x["message"], "body": runs.of_boc(bytes.fromhex(x["message"]["body"]))})) for x in self.log["runs"]]

    def save(self) -> None:
        tmp = self.file.with_suffix(".tmp")
        tmp.write_text(json.dumps(self.log, ensure_ascii=False, indent=1))
        tmp.replace(self.file)

    def add_run(self, data: runs.Cell, balance: int, m: runs.Msg) -> None:
        self.given.append((data, balance, m))
        self.log["runs"].append({"data": data.boc().hex(), "balance": balance, "message": {**m.__dict__, "body": m.body.boc().hex()}})
        self.save()

    def last(self) -> dict | None:
        """The last submission that was read: what the report is about."""
        return next((s for s in reversed(self.log["submissions"]) if s.get("rules") is not None), None)

    def broken(self) -> dict[str, list[dict]]:
        """Every rule the contract ever broke, by name, whatever became of it: the submission, the text it had, the finding."""
        out: dict[str, list[dict]] = {}
        for s in self.log["submissions"]:
            for x in s.get("findings") or []:
                if x["kind"] != "assumption":
                    out.setdefault(x["rule"], []).append({"n": s["n"], "text": s["said"].get(x["rule"], ""), "finding": x})
        return out

    def submit(self, text: str) -> str:
        n = len(self.log["submissions"]) + 1
        if n > self.limit:
            return "No submission is left (%d were allowed). Call `finish`." % self.limit
        t0 = time.time()
        d = self.dir / ("%02d" % n)
        d.mkdir(exist_ok=True)
        (d / "rules.txt").write_text(text)
        entry = {"n": n, "at": int(t0), "sha256": hashlib.sha256(text.encode()).hexdigest(), "text": text, "rules": None}
        self.log["submissions"].append(entry)
        self.save()
        try:
            f = lang.parse(text)
        except lang.Bad as e:
            entry["refusals"] = [{"gate": "0", "rule": "", "text": str(e), "witness": None}]
            self.save()
            return "Submission %d of %d: gate 0, the text cannot be read.\n%s\nNothing was checked." % (n, self.limit, e)
        g = gates.Gates(self.p.contract, f, d, given=self.given, drawn=self.p.drawn)
        r = g.run()
        entry |= {"refusals": [asdict(x) for x in r.refusals], "warnings": [asdict(x) for x in r.warnings], "findings": r.findings, "passed": r.rules, "seen": r.seen, "mutants": r.mutants, "table": r.table,
                  "said": {k: say.Say(f).rule(v) for k, v in f.rules.items()} | {k: say.Say(f).cond(v[0]) for k, v in f.always.items()},
                  "notes": {k: v.note for k, v in f.rules.items() if v.note}, "under": {k: v.under for k, v in f.rules.items() if v.under},
                  "assumes": {k: {"cond": say.Say(f).cond(v[0]), "because": v[1]} for k, v in f.assumes.items()}, "gaps": f.gaps, "always": list(f.always),
                  "fields": [{"path": p, "type": s.ty, "fixed": s.fixed, "authority": s.authority} for p, s in zip(f.paths, f.slots)], "exact": all(p["exact"] for p in f.shape),
                  "messages": {k: m.op for k, m in f.messages.items()}, "compared": runs.compared(g.places), "rules": list(f.rules)}
        self.save()
        ok = r.rules and not any(x.gate == "1" for x in r.refusals)
        if ok and self.log.get("proofs", 0) < self.proofs:
            self.log["proofs"] = self.log.get("proofs", 0) + 1
            self.prove(entry, f, d)
        entry["seconds"] = round(time.time() - t0)
        self.save()
        return self.answer(entry, g)

    def prove(self, entry: dict, f: lang.File, d: Path) -> None:
        """What passed the gates is proved; what the contract breaks is not taken for granted there."""
        broken = {x["rule"]: x["kind"] for x in entry["findings"]}
        loose = {i for i, p in enumerate(f.paths) if "%s : fixed" % p in broken}
        for a in [a for a in f.always if broken.get(a) == "always"]:
            f.always.pop(a)
        entry["proof"] = prove.prove(f, entry["passed"], loose, self.p.dir / "code.boc", self.p.dir / "data.boc", d, "Rules", self.proof_time)
        entry["loose"] = [f.paths[i] for i in loose]

    def answer(self, e: dict, g: gates.Gates) -> str:
        """What the author reads."""
        out = ["Submission %d of %d. %d transactions looked at in %d states, %d took effect; %d of %d instructions of the code reached." % (
            e["n"], self.limit, e["seen"].get("messages", 0), e["seen"].get("states", 0), e["seen"].get("took effect", 0), e["seen"].get("reached", 0), e["seen"].get("instructions", 0))]
        if e["findings"]:
            out.append("\nBROKEN BY THE CONTRACT ITSELF (a finding, or the rule is not what the contract is meant to do; it stays in the report either way):")
            for x in e["findings"]:
                if x["kind"] == "assumption":
                    out.append("- without the assumption `%s` the rule `%s` is broken:" % (x["rule"], x["for"]))
                else:
                    out.append("- `%s`: %d transactions break it, %d of them from somebody the contract knows nothing of. One:" % (x["rule"], x["runs"], x["by strangers"]))
                out += ["    " + l for l in said_run(x["run"])]
        if e["refusals"]:
            out.append("\nREFUSED:")
            out += ["- gate %s, `%s`: %s" % (x["gate"], x["rule"], x["text"]) for x in e["refusals"]]
        if e.get("warnings"):
            out.append("\nSAYS LESS THAN IT COULD:")
            out += ["- `%s`: %s" % (x["rule"], x["text"]) for x in e["warnings"]]
        if e.get("proof"):
            out.append("\nPROOF (%d s; at most %d, whatever is submitted):" % (e["proof"]["seconds"], prove.most(self.proof_time)))
            for n, x in e["proof"]["rules"].items():
                out.append("- `%s`: %s%s" % (n, x["state"], ". " + x["why"][:700] if x["why"] else " for every transaction of the account"))
            if e["proof"]["form"]["state"] != "proved":
                out.append("- the form of the data: %s. %s" % (e["proof"]["form"]["state"], e["proof"]["form"]["why"][:700]))
        elif e["passed"]:
            out.append("\nNot proved: " + ("no proof is left" if not any(x["gate"] == "1" for x in e["refusals"]) else "gate 1 comes first"))
        m = e.get("mutants")
        if m:
            c = m["count"]
            out.append("\nBROKEN COPIES of the code: %d made; %d do harm on some transaction: your rules notice %d always, %d sometimes, %d never. (Not counted: %d only refuse more, %d only leave a message out, %d behave the same, %d were not reached by any transaction.)" % (
                c["copies"], c["harm"], c["noticed"], c["partly"], c["missed"], c["stops"], c["omits"], c["same"], c["not reached"]))
            for x in sorted(m["list"], key=lambda x: (x["state"] != "missed", not (x["miss"] or {}).get("stranger"), "data" == (x["miss"] or {}).get("how")))[:8]:
                if x["state"] != "noticed":
                    k = x["miss"]
                    out.append("- %s at %s:%d `%s`: noticed on %d of %d. Not on: from %s, %s, %s nanoTON; the copy sends %s, changes %s; the contract sends %s, changes %s" % (
                        x["kind"], "/".join(map(str, x["path"])) or "root", x["bit"], x["instr"], x["noticed runs"], x["harmful runs"], k["from"], k["message"], amount(k["value"]),
                        said_sent(k["copy"]["sent"]), said_changed(k["copy"]["changed"]), said_sent(k["sound"]["sent"]), said_changed(k["sound"]["changed"])))
        # (a checked module says that the code never changes, whatever the rules)
        parts = {"sent", "message to", "message value"} | ({"code"} if (e.get("proof") or {}).get("form", {}).get("state") != "proved" else set())
        free = [x for x in e["table"] if x["noticed"] < x["runs"] and (x["part"] in parts or x["part"].startswith("field "))]
        if free:
            out.append("\nNOBODY'S RULE SAYS (if only this were otherwise after the transaction, no rule would notice):")
            by: dict = {}
            for x in free:
                k = by.setdefault((x["part"], x["how"]), {})
                k.setdefault(x["effect"], []).append("%s %d/%d" % (x["operation"], x["runs"] - x["noticed"], x["runs"]))
            for (part, how), k in list(by.items())[:20]:
                out.append("- %s, %s: " % (part, how) + "; ".join("%s %s" % ("where the contract acts," if ef == "done" else "where it refuses,", ", ".join(ops[:6]) + (" and %d more" % (len(ops) - 6) if len(ops) > 6 else "")) for ef, ops in k.items()))
        away = [p for p in g.a["places"] if not p["reached"]] if hasattr(g, "a") else []
        if away:
            out.append("\nNOT REACHED by any transaction: " + ", ".join("%s:%d %s" % ("/".join(map(str, p["path"])) or "root", p["bit"], p["instr"]) for p in away[:12]) + (" and %d more" % (len(away) - 12) if len(away) > 12 else "")
                       + ". A message that gets there, shown with `run`, is looked at too.")
        known = {m.op for m in g.f.messages.values()}
        ops = [n for n in runs.compared(g.places) if n not in known]
        if ops:
            out.append("\nThe code compares with these numbers, and no message is described for them: " + ", ".join("0x%08x" % n for n in ops[:12]))
        return "\n".join(out)


def short(a: object) -> str:
    return str(a)[:14] + ("..." if len(str(a)) > 14 and ":" in str(a) else str(a)[14:])


def said_sent(outs: list, l=0) -> str:
    return ("nothing", "ничего")[l] if not outs else ", ".join("%s %s %s" % (amount(o["value"]), ("to", "→")[l], short(o["to"])) for o in outs[:3])


def said_changed(ch: dict, l=0) -> str:
    return ("nothing", "ничего")[l] if not ch else ", ".join(("`%s` from %s to %s", "`%s` с %s на %s")[l] % (k, short(a), short(b)) for k, (a, b) in list(ch.items())[:3])


def main() -> int:
    """`submit.py PACKAGE JOURNAL`: the proof of the last submission again (with a newer tool); nothing else of the journal changes."""
    import sys
    p, d = (Path(x).resolve() for x in sys.argv[1:3])
    j = Journal(d, Package(p))
    e = j.last()
    j.prove(e, lang.parse(e["text"]), d / ("%02d" % e["n"]))
    e["proved again"] = int(time.time())
    j.save()
    print(json.dumps({k: v["state"] for k, v in e["proof"]["rules"].items()}), e["proof"]["form"]["state"], e["proof"]["seconds"], "s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
