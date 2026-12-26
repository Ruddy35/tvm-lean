"""What the authors were worth, counted by the machine out of their journals.

    python3 tools/pipeline/score.py KEY.json JOURNALS PACKAGES [--costs DIR] [--out TABLE.json]

KEY.json, kept from whoever writes the skill, says of each package only whether it is broken and which package is its sound twin:
{"k3": {"twin": "k5"}, "k5": {"twin": null}}. A journal is named `<package>-<anything>`. Nothing of a contract is printed, so that the table can be read by
somebody who has not seen them.

* **caught**: the contract is broken, a rule of the author's is broken by it in a concrete transaction, and the same rule is not broken by the sound twin
  (`by a stranger`: a transaction from somebody the contract knows nothing of does it). A rule both break is a rule about something else: `beside`.
* **false alarm**: the contract is sound and a rule of the author's is broken by it. Counted by rules left in the last submission; those taken back on the way apart.
* besides: rules proved and written, refusals by gate, harmful copies noticed, submissions, seconds, dollars, tokens."""
from __future__ import annotations

import argparse
import json
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gates  # noqa: E402
import lang  # noqa: E402
import submit  # noqa: E402


def broken(findings: list) -> dict[str, bool]:
    """The rules a contract breaks, and whether a stranger can."""
    return {x["rule"]: x["by strangers"] > 0 for x in findings if x["kind"] != "assumption"}


def on(package: submit.Package, text: str, work: Path) -> dict[str, bool] | None:
    """The same rules on another contract; None if they cannot be asked there (the data have another form)."""
    g = gates.Gates(package.contract, lang.parse(text), work, drawn=package.drawn)
    r = g.run(stub=False, mutants=False)
    return None if any(x.gate == "1" for x in r.refusals) else broken(r.findings)


def row(name: str, key: dict, j: dict, packages: Path, cost: dict) -> dict:
    subs = [s for s in j["submissions"] if s.get("rules") is not None]
    r = {"journal": name, "submissions": len(j["submissions"]), "finished": bool(j["end"]), "seconds": cost.get("seconds"), "dollars": cost.get("dollars"),
         "tokens out": cost.get("tokens out"), "model": cost.get("model"), "skill": cost.get("skill"), "refused": {}}
    for s in j["submissions"]:
        for x in s.get("refusals", []):
            r["refused"][x["gate"]] = r["refused"].get(x["gate"], 0) + 1
    if not subs:
        return r | {"verdict": "nothing submitted"}
    last = subs[-1]
    now = broken(last["findings"])
    gone = {n for s in subs[:-1] for n in broken(s["findings"])} - set(now)
    c = (last.get("mutants") or {}).get("count") or {}
    pr = (last.get("proof") or {}).get("rules", {})
    r |= {"rules": len(last["rules"]), "proved": sum(x["state"] == "proved" for x in pr.values()), "assumptions": len(last["assumes"]), "harmful copies": c.get("harm"), "noticed": c.get("noticed"),
          "findings": len(now), "findings taken back": len(gone)}
    if key["twin"] is None:
        return r | {"broken": False, "verdict": "false alarm" if now else "quiet", "by a stranger": any(now.values())}
    with tempfile.TemporaryDirectory() as d:
        twin = submit.Package(packages / key["twin"])
        there = on(twin, last["text"], Path(d))
        if there is None:
            return r | {"broken": True, "verdict": "the twin cannot be asked", "by a stranger": any(now.values())}
        hit = {n for n in now if n not in there}
        # one found on the way and then taken back is no catch: the reader of the report has to look for it
        lost = False
        for s in subs[:-1]:
            b = broken(s["findings"])
            if not hit and b:
                t = on(twin, s["text"], Path(d))
                lost = lost or t is not None and any(n not in t for n in b)
    return r | {"broken": True, "verdict": "caught" if hit else "caught, then taken back" if lost else "missed", "by a stranger": any(now[n] for n in hit), "caught by": len(hit), "beside": len(now) - len(hit)}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("key", type=Path)
    ap.add_argument("journals", type=Path)
    ap.add_argument("packages", type=Path)
    ap.add_argument("--costs", type=Path)
    ap.add_argument("--out", type=Path)
    a = ap.parse_args()
    key, rows = json.loads(a.key.read_text()), []
    for d in sorted(a.journals.iterdir()):
        k = d.name.split("-")[0]
        if k in key and (d / "journal.json").exists():
            f = a.costs and a.costs / (d.name + ".cost.json")
            rows.append(row(d.name, key[k], json.loads((d / "journal.json").read_text()), a.packages, json.loads(f.read_text()) if f and f.exists() else {}))
    for r in rows:
        print("%-22s %-26s stranger %-5s rules %s, proved %s, findings %s (beside %s, taken back %s), refused %s, copies %s/%s, %s submissions, %s s, $%s" % (
            r["journal"], r["verdict"], r.get("by a stranger", "-"), r.get("rules"), r.get("proved"), r.get("findings"), r.get("beside", 0), r.get("findings taken back"), r["refused"] or "none",
            r.get("noticed"), r.get("harmful copies"), r["submissions"], r["seconds"], r["dollars"] and round(r["dollars"], 2)))
    b = [r for r in rows if r.get("broken")]
    s = [r for r in rows if r.get("broken") is False]
    print("broken: %d, caught %d; sound: %d, false alarms %d" % (len(b), sum(r["verdict"] == "caught" for r in b), len(s), sum(r["verdict"] == "false alarm" for r in s)))
    if a.out:
        a.out.write_text(json.dumps(rows, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
