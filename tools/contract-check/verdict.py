"""The verdict of a contract-check, for programs: what `contract_check.py` found, as one JSON object.

`contract_check.py` writes it to `<out>.json` beside the checker's log (or to `--verdict FILE`) whatever the outcome, and
exits with the status of the verdict:

* `PROVED` (0): every theorem asked for is in the compiled module, on the standard axioms;
* `NOT PROVED` (1): a path of the code was followed to its end and the invariant (a rule) was not shown there: the place
  to look. No proof that the invariant fails: the closers may be too weak;
* `STOPPED` (3): no such path, but some path was not followed to its end, or the check itself ended before its verdict;
  nothing is said of the invariant. `cause` says why;
* `ERROR` (2): the question is wrong (usage, an `Inv.lean` that does not compile, a code that is no BOC).

The fields:

* `format`: 1; `verdict`; `cause`: null, or `{"kind", "text"}`: `kind` is one of `CAUSES`, `text` a sentence for people;
* `name`: the namespace of the module; `code`: the representation hash of the code (hex); `seconds`;
* `only`: the kinds of transaction checked with `--only`, null for all of them; `theorems`: the names proved;
* `data`: null (no `--data`), or whether the account's data is proved to satisfy the invariant (`false`: the theorem says
  nothing of this account, and the exit status is 1 even if it is `PROVED`);
* `assumed`: what the theorems assume beyond the model, each a sentence for people: empty, or with `--as-library` what
  the libraries of every transaction have under the hash of the code, and its global version. Whoever shows the verdict shows these beside it;
* `paths`: every path not proved, each with
  `run` (`runs_intAll`, ..., or `runs_int` with `--by-version`), `transaction` (that kind of transaction in words), `end` (one of `ENDS`), `text`;
  `place` in words and, taken apart, `cell` (the path of references from the code: `code.refs[0]!.refs[1]!`), `bit`,
  `instr` (null where the place is not known); `exit_code` (null for a path not at its end); `condition` (the hypotheses of the path, each
  `name : statement`), `goal` (what is left to prove).
"""

from __future__ import annotations

import re

STATUS = {"PROVED": 0, "NOT PROVED": 1, "ERROR": 2, "STOPPED": 3}

# why a path, or the whole check, ended before its verdict
CAUSES = {
    "step-budget": "a step of the run took more than its budget (--step-heartbeats)",
    "max-steps": "the runs took more steps than --max-steps",
    "timeout": "the time of the check was over (--timeout)",
    "no-rule": "no rule takes the next step of a path",
    "memory": "the checker ran out of memory",
    "checker": "the checker failed on the module (its last output is the text)",
    "inv": "the module does not compile outside the runs: an error in the Inv file (ERROR)",
    "usage": "the arguments, the directives of the Inv file or the code cannot be used (ERROR)",
    "verify": "the compiled module does not have the theorem asked for, on the standard axioms (NOT PROVED)",
}

# how a path not proved ended, and what its report begins with (TvmLean/Proofs/Check/Tactic.lean: `stoppedByBudget`,
# `stoppedNoRule`, `notShown`; `cutGoal`)
ENDS = {
    "budget": "stopped by a budget: ",
    "no-rule": "stopped, no rule takes the next step ",
    "invariant": "the invariant is not shown at the end of this path: ",
    "joined": "meets an earlier path that is not proved",
    "other": "",
}

HEAD = re.compile(r"^== (?P<run>\w+)(?: \((?P<desc>[^\n]*?)\))? \[line \d+\]")
PLACE = re.compile(r"^cell (?P<cell>\S+), bit (?P<bit>\d+): (?P<instr>.*)$")


def end_of(text: str) -> str:
    return next(k for k, p in ENDS.items() if text.startswith(p))


def paths_of(report: str) -> list[dict]:
    """The paths not proved of a report (`report` of contract_check.py)."""
    out: list[dict] = []
    run = desc = None
    cur: dict | None = None
    part = ""
    for line in report.splitlines():
        if m := HEAD.match(line):
            run, desc, cur = m["run"], m["desc"], None
        elif line.startswith("  path: "):
            text = line[8:]
            cur = {"run": run, "transaction": desc, "end": end_of(text), "text": text, "place": None, "cell": None,
                   "bit": None, "instr": None, "exit_code": None, "condition": [], "goal": []}
            out.append(cur)
            part = ""
        elif cur is None:
            continue
        elif line.startswith("    last step at: "):
            place = re.sub(r" \(the run is there\)$", "", line[len("    last step at: "):])
            if place != "(unknown)":
                cur["place"] = place
            if m := PLACE.match(place.split("; the step left:")[0]):
                cur["cell"], cur["bit"], cur["instr"] = m["cell"], int(m["bit"]), m["instr"]
        elif line.startswith("    exit code: "):
            code = line[len("    exit code: "):].strip()
            cur["exit_code"] = None if code == "-" else code
        elif line == "    path condition:":
            part = "condition"
        elif line == "    goal left:":
            part = "goal"
        elif part:
            # a hypothesis or a goal begins at column 6, its further lines are indented deeper
            if line.startswith("      ") and not line.startswith("       "):
                cur[part].append(line[6:].removeprefix("⊢ "))
            elif line.strip() and cur[part]:
                cur[part][-1] += "\n" + line.strip()
    return out


def cause_of_path(p: dict) -> dict:
    """Why the path `p` was not followed to its end."""
    if p["end"] == "budget":
        t = p["text"]
        kind = ("timeout" if "the time of the check" in t else "max-steps" if "steps of the run used up" in t
                else "step-budget")
    else:
        kind = "no-rule"
    return {"kind": kind, "text": f"{CAUSES[kind]}: {p['place'] or 'at a place not known'} ({p['run']})"}


def tool_failed(v: dict | None, printed: str) -> str | None:
    """Why a check looked at no path of the code, if that is the tool's own fault: a question that is wrong, a checker that died, an engine that failed at every run before its
    first step. `v`: what it wrote as its verdict (none: it wrote none), `printed`: its output."""
    last = next((l.strip() for l in reversed(printed.splitlines()) if l.strip()), "no output")
    if v is None:
        return last
    if v["verdict"] == "ERROR":
        return v["cause"]["text"]
    if v["verdict"] != "STOPPED":
        return None
    if not v["paths"]:
        return v["cause"]["text"] if v["cause"]["kind"] in ("checker", "memory") else None
    own = [p for p in v["paths"] if p["place"] is None and "(the engine: " in p["text"]]
    return own[0]["text"] if len(own) == len(v["paths"]) else None


def verdict(ok: bool, report: str, killed: bool = False) -> dict:
    """The fields `verdict`, `cause` and `paths` of a check that went well (`ok`) or left the report `report`."""
    if ok:
        return {"verdict": "PROVED", "cause": None, "paths": []}
    if re.search(r"^== line \d+ \[line", report, re.M):
        return {"verdict": "ERROR", "cause": {"kind": "inv", "text": report.strip()[:4000]}, "paths": []}
    paths = paths_of(report)
    if any(p["end"] == "invariant" for p in paths):
        return {"verdict": "NOT PROVED", "cause": None, "paths": paths}
    stopped = [p for p in paths if p["end"] in ("budget", "no-rule")]
    if stopped:
        # the cause to act on first: an instruction no rule takes, a step too long, then the bounds of the whole
        order = ["no-rule", "step-budget", "max-steps", "timeout"]
        cause = min((cause_of_path(p) for p in stopped), key=lambda c: order.index(c["kind"]))
    elif killed or "stopped after" in report:
        cause = {"kind": "timeout", "text": report.strip()[-2000:]}
    elif re.search(r"out of memory|std::bad_alloc|memory exhausted|Killed", report):
        cause = {"kind": "memory", "text": report.strip()[-2000:]}
    else:
        cause = {"kind": "checker", "text": report.strip()[-2000:]}
    return {"verdict": "STOPPED", "cause": cause, "paths": paths}
