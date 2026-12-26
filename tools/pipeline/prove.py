"""The rules that passed the gates, proved: the Lean text written (emit.py), `contract-check` run on it with the data of the account, then the module
that ties what was proved to the meaning of the rules. A rule not shown is left out and the others proved again: each has an answer of its own."""
from __future__ import annotations

import json
import os
import re
import shutil
import signal
import subprocess
import time
from pathlib import Path

import emit
import lang

ROOT = Path(__file__).resolve().parent.parent.parent
CHECK = ROOT / "tools" / "contract-check" / "contract-check"
RULE_SECONDS = 25          # one rule at the end of one path: what is shown at all is shown in a few
GRACE = 30                 # what a check may still take after its time, to report and end
MEANING = 120              # the module of the meaning
SPARE = 60                 # under this no other round is begun


def most(timeout: int) -> int:
    """The seconds the proofs of one submission take at most, whatever the rules are: what the author is told."""
    return timeout + 2 * GRACE + MEANING


def bounded(cmd: list, limit: float, **k) -> int | None:
    """Runs a command in a session of its own, the whole session killed after `limit` seconds: its exit status, or None."""
    p = subprocess.Popen(cmd, start_new_session=True, **k)
    try:
        return p.wait(limit)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.wait()
        return None
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def lean_path() -> str:
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
    return subprocess.run([lake, "env", "printenv", "LEAN_PATH"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()


def meaning(f: lang.File, E: emit.Emit, rules: list[str], work: Path, name: str) -> str | None:
    """The module with the meaning of the rules, beside the one checked: what is wrong with it, or None."""
    ns = "TvmLean.Contracts.Checked." + name
    want = ["always_link"] + (["meaning"] if rules else [])
    src = work / "Meaning.lean"
    src.write_text(E.meaning_text(name, rules) + "".join("\n#print axioms %s.%s" % (ns, t) for t in want) + "\n")
    env = dict(os.environ, LEAN_PATH=lean_path() + ":" + str(work))
    r = subprocess.run(["timeout", str(MEANING), shutil.which("lean") or str(Path.home() / ".elan" / "bin" / "lean"), "--root=" + str(work), "-o", str(work / "Meaning.olean"), str(src)], cwd=ROOT, env=env, capture_output=True, text=True)
    out = r.stdout + r.stderr
    (work / "Meaning.log").write_text(out)
    if r.returncode or "sorry" in out:
        return out[:1500]
    said = {m[1]: {a.strip() for a in m[2].split(",")} for m in re.finditer(r"'%s\.(\w+)' depends on axioms: \[([^\]]*)\]" % re.escape(ns), out)}
    said |= {m[1]: set() for m in re.finditer(r"'%s\.(\w+)' does not depend on any axioms" % re.escape(ns), out)}
    for t in want:
        if t not in said or not said[t] <= AXIOMS:
            return "the axioms of `%s`: %s" % (t, sorted(said.get(t, ["not said"])))
    return None


def place(p: dict) -> dict:
    """The end of a path, for the page: where, not what is known there."""
    return {"transaction": p.get("transaction", "?"), "cell": re.sub(r"^.*?\.code", "code", p.get("cell") or ""), "bit": p.get("bit"), "instr": p.get("instr"), "exit": p.get("exit_code")}


def path_said(p: dict) -> str:
    cond = p["condition"] if isinstance(p["condition"], list) else [str(p["condition"])]
    keep = [" ".join(c.split())[:180] for c in cond if not re.search(r"^(hgv|hmsg|hver)\b|c\.special|¬false|\.Ok$|canExt|refsDepthOk|natLenBits|IntHeader|Array\.size|\.bits = ", c)]
    cell = re.sub(r"^.*?\.code", "code", p.get("cell") or "")
    return "%s; it ends at %s, bit %s (%s), exit code %s; what is known there: %s" % (
        p.get("transaction", "?"), cell, p.get("bit"), p.get("instr"), p.get("exit_code"), "; ".join(keep[-8:]))


def prove(f: lang.File, rules: list[str], loose: set[int], code: Path, data: Path, out: Path, name: str, timeout=900, extra: list[str] = ()) -> dict:
    """{rule: {"state": proved | not proved | stopped | no text, "why"}}, and what was proved of the data (`form`)."""
    res: dict[str, dict] = {}
    todo = []
    E = emit.Emit(f, loose)
    for n in rules:
        try:
            E.rule_def("R", f.rules[n])
            todo.append(n)
        except emit.NoText as e:
            res[n] = {"state": "no text", "why": "the language has it, the proof has no form of it yet: %s" % e, "code": "no text"}
    t0, form, rounds, groups = time.time(), {"state": "stopped", "why": "no proof was tried"}, 0, [todo]
    while groups:
        todo = groups.pop(0)
        left = int(timeout - (time.time() - t0))
        if rounds and left < SPARE:
            for n in todo:
                res[n] = {"state": "stopped", "why": "the time for proofs was over (%d s)" % timeout, "code": "time"}
            continue
        rounds += 1
        work = out / ("proof%d" % rounds)
        shutil.rmtree(work, ignore_errors=True)
        work.mkdir(parents=True)
        inv = work / (name + ".inv.lean")
        inv.write_text(E.inv_text(todo))
        with open(work / "check.txt", "w") as log:
            share = max(SPARE, left if len(todo) < 2 else left * 6 // 10)
            bounded([str(CHECK), str(code), str(inv), "--engine", "--data", str(data), "--name", name, "--out", str(work / (name + ".lean")),
                     "--timeout", str(share), "--grace", str(GRACE), "--rule-seconds", str(RULE_SECONDS), *extra], share + 2 * GRACE, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT, env=dict(os.environ, TMPDIR=str(work)))
        js = work / (name + ".json")
        v = json.loads(js.read_text()) if js.exists() else {"verdict": "ERROR", "cause": {"text": (work / "check.txt").read_text()[-1500:]}, "paths": []}
        if v["verdict"] == "PROVED":
            if v.get("data") is not True:
                form = {"state": "not proved", "why": "that the data of the account are so was not shown: " + "".join(re.findall(r"NOT SHOWN.*", (work / "check.txt").read_text())[:1])}
                for n in todo:
                    res[n] = {"state": "not proved", "why": form["why"], "code": "data"}
                break
            bad = meaning(f, E, todo, next(work.glob("contract-check-*")), name)
            if form["state"] != "proved":
                form = {"state": "proved" if not bad else "not proved", "why": bad or ""}
            for n in todo:
                res[n] = {"state": "proved", "why": ""} if not bad else {"state": "not proved", "why": "the theorem that ties the proof to the meaning of the rule fails: " + bad[:600], "code": "meaning"}
            continue
        if v["verdict"] == "ERROR":
            # (the tool, not a rule: smaller groups would fail alike)
            why = "the tool itself failed: " + (v.get("cause") or {}).get("text", "")[:600]
            for n in [*todo, *[m for g in groups for m in g]]:
                res[n] = {"state": "stopped", "why": why, "code": "tool"}
            form = form if form["state"] == "proved" else {"state": "stopped", "why": why}
            break
        named: dict[str, tuple[str, dict]] = {}
        late = {n.removeprefix("R_") for n in v.get("rules_out_of_time", [])}
        other, at = "", None
        for p in v["paths"]:
            if p["end"] == "invariant":
                m = re.search(r"the rule (.*?) is not shown", p["text"])
                if m:
                    for n in re.findall(r"R_(\w+)", m[1]):
                        named.setdefault(n, (path_said(p), place(p)))
                elif not other:
                    other, at = path_said(p), place(p)
        if other:
            # the form of the data itself: no rule has a proof without it
            form = {"state": "not proved", "why": other}
            for n in [*todo, *[m for g in groups for m in g]]:
                res[n] = {"state": "not proved", "why": "the form of the data after the transaction is not shown: " + other, "code": "form", "at": at} if n not in named else \
                    {"state": "not proved", "why": named[n][0], "code": "path", "at": named[n][1]}
            break
        if named:
            for n, (why, where) in named.items():
                if n in late:
                    why = "the time for one rule at one end (%d s) was over before the tool showed it: that says nothing against the rule; shorter rules, one thing each, are shown sooner. " % RULE_SECONDS + why
                res[n] = {"state": "not proved", "why": why, "code": "late" if n in late else "path", "at": where}
            rest = [n for n in todo if n not in named]
            if rest or form["state"] != "proved":
                groups.insert(0, rest)      # (without rules: the form of the data)
            continue
        why = ((v.get("cause") or {}).get("text", "") or "stopped")[:800]
        if len(todo) > 1:
            groups = [todo[:len(todo) // 2], todo[len(todo) // 2:]] + groups
            continue
        for n in todo:
            res[n] = {"state": "stopped", "why": why, "code": "time"}
        if form["state"] != "proved":
            form = {"state": "stopped", "why": why}
    return {"rules": {n: res[n] for n in rules}, "form": form, "seconds": round(time.time() - t0), "rounds": rounds, "at most": most(timeout), "rule seconds": RULE_SECONDS}
