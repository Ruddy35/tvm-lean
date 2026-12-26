#!/usr/bin/env python3
"""The tools of this repository on the codes of the corpus (`corpus.py`), and what stops them, weighted by the real transactions
behind every code.

  run.py tasks  [--corpus DIR] --tag T [--tool map|standard] [--top N] [--kinds ext,int,tt] [--timeout S] [--mem GB] [--tree D] [--home D] [--after LOGS... [--only RE | --new]]
  run.py one    [--corpus DIR] --hash H --kind int [--tool map] [--timeout S] [--mem GB] --out DIR        run in a built tree of the repository
  run.py static [--corpus DIR] --bocs DIR | --precheck precheck-results.json
  run.py report [--corpus DIR] LOGS... [--md FILE] [--top N]
  run.py report [--corpus DIR] --tool standard LOGS... [--pages DIR] [--md FILE] [--top N]

`tasks` prints a queue for `scripts/server/dispatch.py`, a task per code and kind of run (`ext`, `int`: messages at a global version from
4 on; `tt`: tick and tock, for codes that have such runs), the most used first; `--tree`: the built tree on the servers, `--home`: where `tools/corpus` and
the corpus are there. `--after`: only what these earlier results do not have complete, `--only`: only those stopped by a cause that matches.
A code whose cell is a reference to a library is run as the code it stands for; `contract-check` says so (`--as-library`).

`static` adds to the corpus what a look at the code alone tells (`tools/spec-coverage`), `--bocs` writes the codes for it.

`one` runs `tools/contract-map/contract-map` (or `tools/contract-check/contract-check --standard`) on one code within a time and a
memory limit (the anonymous memory of the process and its children) and prints a line `RESULT {json}`: `state`: complete, partial (a theorem
with places that are not mapped), time, memory, failed; the paths, the places and causes; the steps, the different
places of the code they were at, the last one, and the instructions that took the most time.
`report` reads these lines from the logs of `dispatch.py` (the last one of a task counts); of `--standard` it is a table of the six questions: the share of the runs of the network whose
code has each answer, and what stops the most used ones (`standard_report`). `--pages`: where the runs have left their directories, for results without the answers in their line."""
import argparse
import base64
import collections
import fcntl
import glob
import json
import os
import re
import signal
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
KINDS = ("ext", "int", "tt")


def load(d):
    codes = [json.loads(x) for x in open(d + "/corpus.jsonl")]
    libs = {x["hash"]: x["boc"] for x in map(json.loads, open(d + "/libs.jsonl"))}
    return codes, libs


def weights(e):
    """The share of the code's runs (all of them = 1) by kind."""
    ran, ext, tt = e.get("split") or (0, 0, 0)
    if not ran:
        return {"ext": 0.5, "int": 0.5, "tt": 0.0}
    return {"ext": ext / ran, "int": (ran - ext - tt) / ran, "tt": tt / ran}


# ---- one run

def memory(pid):
    """The anonymous memory (bytes) of the process `pid` and of all it started."""
    kids = collections.defaultdict(list)
    for p in glob.glob("/proc/[0-9]*/stat"):
        try:
            s = open(p).read()
        except OSError:
            continue
        kids[int(s[s.rindex(")") + 2:].split()[1])].append(int(s.split()[0]))
    todo, rss = [pid], 0
    out = []
    while todo:
        p = todo.pop()
        out.append(p)
        todo += kids[p]
        try:
            rss += int(re.search(r"RssAnon:\s+(\d+)", open("/proc/%d/status" % p).read())[1]) << 10
        except (OSError, TypeError):
            pass
    return rss, out


def run_one(a):
    codes, libs = load(a.corpus)
    e = next(x for x in codes if x["hash"].startswith(a.hash))
    os.makedirs(a.out, exist_ok=True)
    lock = open(a.out + "/lock", "w")
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        sys.exit("run.py: another run writes to " + a.out)
    boc = libs[e["impl"]] if e["library"] and e["impl"] in libs else e["code"]
    path, name = os.path.join(os.path.abspath(a.out), "code.boc"), "C" + e["hash"][:8]
    open(path, "wb").write(base64.b64decode(boc))
    log = os.path.join(os.path.abspath(a.out), name + ".log")
    if a.tool == "map":
        cmd = ["tools/contract-map/contract-map", path, "--name", name, "--only", a.kind, "--progress", "--out", a.out, "--timeout", str(a.timeout)]
    else:
        cmd = ["tools/contract-check/contract-check", path, "--standard", "--name", name, "--timeout", str(a.timeout), "--out",
               os.path.join(os.path.abspath(a.out), name + ".lean")]
        cmd += ["--as-library"] if e["library"] and e["impl"] in libs else []
        log = os.path.join(os.path.abspath(a.out), name + "Probe.log")
    if os.path.exists(log):
        os.remove(log)
    cmd += a.args.split()
    t0, said, silence, top, stopped = time.time(), None, 0.0, 0, None
    with open(a.out + "/out.txt", "w") as f:
        p = subprocess.Popen(cmd, stdout=f, stderr=subprocess.STDOUT, start_new_session=True)
        while p.poll() is None:
            time.sleep(1)
            m, pids = memory(p.pid)
            top = max(top, m)
            size = os.path.getsize(log) if os.path.exists(log) else 0
            if size != said:
                said, since = size, time.time()
            silence = time.time() - since
            stopped = "memory" if m > a.mem * (1 << 30) else "time" if time.time() - t0 > a.timeout + 60 else None  # (the tools stop by themselves before)
            if stopped:
                for q in pids:
                    try:
                        os.kill(q, signal.SIGKILL)
                    except OSError:
                        pass
                p.wait()
                break
    out = open(a.out + "/out.txt", errors="replace").read()
    r = {"hash": e["hash"], "kind": a.kind, "tool": a.tool, "tag": a.tag, "seconds": round(time.time() - t0), "gb": round(top / (1 << 30), 1)}
    steps = [(int(m), int(i), p) for m, i, p in re.findall(r"^\[check\] (\d+) ms, step (\d+), depth \d+, \d+ open: (.*)$", open(log, errors="replace").read(), re.M)] \
        if os.path.exists(log) else []
    # a line is printed before its step: the time to the next one of the same exploration is the step's
    took = collections.defaultdict(lambda: [0, 0])
    for (m, i, p), (m2, i2, _) in zip(steps, steps[1:]):
        if i2 == i + 1 and m2 >= m:
            t = took[instruction(p)]
            t[0], t[1] = t[0] + m2 - m, t[1] + 1
    r.update(steps=len(steps), places=len({x for _, _, x in steps}),
             slow=[[k, round(t / 1000, 1), n] for k, (t, n) in sorted(took.items(), key=lambda x: -x[1][0])[:6]])
    if a.tool == "map":
        js = "%s/%s.json" % (a.out, name)
        if stopped:
            r.update(state=stopped, last=steps[-1][2] if steps else "", silence=round(silence))
        elif re.match(r"MAPPED", out) and os.path.exists(js):
            j = json.load(open(js))
            paths = [q for m in j["maps"] for q in m["paths"] + [y for l in m["loops"] for y in l["paths"]]]
            holes = [q for q in paths if q["kind"] == "unmapped"]
            n = collections.Counter(q["kind"] for q in paths)
            late = sum("map.seconds" in q["why"] for q in holes)
            r.update(state="partial" if holes else "complete", late=late, paths=n["commit"], fails=n["fail"], loops=sum(len(m["loops"]) for m in j["maps"]),
                     holes=[[q["pos"][:200], q["why"][:300]] for q in holes[:60]], nholes=len(holes))
            f = re.search(r"(\d+) flags", out)
            r["flags"] = int(f[1]) if f else 0
        else:
            stopped = "time" if re.match(r"NOT MAPPED \(\d+ s\): stopped after", out) else None
            err = re.sub(r"^NOT MAPPED[^\n]*\n*", "", out).strip()
            r.update(state=stopped or "failed", why=err[:1500], last=steps[-1][2] if steps else "")
    else:
        w = re.search(r"^(PROVED|NOT PROVED|STOPPED)[^\n]*", out, re.M)
        r.update(state=stopped or {"PROVED": "complete", "NOT PROVED": "partial"}.get(w and w[1], "failed"), why=out[:3000])
        js = "%s/%s.standard.json" % (a.out, name)
        if os.path.exists(js):
            # what is shown of the code, what not, and whether every path was followed
            j = json.load(open(js))
            r.update(followed=j["probe"]["complete"], paths=len(j["paths"]), shown=[], not_shown=[])
            for part in j["parts"]:
                pre = "" if part["scope"] == "all" else part["scope"] + "."
                r["shown"] += [pre + x["name"] for x in part["rules"] if x["status"] == "shown"] + [pre + "code"] * part["codeFixed"] + ["form"] * part["form"]
                r["not_shown"] += [[pre + x["name"], x["paths"]] for x in part["rules"] if x["status"] == "NOT shown"]
            r.update(answers=answers_of(j))
            if r["state"] == "complete" and not any(p["proved"] and p["scope"] == "all" for p in j["parts"]):
                r["state"] = "partial"  # (of one kind of message only)
    print("RESULT " + json.dumps(r))


# ---- the answers of `contract-check --standard`

QUESTIONS = (("ton", "takes its TON"), ("orders", "gives orders in its name"), ("owner", "changes the owner or a key"), ("code", "replaces the code"),
             ("replay", "uses a signed message twice"), ("gas", "burns its TON on fees"))
# what an answer that is not proved rests on, by the paths its page names (standard_large.py, standard.py; the longest prefix)
STOPS = (("op", "operations for which no check of the sender was seen"), ("sib", "a contract with a code it knows, whoever deploys it"),
         ("via", "a contract the data name, which writes when anybody makes it"), ("bounced", "messages of its own that came back"),
         ("any-ext", "an external message with no check seen"), ("any-int", "an internal message whose operation was not seen"), ("any-tt", "tick-tock"),
         ("uncounted", "a signed message with no counter of the data seen"), ("signed-outside", "a signed message that fails after the contract has agreed to pay"),
         ("signed", "a signed message inside an internal one with no counter seen"), ("ext", "paths of external messages"), ("int", "paths of internal messages"))


# what an answer needs beside its theorem (`needs` in the JSON, tools/contract-check/standard_rests.py)
sys.path[:0] = [os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), x) for x in ("contract-check", "contract-map")]
from standard_rests import KINDS as NEEDS  # noqa: E402


def stop_of(path):
    """What the page's path `path` stands for, in the words of `STOPS`."""
    return next((words for k, words in sorted(STOPS, key=lambda x: -len(x[0])) if path.startswith(k)), "other")


def answers_of(j):
    """`{question: [verdict, what it rests on]}` of the JSON of a run of `--standard`."""
    out = {}
    for q in j.get("questions", []):
        why = list(dict.fromkeys([*(map(stop_of, q["paths"]) if q["verdict"] == "open" else []), *(NEEDS.get(x, x) for x in q.get("needs", []))]))
        if q["verdict"] == "open" and not why:
            why = ["who can change the key or the address that is asked"]
        out[q["topic"]] = [q["verdict"], why]
    return out or {k: [v, []] for k, v in j.get("answers", {}).items()}


def standard_results(a):
    """`{hash: result}` of `--standard`, with the answers: from the line of the run, else from the pages beside (`--pages`)."""
    out = {h: r for (h, _, t), r in results(a.logs).items() if t == "standard"}
    pages = {}
    for f in glob.glob((a.pages or "") + "/*/*.standard.json") if a.pages else []:
        pages[os.path.basename(f)[1:9]] = f
    for h, r in out.items():
        if "answers" not in r and h[:8] in pages:
            r["answers"] = answers_of(json.load(open(pages[h[:8]])))
    return out


def standard_report(a, codes, meta):
    """The lines of the report: a code is in it with its share of the runs of the network, whatever the kind of its messages (a run of `--standard` follows all)."""
    res = standard_results(a)
    sure = {"proved": "proved", "if": "proved if", "open": "not proved", "unseen": "not looked at"}
    share = collections.defaultdict(collections.Counter)
    stops, ranks = collections.defaultdict(collections.Counter), collections.defaultdict(list)
    n, rows, total, ran, seconds, full = collections.Counter(), [], sum(e["share"] for e in codes), 0.0, [], 0.0
    for e in codes:
        r = res.get(e["hash"])
        answers = r.get("answers") if r else None
        ran += e["share"] if r else 0
        got = []
        for q, _ in QUESTIONS:
            verdict, why = (answers or {}).get(q, [None, []])
            state = sure.get(verdict, "not finished") if r else "not run"
            share[q][state] += e["share"]
            got.append(state)
            for w in why:
                stops[w][q] += e["share"]
                if e["rank"] not in ranks[w]:
                    ranks[w].append(e["rank"])
        n[got.count("proved") if answers else "not finished" if r else "not run"] += 1
        full += e["share"] if got.count("proved") == 6 else 0
        if r:
            seconds.append(r["seconds"])
        name = (e.get("interfaces") or [""])[0] or (e.get("names") or [""])[0]
        mark = {"proved": "**yes**", "proved if": "if", "not proved": "no", "not looked at": "?", "not finished": "-", "not run": ""}
        rows.append("| %d | `%s` | %s | %.2f | %s | %s |" % (e["rank"], e["hash"][:12], name, 100 * e["share"], " | ".join(mark[x] for x in got),
                                                              ("%d s" % r["seconds"] if answers else "%s, %d s" % (r["state"], r["seconds"])) if r else "not run"))
    head = ("proved", "proved if", "not proved", "not looked at", "not finished", "not run")
    part = lambda x: "%.1f" % (100 * x / total)
    out = ["%d codes, %.1f %% of the runs of the VM in %d days (%s to %s); %d of them were run, %.1f %% of the runs of these codes%s." % (
        len(codes), 100 * total, meta["days"], meta["from"], meta["to"], len(seconds), 100 * ran / total,
        "; half of them took at most %d s, the longest %d s" % (sorted(seconds)[(len(seconds) - 1) // 2], max(seconds)) if seconds else ""), "",
           "Whether a stranger, one the data of the contract do not name, does this: the share of the runs of these codes, %, whose code has the answer.", "",
           "| A stranger ... | " + " | ".join(head) + " |", "|---|" + "---:|" * len(head)]
    out += ["| %s | " % words + " | ".join(part(share[q][h]) for h in head) + " |" for q, words in QUESTIONS]
    out += ["", "All six are proved for %s %% of these runs. Codes by the number of answers proved: %s." % (
        part(full), ", ".join("%s: %d" % (k, n[k]) for k in sorted(n, key=lambda k: (isinstance(k, str), -k if isinstance(k, int) else 0))))]
    out += ["", "What an answer that is not proved, or proved only if something else holds, rests on: the share of the runs of these codes, %, by question. (No hole was found by it: the tool did not see what would forbid it.)", "",
            "| What stops it | " + " | ".join(q for q, _ in QUESTIONS) + " | Ranks |", "|---|" + "---:|" * 6 + "---|"]
    out += ["| %s | %s | %s |" % (w, " | ".join(part(c[q]) if c[q] else "" for q, _ in QUESTIONS), ", ".join(map(str, ranks[w][:12])) + (", ..." if len(ranks[w]) > 12 else ""))
            for w, c in sorted(stops.items(), key=lambda x: -max(x[1].values()))]
    return out + ["", "| # | Code | Known as | Share, % | " + " | ".join(q for q, _ in QUESTIONS) + " | Time |", "|---:|---|---|---:|" + "---|" * 6 + "---|"] + rows


# ---- the queue

def results(dirs):
    """{(hash, kind, tool): the last result} of the logs in `dirs`, the later directories over the earlier."""
    out = {}
    for d in dirs:
        for f in sorted(glob.glob(d + "/*.log")):
            for m in re.findall(r"^RESULT (\{.*\})$", open(f, errors="replace").read(), re.M):
                r = json.loads(m)
                out[r["hash"], r["kind"], r["tool"]] = r
    return out


def static(a):
    """The number of instructions, and what of them symbolic execution has no rule for, from the results of
    `tools/spec-coverage/spec_coverage.py precheck BOC... --save`, the files named <rank>-<hash>.boc."""
    codes, libs = load(a.corpus)
    if a.bocs:
        os.makedirs(a.bocs, exist_ok=True)
        for e in codes:
            open("%s/%03d-%s.boc" % (a.bocs, e["rank"], e["hash"][:8]), "wb").write(base64.b64decode(libs[e["impl"]] if e["library"] else e["code"]))
        return
    by = {re.sub(r".*-|\.boc$", "", x["source"]): x for x in json.load(open(a.precheck))}
    for e in codes:
        x = by[e["hash"][:8]]
        e.update(instructions=x["instructions"], gaps=sorted({g["form"] for g in x["gaps"]} | {p["title"] for p in x["patterns"] if p["status"] != "handled"}))
    with open(a.corpus + "/corpus.jsonl", "w") as f:
        f.writelines(json.dumps(e) + "\n" for e in codes)
    print("%d codes, %d instructions; with a gap: %s" % (len(codes), sum(e["instructions"] for e in codes), [e["rank"] for e in codes if e["gaps"]]))


def tasks(a):
    codes, _ = load(a.corpus)
    old = results(a.after)
    n = 0
    for e in codes[:a.top]:
        if "missing" in e:
            continue
        w = weights(e)
        for k in a.kinds.split(","):
            if a.tool == "map" and w[k] == 0 and k == "tt" or a.tool != "map" and k != "int":
                continue
            if a.tool == "map" and w[k] < a.least:
                continue
            o = old.get((e["hash"], k, a.tool))
            if o and a.new:
                continue
            if o and (o["state"] == "complete" or a.only and not any(re.search(a.only, c) for c, _ in causes(o))):
                continue
            i = "%s-%03d-%s-%s" % (a.tool, e["rank"], e["hash"][:8], k)
            n += 1
            print(json.dumps({"id": i, "est": 10 ** 6 - 10 * e["rank"] - (w[k] < 0.02) * 5 * 10 ** 5, "cmd":
                              ". ~/ws/env.sh; cd %s && LEAN_NUM_THREADS=1 python3 %s/tools/corpus/run.py one --corpus %s/corpus --hash %s --kind %s --tool %s --tag %s "
                              "--timeout %d --mem %g --out ~/ws/corpus/runs/%s/%s%s" % (a.tree, a.home, a.home, e["hash"][:16], k, a.tool, a.tag, a.timeout,
                                                                                      a.mem, a.tag, i, " --args '%s'" % a.args if a.args else "")}))
    print(n, "tasks", file=sys.stderr)


# ---- the report

def instruction(pos):
    """The mnemonic at a position as the tools say it, without its arguments."""
    p = pos.split(": ", 1)[1] if ": " in pos else pos
    if "implicit" in p:
        return p.strip().split(" at the end")[0]
    m = re.match(r"[A-Z][A-Z0-9_#]*(?![a-z.])|(?:TvmLean\.)?[A-Za-z.]+", p.strip())
    return m[0].replace("TvmLean.", "") if m else p.strip()[:40] or "?"


def causes(r, size=0):
    """[(cause, share of the run it stands for)]: the places not mapped with equal parts, or the stop; `size`: the instructions of the code."""
    if r["state"] == "complete":
        return []
    if r["state"] == "partial" and r.get("holes"):
        c = collections.Counter("time (the places open when it ended)" if "map.seconds" in w else
                                "%s: %s" % (instruction(p), " ".join(re.sub(r": (cell|a continuation|the continuation) .*", "", w).split())[:90]) for p, w in r["holes"])
        return [(k, n / len(r["holes"])) for k, n in c.items()]
    if r["state"] in ("time", "memory"):
        at = instruction(r.get("last", ""))
        part = r["places"] / size if size else 0
        why = "one step for minutes: " + at if r.get("silence", 0) > 90 else "%s of the code seen" % (
            "less than a tenth" if part < 0.1 else "a tenth to a third" if part < 0.33 else "a third to two thirds" if part < 0.67 else "more than two thirds")
        return [("%s: %s" % (r["state"], why), 1.0)]
    why = re.sub(r"\d+ maps written.*| use `set_option.*", "", " ".join(r.get("why", "").split()))[:110].strip()
    return [("%s: %s (at %s)" % (r["state"], why, instruction(r.get("last", ""))), 1.0)]


def cell(r, tool):
    """A result in a few words, for the table of the codes."""
    if r["state"] == "complete":
        return "**%d** paths, %d s" % (r.get("paths", 0), r["seconds"]) if tool == "map" else "**yes**, %d s" % r["seconds"]
    if r["state"] == "partial":
        late = r.get("late", 0)
        return "%d paths, %d places left%s, %d s" % (r.get("paths", 0), r.get("nholes", 0), " (%d by time)" % late if late else "", r["seconds"])
    how = {"time": "%d s" % r["seconds"], "memory": "%.0f GB" % r["gb"], "failed": "failed"}[r["state"]]
    return "%s: %d of the instructions seen" % (how, r["places"])


def report(a):
    codes, _ = load(a.corpus)
    meta = json.load(open(a.corpus + "/meta.json"))
    res = results(a.logs)
    codes = codes[:a.top]
    if a.tool == "standard":
        return write(a, standard_report(a, codes, meta))
    total, by, cs, has, who, n = 0.0, collections.Counter(), collections.Counter(), collections.Counter(), collections.defaultdict(set), collections.Counter()
    rows = []
    for e in codes:
        w = weights(e)
        cells = []
        for k in KINDS:
            r = next((res[e["hash"], k, t] for t in (a.tool,) if (e["hash"], k, t) in res), None)
            if w[k] == 0 and r is None:
                cells.append("")
                continue
            share = e["share"] * w[k]
            total += share
            state = r["state"] if r else "not run"
            by[state] += share
            n[state] += 1
            if r:
                for c, part in causes(r, e.get("instructions", 0)):
                    cs[c] += share * part
                    has[c] += share
                    who[c].add(e["rank"])
            cells.append(cell(r, a.tool) if r else "-")
        name = (e.get("interfaces") or [""])[0] or (e.get("names") or [""])[0]
        rows.append("| %d | `%s` | %s%s | %d | %.2f | %s |" % (e["rank"], e["hash"][:12], name, " (library)" if e.get("library") else "", e.get("instructions") or 0, 100 * e["share"], " | ".join(cells)))
    out = ["%d codes, %.1f %% of the runs of the VM in %d days (%s to %s); of these runs:" % (len(codes), 100 * sum(e["share"] for e in codes), meta["days"], meta["from"], meta["to"]), ""]
    out += ["| State | Codes and kinds | Share of the runs of these codes |", "|---|---:|---:|"]
    out += ["| %s | %d | %.1f %% |" % (s, n[s], 100 * by[s] / total) for s in ("complete", "partial", "time", "memory", "failed", "not run") if n[s]]
    # a partial map has several causes: `stands in` counts its runs under each, `part` divides them by the number of places
    out += ["", "| Cause | Stands in the way of, % of the runs | Part, % | Codes | Ranks |", "|---|---:|---:|---:|---|"]
    out += ["| %s | %.2f | %.2f | %d | %s |" % (c.replace("|", "\\|"), 100 * has[c], 100 * cs[c], len(who[c]), ", ".join(map(str, sorted(who[c])[:12])))
            for c in sorted(cs, key=lambda c: (-has[c], -cs[c], c))[:a.causes]]
    out += ["", "| # | Code | Known as | Instructions | Share, % | External | Internal | Tick-tock |", "|---:|---|---|---:|---:|---|---|---|"] + rows
    write(a, out)


def write(a, out):
    """The report to its file (`--md`), or printed."""
    text = "\n".join(out) + "\n"
    if a.md:
        # the part of the document after the mark is the report's
        mark = "<!-- tools/corpus/run.py report -->\n"
        head = open(a.md).read() if os.path.exists(a.md) else ""
        open(a.md, "w").write((head[:head.index(mark) + len(mark)] + "\n" if mark in head else "") + text)
    else:
        print(text, end="")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="what", required=True)
    t, o, r = sub.add_parser("tasks"), sub.add_parser("one"), sub.add_parser("report")
    c = sub.add_parser("static")
    c.add_argument("--bocs", help="only write the codes there")
    c.add_argument("--precheck")
    c.add_argument("--corpus", default=HERE)
    for p in (t, o, r):
        p.add_argument("--corpus", default=HERE, help="default: the one of the repository")
        p.add_argument("--tool", default="map", choices=["map", "standard"])
    for p in (t, o):
        p.add_argument("--tag", default="")
        p.add_argument("--timeout", type=int, default=600)
        p.add_argument("--mem", type=float, default=6)
        p.add_argument("--args", default="", help="more arguments of the tool")
    t.add_argument("--top", type=int, default=200)
    t.add_argument("--kinds", default="ext,int,tt")
    t.add_argument("--tree", default="~/ws/tvm-lean")
    t.add_argument("--home", default="~/ws/corpus")
    t.add_argument("--after", nargs="*", default=[])
    t.add_argument("--only")
    t.add_argument("--new", action="store_true", help="only what --after has no result of")
    t.add_argument("--least", type=float, default=0.0, help="leave out the kinds with less than this part of the code's runs")
    o.add_argument("--hash", required=True)
    o.add_argument("--kind", required=True, choices=KINDS)
    o.add_argument("--out", required=True)
    r.add_argument("logs", nargs="+")
    r.add_argument("--md")
    r.add_argument("--pages", help="of --tool standard: the directories of the runs, for results without their answers in the line")
    r.add_argument("--top", type=int, default=200)
    r.add_argument("--causes", type=int, default=40)
    a = ap.parse_args()
    {"tasks": tasks, "one": run_one, "static": static, "report": report}[a.what](a)


if __name__ == "__main__":
    main()
