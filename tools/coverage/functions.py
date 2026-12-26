#!/usr/bin/env python3
"""What no input of ours runs in the C++ files, function by function, from a gcovr JSON report.

  functions.py coverage.json TON_SRC [--reasons FILE] [--open] [--counts] [FILE_SUBSTRING...]

A function never entered is one line; in a function that was entered, every decision (`uncovered.py`: if, loops, switch, ?:, &&,
||, without the log and the CHECKs) with an outcome never taken, and every line never run, is one line. `--reasons`: a file of
rules `FILE_REGEX<tab>FUNCTION_REGEX<tab>WHERE<tab>CLASS<tab>REASON` (WHERE: `*`, lines `12,40-55`, or `/regex/` on the source
line) that says why something cannot or need not be taken; what a rule names is counted under its class, the rest is open.
`--open`: print only what is open; `--counts`: how often each outcome was taken. A block never run is named by the decision before it, if that is among the points.
The table at the end, per file: functions entered / all, decisions' outcomes taken / all in the functions entered, open points."""
import bisect
import collections
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from uncovered import DECISION, NOISE, demangle  # noqa: E402


def lines_of(spec):
    if spec == "*":
        return None
    if spec.startswith("/"):
        return re.compile(spec[1:-1])
    out = set()
    for part in spec.split(","):
        a, _, b = part.partition("-")
        out.update(range(int(a), int(b or a) + 1))
    return out


def main():
    args = sys.argv[1:]
    only_open, counts = "--open" in args, "--counts" in args
    args = [a for a in args if a not in ("--open", "--counts")]
    rules = []
    if "--reasons" in args:
        i = args.index("--reasons")
        for ln in open(args[i + 1], encoding="utf-8"):
            if ln.strip() and not ln.startswith("#"):
                f, fn, spec, cls, why = ln.rstrip("\n").split("\t")
                rules.append((re.compile(f), re.compile(fn), lines_of(spec), cls, why))
        del args[i:i + 2]
    if len(args) < 2:
        sys.exit(__doc__)
    report, src, only = args[0], args[1], args[2:]
    data = json.load(open(report))
    files = [f for f in sorted(data["files"], key=lambda f: f["file"]) if not only or any(s in f["file"] for s in only)]
    # gcovr 7 lists the functions with their first lines and does not name the function of a line: it is the last that began
    for f in files:
        starts = sorted((g["lineno"], g.get("demangled_name") or g["name"]) for g in f.get("functions", []))
        for ln in f["lines"] if starts and not any("function_name" in ln for ln in f["lines"]) else []:
            i = bisect.bisect_right(starts, (ln["line_number"], chr(0x10FFFF))) - 1
            ln["function_name"] = starts[i][1] if i >= 0 else ""
    names = demangle(ln.get("function_name") or "" for f in files for ln in f["lines"])
    used, table, classes = collections.Counter(), [], collections.Counter()

    def why(name, fn, n, line=""):
        for i, (f, g, ls, cls, _) in enumerate(rules):
            at = ls is None or (n in ls if isinstance(ls, set) else ls.search(line))
            if at and f.search(name) and g.search(fn):
                used[i] += 1
                return cls
        return None

    for f in files:
        name = f["file"]
        text = open(os.path.join(src, name), encoding="utf-8", errors="replace").read().splitlines()
        by_line = {}
        for ln in f["lines"]:
            e = by_line.setdefault(ln["line_number"], {"count": 0, "br": None, "fn": set()})
            e["count"] += ln["count"]
            e["fn"].add(ln.get("function_name") or "")
            br = [b["count"] for b in ln.get("branches", []) if not b.get("throw")]
            # one line, several instances (templates, lambdas): their branches summed, whatever is longer kept
            if e["br"] is None:
                e["br"] = br
            else:
                m = max(len(br), len(e["br"]))
                e["br"] = [a + b for a, b in zip(br + [0] * (m - len(br)), e["br"] + [0] * (m - len(e["br"])))]
        funs = collections.OrderedDict()
        for n in sorted(by_line):
            funs.setdefault(names.get(min(by_line[n]["fn"]), ""), []).append(n)
        out, entered, taken, total, opened = [], 0, 0, 0, 0
        for fn, ns in funs.items():
            if not any(by_line[n]["count"] for n in ns):
                c = why(name, fn, ns[0])
                classes[c or "open"] += 1
                opened += c is None
                if c is None or not only_open:
                    out.append(f"  never entered [{c or 'OPEN'}] {fn}  {ns[0]}-{ns[-1]}")
                continue
            entered += 1
            sub, dead, last = [], False, -100
            for n in ns:
                e, line = by_line[n], text[n - 1].strip() if n <= len(text) else ""
                br = e["br"] if DECISION.search(line) and not NOISE.match(line) else []
                got = sum(1 for c in br if c)
                taken, total = taken + got, total + len(br)
                if e["count"] and got == len(br) or NOISE.match(line):
                    dead = False
                    continue
                first, dead = not dead or e["count"], not e["count"]
                if not first or not e["count"] and n - last <= 12:  # its first line stands for a block, or the decision above it
                    continue
                last = n if e["count"] else last
                c = why(name, fn, n, line)
                classes[c or "open"] += 1
                opened += c is None
                if c is None or not only_open:
                    sub.append(f"    {n:5} {'-' if not e['count'] else f'{got}/{len(br)}':>6} [{c or 'OPEN'}] {line}"
                               + (f"   {br}" if counts else ""))
            if sub:
                out += [f"  {fn}"] + sub
        table.append((name, entered, len(funs), taken, total, opened))
        if out:
            print(name)
            print("\n".join(out))
            print()
    for i, (f, g, ls, cls, w) in enumerate(rules):
        if not used[i]:
            print(f"unused rule: {f.pattern} {g.pattern} {cls} {w}")
    print("| file | functions entered | outcomes taken in them | open |")
    print("|---|---|---|---|")
    for name, a, b, c, d, o in table + [("total", *map(sum, zip(*[t[1:] for t in table])))]:
        print(f"| `{name}` | {a} / {b} | {c} / {d} | {o} |")
    print("points by class: " + ", ".join(f"{k} {v}" for k, v in classes.most_common()))


if __name__ == "__main__":
    main()
