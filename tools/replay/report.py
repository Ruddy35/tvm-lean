#!/usr/bin/env python3
"""The three answers for the same transactions, by era: the chain, C++ (`cpp.py`), the model (`tvm-lean-replay`).

  report.py --cases DIR --model FILE... [--show N]

--cases: the files of `cpp.py`; --model: the output of `tvm-lean-replay` (all shards). Prints a table (era,
cases, C++ = chain, model = chain, model = C++), what the cases are, the time of the model, and the classes of
differences with N examples of each: the fields of the transaction that differ."""
import argparse
import base64
import collections
import glob
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from blocks import differences  # noqa: E402
from cells import parse  # noqa: E402

OPS = {"0f8a7ea5": "jetton transfer", "178d4519": "jetton internal transfer", "7362d09c": "jetton notification",
       "d53276db": "excesses", "595f07bc": "jetton burn", "7bdd97de": "jetton burn notification",
       "5fcc3d14": "NFT transfer", "05138d91": "NFT ownership assigned", "2fcb26a2": "NFT static data",
       "25938561": "DEX swap (STON.fi v1)", "6664de2a": "DEX swap (STON.fi v2)", "ea06185d": "DEX swap (DeDust)",
       "4e73744b": "elector new stake", "47657424": "elector recover stake", "f374484c": "elector stake accepted",
       "f96f7324": "elector stake returned", "ee6f454c": "elector answer", "00000000": "text comment"}


def root(b64):
    return parse(base64.b64decode(b64))[0]


def fields(diff):
    return " ".join(sorted({re.sub(r"^out\d+$", "out_msgs", k) for k in diff if k not in ("new_hash", "prev_hash")})) or "new state only"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", required=True)
    ap.add_argument("--model", nargs="*", default=[])
    ap.add_argument("--show", type=int, default=1)
    ap.add_argument("--features", action="store_true", help="count what the cases exercise (features.py), with an example")
    a = ap.parse_args()
    model = {}
    for p in a.model:
        with open(p) as f:
            for line in f:
                try:
                    r = json.loads(line)
                    model[r["id"]] = r
                except ValueError:
                    pass
    rows, kinds, classes, slow = [], collections.Counter(), collections.defaultdict(list), []
    codes, feat = collections.Counter(), {}
    for path in sorted(glob.glob(a.cases + "/*.jsonl"), key=lambda p: [int(x) if x.isdigit() else x for x in re.split(r"(\d+)", p)]):
        era = os.path.basename(path)[:-6]
        n = collections.Counter()
        t0, t1 = 1 << 40, 0
        with open(path) as f:
            for line in f:
                c = json.loads(line)
                n["cases"] += 1
                t0, t1 = min(t0, c["utime"]), max(t1, c["utime"])
                n["mc"] += c["id"].startswith("-1:")
                op = c["op"].split(" ")[-1]
                kinds[OPS.get(op) or ("other operation" if re.fullmatch("[0-9a-f]{8}", op) else c["op"])] += 1
                codes[c["code"]] += 1
                for w in c.get("feat", ()):
                    x = feat.setdefault(w, [0, c["id"]])
                    x[0] += 1
                n["cpp"] += c["cpp"] == "same"
                if c["cpp"] != "same":
                    what = fields(c["diff"]) if c["cpp"] == "differs" else c["cpp_error"] if c["cpp"] == "error" else c["cpp"]
                    classes["C++ and the chain", era, what].append(c)
                m = model.get(c["id"])
                if m is None:
                    continue
                n["run"] += 1
                n["ms"] += m["ms"]
                slow.append((m["ms"], c["id"], c["op"]))
                ok = m["model"] == "ok"
                n["model"] += ok and m["tx"] == c["tx_hash"] and m["new"] == c["new_hash"]
                if ok and "cpp_tx" in c:
                    same = m["tx"] == c["cpp_tx"] and m["new"] == c["cpp_new"]
                else:
                    same = not ok and "cpp_tx" not in c
                n["both"] += same
                if not same:
                    if ok and "cpp_tx" in c:
                        want = root(c.get("cpp_boc", c["tx"]))
                        d = differences(want, root(m["boc"])) if "boc" in m else {}
                        what, c["model_diff"] = fields(d), d
                    else:
                        what = "%s %s / C++ %s" % (m["model"], m.get("why", ""), c.get("cpp_error", c["cpp"]))
                    classes["the model and C++", era, what].append(c)
        if n["cases"]:
            rows.append((era, n, t0, t1))
    import datetime

    def day(t):
        return datetime.datetime.fromtimestamp(t, datetime.timezone.utc).strftime("%Y-%m-%d")
    print("%-10s %-24s %6s %6s %6s | %7s %7s %7s %7s | %6s" % ("era", "dates of the cases", "cases", "wc 0", "mc", "C++=ch", "run", "M=ch", "M=C++", "ms/tx"))
    total = collections.Counter()
    for era, n, t0, t1 in rows:
        total.update(n)
        print("%-10s %-24s %6d %6d %6d | %7d %7d %7d %7d | %6.0f" % (
            era, day(t0) + " " + day(t1), n["cases"], n["cases"] - n["mc"], n["mc"], n["cpp"], n["run"], n["model"], n["both"], n["ms"] / max(1, n["run"])))
    n = total
    print("%-10s %-24s %6d %6d %6d | %7d %7d %7d %7d | %6.0f" % (
        "total", "", n["cases"], n["cases"] - n["mc"], n["mc"], n["cpp"], n["run"], n["model"], n["both"], n["ms"] / max(1, n["run"])))
    print("\noperations:", ", ".join("%s %d" % x for x in kinds.most_common(40)))
    print("different codes:", len(codes))
    if a.features:
        for w, (k, i) in sorted(feat.items()):
            print("%7d  %-60s %s" % (k, w, i))
    if slow:
        slow.sort(reverse=True)
        ms = sorted(x[0] for x in slow)
        print("model, ms: median %d, 90%% %d, 99%% %d, most %s" % (ms[len(ms) // 2], ms[len(ms) * 9 // 10], ms[len(ms) * 99 // 100], slow[:3]))
    for (who, era, what), cs in sorted(classes.items(), key=lambda x: (x[0][0], [int(y) if y.isdigit() else y for y in re.split(r"(\d+)", x[0][1])], -len(x[1]))):
        print("\n%s, %s: %d x %s" % (who, era, len(cs), what))
        for c in cs[:a.show]:
            print("   ", c["id"], c["op"], "block", c["mc"], "gv", c["gv"])
            d = c.get("model_diff") if who.startswith("the") else c.get("diff")
            for k, v in list((d or {}).items())[:8]:
                print("       %s: %s" % (k, " | ".join(str(x)[:60] for x in v)))


if __name__ == "__main__":
    main()
