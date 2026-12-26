#!/usr/bin/env python3
"""Why C++ v2026.08 does not give the transaction of the chain, for the cases of `cpp.py` where it does not: the known reasons
(docs/audit/replay.md), each checked on the case, and the rest.

  classify.py [--early DIR/early.a,DIR/early.b] [--show 3] DIR...

--early: subdirectories with the cases of version 0 run with a library that has the gas rules of the time (before the
masterchain blocks 2024991 and 2481587)."""
import argparse
import base64
import collections
import glob
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from blocks import describe  # noqa: E402
from cells import parse  # noqa: E402

RELOAD, IMPLICIT = 2024991, 2481587
# the first and the last masterchain block of the versions 4 and 5
V4, V6 = 34875663, 36746858


def tx_of(c):
    return describe(parse(base64.b64decode(c["tx"]))[0])


def init_hash(c):
    """The hash of the StateInit of an external message, None if it has none."""
    root = parse(base64.b64decode(c["msg"]))[0]
    s = root.slice()
    if s.uint(2) != 2:
        return None
    from features import skip_address
    skip_address(s, set(), "")
    skip_address(s, set(), "")
    s.grams()
    if not s.uint(1):
        return None
    return s.next_ref().hash().hex() if s.uint(1) else "inline"


def reason(c, before, early):
    """`before`: the transactions of the account in the same block before this one."""
    d, gv, mc = c.get("diff") or {}, c["gv"], c["mc"]
    if gv == 0 and mc + 1 < IMPLICIT:
        how, ed = early.get(c["id"], (None, None))
        d = ed if ed is not None else d
        if how == "same":
            return "gas of version 0 before block %d" % (RELOAD if mc + 1 < RELOAD else IMPLICIT)
    if "external message with StateInit" in c["feat"] and c["cpp"] == "error" and init_hash(c) != c["id"].split(":")[1]:
        return "external message whose StateInit is not the account's"
    if c["id"].startswith("-1:") and "message StateInit: libraries" in c["feat"] and (c["cpp"] == "error" or d.get("compute.skipped") == [None, 1]):
        return "deploy with public libraries in the masterchain"
    t = tx_of(c)
    if before and t["orig_status"] == 3 and ("storage.due" in d or "storage.fees" in d):
        p = tx_of(before[-1])
        if p["end_status"] == 3 and p.get("storage.due") and t["storage.fees"] + (t["storage.due"] or 0) == p["storage.due"]:
            return "memory of the block: the debt of a deleted account"
    bits = d.get("action.bits", [35, 0])
    if before and all(k in ("new_hash", "action.bits") or k.startswith("out") and k != "out_count" for k in d) and gv < 10 and \
            5 < bits[0] - bits[1] and any("message StateInit: fixed prefix" in f for b in before for f in b["feat"]):
        return "memory of the block: the anycast address of a new account"
    if gv > 16:
        return "version %d, not supported by the reference" % gv
    if V4 <= mc + 1 < V6 and "GLOBALID" in c.get("vm_log_end", ""):
        return "GLOBALID in versions 4 and 5"
    if t.get("compute.exit_code") == 6 and gv < 2:
        return "an instruction that did not exist yet"
    if d.get("action.code") == [0, 50] and gv < 6:
        return "a state larger than the limits of today"
    if set(d) <= {"compute.gas_limit", "new_hash", "compute.exit_arg"} and gv < 3:
        return "gas limit from the whole value of the message"
    return "unexplained"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--early", default="early.a,early.b")
    ap.add_argument("--show", type=int, default=2)
    ap.add_argument("data", nargs="+")
    a = ap.parse_args()
    out, seen, total = collections.defaultdict(list), set(), 0
    for data in a.data:
        early = {}
        for k, sub in enumerate(a.early.split(",")):
            for f in glob.glob("%s/%s/*.jsonl" % (data, sub)):
                for line in open(f):
                    c = json.loads(line)
                    if (c["mc"] + 1 < RELOAD) == (k == 0):
                        early[c["id"]] = (c["cpp"], c.get("diff"))
        for f in glob.glob(data + "/cases/*.jsonl"):
            block, key = [], None
            for line in open(f):
                c = json.loads(line)
                total += c["id"] not in seen
                k = (c["id"].rsplit(":", 1)[0], c["mc"], c["seed"])
                if k != key:
                    block, key = [], k
                if c["cpp"] != "same" and c["id"] not in seen:
                    r = reason(c, block, early)
                    if r == "unexplained" and c["id"] in early:
                        r += ", with the gas rules of the time too"
                    out[r].append((c["mc"], c["id"], c["gv"], c["op"], f))
                seen.add(c["id"])
                block.append(c)
    print("%d transactions, %d of them not as on the chain" % (total, sum(map(len, out.values()))))
    for r, xs in sorted(out.items(), key=lambda x: -len(x[1])):
        xs.sort()
        print("\n%5d  %s; masterchain blocks %d to %d" % (len(xs), r, xs[0][0], xs[-1][0]))
        for x in xs[:a.show] + ([xs[-1]] if len(xs) > a.show else []):
            print("       ", *x)


if __name__ == "__main__":
    main()
