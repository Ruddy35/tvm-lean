#!/usr/bin/env python3
"""A small sample of the cases of `cpp.py` as a regression fixture for `tvm-lean-replay --check`.

  sample.py --out fixtures/replay --per-era 6 --size 1900000 DIR...

From the cases C++ and the chain agree on: in every era one configuration (the bulk of a case), the one with the most
different operations, and of its cases the smallest one of each operation. DIR are data directories of `collect.py`."""
import argparse
import collections
import glob
import json
import os
import shutil

KEEP = ("id", "era", "gv", "mc", "op", "kind", "utime", "lt", "seed", "config", "libs", "prev_blocks", "account", "msg",
        "tx_hash", "new_hash")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--per-era", type=int, default=6)
    ap.add_argument("--size", type=int, default=1900000)
    ap.add_argument("--max-version", type=int, default=16, help="the last one of the reference (SUPPORTED_VERSION)")
    ap.add_argument("--exclude", default="", help="identifiers to leave out, separated by commas")
    ap.add_argument("--include", default="", help="identifiers to take in any case")
    ap.add_argument("data", nargs="+")
    a = ap.parse_args()
    eras, where, forced = collections.defaultdict(lambda: collections.defaultdict(list)), {}, []
    for d in a.data:
        for p in glob.glob(d + "/cases/*.jsonl"):
            with open(p) as f:
                for line in f:
                    c = json.loads(line)
                    if c["cpp"] != "same" or c["gv"] > a.max_version or c["id"] in a.exclude.split(","):
                        continue
                    for h in (c["config"], c["libs"], c["prev_blocks"]):
                        if h:
                            where[h] = d
                    c = {k: c[k] for k in KEEP}
                    if c["id"] in a.include.split(","):
                        forced.append(c)
                    else:
                        eras[c["gv"]][c["config"]].append(c)
    out, cells, size = list(forced), {h for c in forced for h in (c["config"], c["libs"], c["prev_blocks"]) if h}, 0
    for era in sorted(eras):
        best = max(eras[era].values(), key=lambda cs: (len({c["op"] for c in cs}), -len(cs[0]["account"])))
        seen = set()
        for c in sorted(best, key=lambda c: len(c["account"]) + len(c["msg"])):
            if c["op"] in seen or len(seen) >= a.per_era or len(c["account"]) > 60000:
                continue
            seen.add(c["op"])
            out.append(c)
            cells |= {h for h in (c["config"], c["libs"], c["prev_blocks"]) if h}
    os.makedirs(a.out + "/cells", exist_ok=True)
    text = "".join(json.dumps(c) + "\n" for c in out)
    size = len(text) + sum(os.path.getsize("%s/cells/%s.boc" % (where[h], h)) for h in cells)
    if size > a.size:
        raise SystemExit("%d bytes: too large" % size)
    with open(a.out + "/cases.jsonl", "w") as f:
        f.write(text)
    for h in cells:
        shutil.copy("%s/cells/%s.boc" % (where[h], h), a.out + "/cells/")
    print("%d cases, versions %s, %d bytes" % (len(out), sorted({c["gv"] for c in out}), size))


if __name__ == "__main__":
    main()
