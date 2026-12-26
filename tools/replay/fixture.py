#!/usr/bin/env python3
"""One small case for every rare outcome, added to the fixture of `tvm-lean-replay --check`.

  fixture.py --fixture fixtures/replay --size 3900000 [--model fast] DIR...

DIR are data directories of `collect.py` after `cpp.py` (and `tvm-lean-replay`, its output in DIR/<model>). From the cases on
which C++, the model and the chain agree it takes the smallest one of every word: the outcomes of `coverage.py`, the words of
`features.py`. The bulk of a case is its configuration, mostly the validators: the case gets a small one instead (without
the parameters of BIG, shared by the cases of a version where possible), and is taken only if C++ gives the hashes of the
chain with it too. Needs TVMLEAN_EMULATOR_LIB."""
import argparse
import base64
import collections
import glob
import json
import multiprocessing
import os
import shutil
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cpp  # noqa: E402
from cells import dict_build, dict_items, parse, serialize  # noqa: E402
from coverage import of_case, rows  # noqa: E402
from outcomes import KEYS  # noqa: E402
from sample import KEEP  # noqa: E402

# the validator sets, the suspended addresses, the proposals' and the bridges' parameters
BIG = {9, 10, 11, 28, 32, 33, 34, 35, 36, 37, 39, 44, 71, 72, 73, 79, 81, 82}


def words(line):
    i, _, how, tx, new, key, feat = of_case(line)
    x = dict(zip(KEYS, key))
    c = json.loads(line)
    w = {"%s: %s" % (g, n) for g, n, _, p, q in rows() if (p(x) if p else q(feat))}
    w |= {f for f in feat if not f.startswith("actions: ")}
    w |= {"exit code %s" % x["exit"]}
    return i, how, (tx, new), len(c["account"]) + len(c["msg"]), sorted(w)


def slim(root, keep=()):
    items = {k: (lambda b, v=v: b.add_ref(v.cell.refs[v.ref])) for k, v in dict_items(root, 32) if k not in BIG or k in keep}
    return dict_build(items, 32)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--fixture", required=True)
    ap.add_argument("--size", type=int, default=3900000)
    ap.add_argument("--model", default="fast")
    ap.add_argument("--max-version", type=int, default=16)
    ap.add_argument("--most", type=int, default=60000, help="the largest account and message of a case, base64")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--slow", type=int, default=400, help="ms of the model, more is left out")
    ap.add_argument("data", nargs="+")
    a = ap.parse_args()
    old = [json.loads(x) for x in open(a.fixture + "/cases.jsonl")]
    have, best = {c["id"] for c in old}, {}
    count = collections.Counter()
    with multiprocessing.Pool(a.jobs) as pool:
        for d in a.data:
            model = {}
            for f in glob.glob("%s/%s/*.jsonl" % (d, a.model)):
                for line in open(f):
                    r = json.loads(line)
                    model[r["id"]] = ((r.get("tx"), r.get("new")), r["ms"])
            for f in glob.glob(d + "/cases/*.jsonl"):
                for n, (i, how, res, size, ws) in enumerate(pool.imap(words, open(f), 50)):
                    count.update(ws)
                    m = model.get(i)
                    if how != "same" or m is None or m[0] != res or m[1] > a.slow or size > a.most:
                        continue
                    for w in ws:
                        best.setdefault(w, []).append((size, i, d, f, n))
                        if len(best[w]) > 40:
                            best[w] = sorted(best[w])[:12]
    # the rarest words first; a case taken for one covers its others
    covered, todo = set(), []
    for w in sorted(best, key=lambda w: count[w]):
        todo.append((w, sorted(best[w])[:12]))
    lines = collections.defaultdict(set)
    for _, xs in todo:
        for _, _, _, f, n in xs:
            lines[f].add(n)
    text = {}
    for f, ns in lines.items():
        for n, line in enumerate(open(f)):
            if n in ns:
                text[f, n] = line
    cells, shared, new, left = {}, collections.defaultdict(list), [], []
    cpp.init(a.data[0])
    size = sum(os.path.getsize(p) for p in glob.glob(a.fixture + "/cells/*")) + os.path.getsize(a.fixture + "/cases.jsonl")
    for w, xs in todo:
        if w in covered:
            continue
        for _, i, d, f, n in xs:
            c = json.loads(text[f, n])
            if i in have or c["gv"] > a.max_version:
                continue
            cpp._data = d
            own = parse(open("%s/cells/%s.boc" % (d, c["config"]), "rb").read())[0]
            tries = [x for x in shared[c["gv"]]] + [slim(own)] + ([slim(own, {44})] if "suspended" in w else [])
            for conf in tries:
                h = conf.hash().hex()
                cpp._b64[h] = cells.get(h) or base64.b64encode(serialize(conf))
                res = cpp.emulate(dict(c, config=h))
                if res.get("success"):
                    tx = parse(base64.b64decode(res["transaction"]))[0]
                    acc = parse(base64.b64decode(res["shard_account"]))[0].refs[0]
                    if (tx.hash().hex(), acc.hash().hex()) == (c["tx_hash"], c["new_hash"]):
                        break
            else:
                continue
            if h not in cells:
                cells[h] = cpp._b64[h]
                shared[c["gv"]].append(conf)
            e = {k: c[k] for k in KEEP}
            e.update(config=h, covers=words(text[f, n])[4])
            more = sum(os.path.getsize("%s/cells/%s.boc" % (d, x)) for x in (c["libs"], c["prev_blocks"]) if x)
            new.append((e, d))
            size += len(json.dumps(e)) + 1 + more
            covered |= set(e["covers"])
            have.add(i)
            break
        else:
            left.append((w, count[w]))
    size += sum(len(x) * 3 // 4 for x in cells.values())
    print("%d words, %d cases added, %d configurations, %d bytes; not covered: %s" % (len(best), len(new), len(cells), size, left))
    print("no case small and fast enough where all agree:", sorted(set(count) - set(best)))
    if size > a.size:
        raise SystemExit("too large")
    with open(a.fixture + "/cases.jsonl", "a") as f:
        f.writelines(json.dumps(e) + "\n" for e, _ in new)
    for h, b in cells.items():
        open("%s/cells/%s.boc" % (a.fixture, h), "wb").write(base64.b64decode(b))
    for e, d in new:
        for x in (e["libs"], e["prev_blocks"]):
            if x:
                shutil.copy("%s/cells/%s.boc" % (d, x), a.fixture + "/cells/")


if __name__ == "__main__":
    main()
