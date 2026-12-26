#!/usr/bin/env python3
"""Which contract codes the transactions of the TON mainnet run: how many transactions, how much gas and how many accounts
stand behind every code hash.

  usage.py --out DIR [--from 2025-01-01] [--to 2026-12-31] [--jobs 3] [--threads 8]     scan (goes on where it stopped)
  usage.py --out DIR --report [--top 200]                                                a table
  usage.py --out DIR --top 200 --codes codes.json                                        the codes and accounts for `corpus.py`

The source is the table `transactions` of the TON data in the AWS public blockchain data (as `tools/replay/outcomes.py`; a
public bucket, no key). It names the code hash of the account after a transaction only where it knows the state: the last
transaction of an account in a block. Every other transaction gets the code its account has elsewhere on the same day; what is
left without one is counted apart (`unknown`), as are the transactions of accounts without a code (`none`).

DIR/days/<day>.parquet: per code hash (`code`, 32 bytes; empty = unknown, one zero byte = no code) and workchain: `tx`,
`named` (the source names the code itself), `ran` (the compute phase ran), `ext`, `tt` (of these by an external message, by tick or tock), `gas`, `accounts` (different ones of the day),
`examples` (up to two accounts with the most transactions of the day and two with the latest). DIR/seen/<day>.parquet: the
accounts whose address ends in 7a, to estimate the number of different accounts over many days (1 of 256)."""
import argparse
import base64
import collections
import glob
import json
import multiprocessing
import os
import sys
import time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "replay"))
from outcomes import BUCKET, PREFIX, listing  # noqa: E402

COLUMNS = ["account", "lt", "block_workchain", "account_state_code_hash_after", "account_state_code_hash_before", "end_status",
           "orig_status", "compute_skipped", "compute_gas_used", "compute_gas_credit", "descr"]
_s3 = None


def fetch(name):
    global _s3
    import pyarrow as pa
    import pyarrow.compute as pc
    import pyarrow.fs as fs
    import pyarrow.parquet as pq
    if _s3 is None:
        _s3 = fs.S3FileSystem(anonymous=True, region="us-east-2")
    for attempt in range(6):
        try:
            t = pq.read_table(_s3.open_input_file(BUCKET + "/" + name), columns=COLUMNS)
            break
        except Exception:  # noqa: BLE001 (the network)
            if attempt == 5:
                raise
            time.sleep(3 * attempt + 1)
    code = pc.coalesce(t["account_state_code_hash_after"], t["account_state_code_hash_before"])
    bare = pc.and_(pc.not_equal(pc.fill_null(t["end_status"], "active"), "active"), pc.not_equal(pc.fill_null(t["orig_status"], "active"), "active"))
    ran = pc.and_(pc.is_valid(t["compute_skipped"]), pc.invert(pc.fill_null(t["compute_skipped"], True)))
    return pa.table({"account": t["account"], "lt": t["lt"], "wc": t["block_workchain"], "code": code, "bare": bare,
                     "ran": pc.cast(ran, pa.int64()), "ext": pc.cast(pc.and_(ran, pc.is_valid(t["compute_gas_credit"])), pa.int64()),
                     "tt": pc.cast(pc.and_(ran, pc.equal(pc.fill_null(t["descr"], "ord"), "tick_tock")), pa.int64()), "gas": pc.fill_null(t["compute_gas_used"], 0)})


def day(job):
    import pyarrow as pa
    import pyarrow.compute as pc
    import pyarrow.parquet as pq
    out, d, names, threads = job
    t0 = time.time()
    try:
        with ThreadPoolExecutor(threads) as ex:
            t = pa.concat_tables(ex.map(fetch, names))
    except Exception as e:  # noqa: BLE001 (left for the next run)
        return d, 0, "FAILED " + repr(e)[:200]
    # one account, one code a day (an account that changes its code is counted under one of them where the source is silent)
    known = t.filter(pc.is_valid(t["code"])).group_by("account").aggregate([("code", "max")])
    other = pc.take(known["code_max"], pc.index_in(t["account"], value_set=known["account"].combine_chunks()))
    code = pc.coalesce(t["code"], other)
    code = pc.if_else(pc.is_valid(code), code, pc.if_else(t["bare"], "none", "unknown"))
    t = pa.table({"account": t["account"], "lt": t["lt"], "wc": t["wc"], "code": code, "named": pc.cast(pc.is_valid(t["code"]), pa.int64()),
                  "ran": t["ran"], "ext": t["ext"], "tt": t["tt"], "gas": t["gas"]})
    by = t.group_by(["code", "wc", "account"]).aggregate([("lt", "count"), ("lt", "max"), ("named", "sum"), ("ran", "sum"), ("ext", "sum"), ("tt", "sum"), ("gas", "sum")])
    r = by.group_by(["code", "wc"]).aggregate([("lt_count", "sum"), ("named_sum", "sum"), ("ran_sum", "sum"), ("ext_sum", "sum"), ("tt_sum", "sum"), ("gas_sum", "sum"), ("account", "count")])
    ex = collections.defaultdict(list)
    for order, k in (("lt_count", 2), ("lt_max", 4)):
        s = by.select(["code", "wc", "account", order]).sort_by([(order, "descending")])
        # the first k of every code: ranks by running count, on the codes only
        n = collections.Counter()
        codes, wcs = s["code"].combine_chunks().dictionary_encode(), s["wc"].to_pylist()
        names_, idx = codes.dictionary.to_pylist(), codes.indices.to_pylist()
        for i, (c, w) in enumerate(zip(idx, wcs)):
            if n[c, w] < k:
                n[c, w] += 1
                a = s["account"][i].as_py()
                if a not in ex[names_[c], w] and len(ex[names_[c], w]) < 4:
                    ex[names_[c], w].append(a)
    raw = [{"none": b"\0", "unknown": b""}.get(c) if c in ("none", "unknown") else base64.b64decode(c) for c in r["code"].to_pylist()]
    res = pa.table({"code": pa.array(raw, pa.binary()), "wc": r["wc"], "tx": r["lt_count_sum"], "named": r["named_sum_sum"], "ran": r["ran_sum_sum"],
                    "ext": r["ext_sum_sum"], "tt": r["tt_sum_sum"], "gas": r["gas_sum_sum"], "accounts": r["account_count"],
                    "examples": pa.array([ex[c, w] for c, w in zip(r["code"].to_pylist(), r["wc"].to_pylist())], pa.list_(pa.string()))})
    s = by.filter(pc.ends_with(pc.utf8_lower(by["account"]), "7a")).select(["code", "account"])
    for k, x in (("seen", s), ("days", res)):
        pq.write_table(x, "%s/%s/%s.tmp" % (out, k, d), compression="zstd")
        os.replace("%s/%s/%s.tmp" % (out, k, d), "%s/%s/%s.parquet" % (out, k, d))
    return d, t.num_rows, "%d codes, %.0f s" % (len(res), time.time() - t0)


def scan(a):
    os.makedirs(a.out + "/days", exist_ok=True)
    os.makedirs(a.out + "/seen", exist_ok=True)
    lst = a.out + "/files.txt"
    if not os.path.exists(lst):
        names = [x for x in listing(PREFIX) if a.first <= x.split("date=")[1][:10] <= a.last]
        with open(lst + ".tmp", "w") as f:
            f.writelines(x + "\n" for x in names)
        os.replace(lst + ".tmp", lst)
    by = collections.defaultdict(list)
    for x in open(lst).read().split():
        d = x.split("date=")[1][:10]
        if a.first <= d <= a.last and not os.path.exists("%s/days/%s.parquet" % (a.out, d)):
            by[d].append(x)
    # an even sample of the days first, then finer ones: the scan can be stopped at any time
    every = sorted({x.split("date=")[1][:10] for x in open(lst).read().split()}, reverse=True)
    rank = {d: next(j for j, m in enumerate((64, 32, 16, 8, 4, 2, 1)) if i % m == 0) for i, d in enumerate(every)}
    t0, n = time.time(), 0
    with multiprocessing.get_context("spawn").Pool(a.jobs, maxtasksperchild=20) as pool:
        for i, (d, rows, note) in enumerate(pool.imap_unordered(day, [(a.out, d, by[d], a.threads) for d in sorted(sorted(by, reverse=True), key=rank.get)])):
            n += rows
            print(d, rows, note, "| %d of %d days, %d transactions, %d s" % (i + 1, len(by), n, time.time() - t0), flush=True)


def total(a):
    """{(code, wc): row} over the days of the period, and the number of days."""
    import pyarrow.parquet as pq
    rows, last, days = {}, {}, 0
    for f in sorted(glob.glob(a.out + "/days/*.parquet")):
        d = os.path.basename(f)[:10]
        if not a.first <= d <= a.last:
            continue
        days += 1
        for x in pq.read_table(f).to_pylist():
            k = x["code"], x["wc"]
            r = rows.setdefault(k, {"tx": 0, "named": 0, "ran": 0, "gas": 0, "days": 0, "most": 0, "split": [0, 0, 0]})
            for c in ("tx", "named", "ran", "gas"):
                r[c] += x[c]
            if x.get("ext") is not None:
                r["split"] = [r["split"][0] + x["ran"], r["split"][1] + x["ext"], r["split"][2] + x["tt"]]
            r["days"] += 1
            r["most"] = max(r["most"], x["accounts"])
            r["last"] = d
            # the newest first; two days' worth
            last[k] = (x["examples"] + [y for y in last.get(k, []) if y not in x["examples"]])[:8]
    seen = collections.defaultdict(set)
    for f in glob.glob(a.out + "/seen/*.parquet"):
        if a.first <= os.path.basename(f)[:10] <= a.last:
            t = pq.read_table(f)
            for c, w in zip(t["code"].to_pylist(), t["account"].to_pylist()):
                seen[c].add(w)
    for (c, w), r in rows.items():
        r["examples"] = last[c, w]
        n = len(seen.get(base64.b64encode(c).decode(), ()))
        r["accounts"] = max(256 * n, r["most"])
        r["estimate"] = 256 * n > r["most"]
    return rows, days


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--from", dest="first", default="2025-01-01")
    ap.add_argument("--to", dest="last", default="2026-12-31")
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--threads", type=int, default=8)
    ap.add_argument("--report", action="store_true")
    ap.add_argument("--top", type=int, default=200)
    ap.add_argument("--codes")
    a = ap.parse_args()
    if not (a.report or a.codes):
        return scan(a)
    rows, days = total(a)
    all_, codes = sum(r["tx"] for r in rows.values()), [(k, r) for k, r in rows.items() if len(k[0]) == 32]
    ran = sum(r["ran"] for r in rows.values())
    codes.sort(key=lambda x: (-x[1]["ran"], x[0]))
    none, unk = (sum(r["tx"] for k, r in rows.items() if k[0] == v) for v in (b"\0", b""))
    print("%d days, %d transactions, %d of them ran the VM; %d of accounts without code, %d with an unknown code; %d codes" % (
        days, all_, ran, none, unk, len(codes)))
    if a.codes:
        json.dump({"from": a.first, "to": max(r["last"] for r in rows.values()), "days": days, "transactions": all_, "ran": ran, "no_code": none, "unknown_code": unk, "codes": len(codes),
                   "top": [dict(r, code=k[0].hex(), wc=k[1]) for k, r in codes[:a.top]]}, open(a.codes, "w"), indent=0)
        return
    acc = 0
    for i, (k, r) in enumerate(codes[:a.top]):
        acc += r["ran"]
        print("%4d %s wc %2d %12d tx %5.2f%% sum %6.2f%% %14d gas %10d accounts%s, last %s" % (
            i + 1, k[0].hex(), k[1], r["ran"], 100 * r["ran"] / ran, 100 * acc / ran, r["gas"], r["accounts"], " (est.)" if r["estimate"] else "", r["last"]))


if __name__ == "__main__":
    main()
