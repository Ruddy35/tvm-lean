#!/usr/bin/env python3
"""What the transactions of the whole history of the TON mainnet ended in: exact counts, and where to find an
example of every outcome.

  outcomes.py --out DIR [--threads 24] [--from 2019-11-15] [--to 2026-12-31] [--quota 30]     scan (goes on where it stopped)
  outcomes.py --out DIR --report                                                              counts by phase
  outcomes.py --out DIR --sample plan.json --era NAME --from DAY --to DAY [--count 1000] [--tick-tock 0.1]   random transactions
  outcomes.py --out DIR --plan plan.json [--per-key 3] [--versions 0,1] [--skip old-plan.json]  a plan for collect.py: examples of every key

The source is the table `transactions` of the TON data in the AWS public blockchain data (a public bucket, no key:
s3://aws-public-blockchain/v1.1/ton/, Parquet, a directory per day): of its 71 columns only the small ones that tell
the outcome are read, about 3 bytes a transaction. It is an index, not a source of truth: `collect.py` takes the
transactions it points at from the chain itself and checks their hashes.

DIR/scan.jsonl: per file {"file", "rows", "counts": [[version, key, n]], "examples": [[version, key, workchain,
shard, seqno, mc seqno, lt]], "max": {column: the largest value}}, where key is the values of KEYS below; at most
`--quota` examples of a key in a version, 4 of a file."""
import argparse
import collections
import json
import os
import random
import re
import sys
import threading
import time
import urllib.parse
import urllib.request
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from blocks import describe  # noqa: E402

BUCKET, PREFIX = "aws-public-blockchain", "v1.1/ton/transactions/"
URL = "https://%s.s3.us-east-2.amazonaws.com/" % BUCKET

# the first masterchain block of every global version, the UTC day it was made
VERSIONS = [(0, 0, "2019-11-15"), (1, 2908199, "2020-03-24"), (0, 2908415, "2020-03-24"), (1, 2908451, "2020-03-24"),
            (2, 3127942, "2020-04-08"), (4, 34875663, "2023-12-20"), (5, 35865387, "2024-02-03"), (6, 36746858, "2024-03-16"),
            (7, 37375729, "2024-04-18"), (8, 39939169, "2024-08-24"), (9, 44891369, "2025-02-13"), (10, 47557457, "2025-05-07"),
            (11, 49524026, "2025-07-04"), (12, 53939517, "2025-11-13"), (13, 59015496, "2026-04-03"), (14, 71304031, "2026-06-05"),
            (15, 81421436, "2026-07-22"), (16, 100571446, "2026-10-22"), (17, 103190381, "2026-11-03"), (18, 107801649, "2026-11-25")]

KEYS = ["descr", "is_tock", "orig_status", "end_status", "destroyed", "credit_first", "storage_status_change", "due", "credit_due",
        "skipped_reason", "exit", "compute_success", "compute_msg_state_used", "compute_account_activated", "external",
        "action_result_code", "action_status_change", "action_valid", "action_no_funds", "skipped", "special", "bounce", "wc"]
COLUMNS = ["descr", "is_tock", "orig_status", "end_status", "destroyed", "credit_first", "storage_status_change", "storage_fees_due",
           "credit_due_fees_collected", "skipped_reason", "compute_exit_code", "compute_success", "compute_msg_state_used",
           "compute_account_activated", "compute_gas_credit", "action_result_code", "action_status_change", "action_valid",
           "action_no_funds", "action_skipped_actions", "action_spec_actions", "bounce", "block_workchain"]
WHERE = ["block_workchain", "block_shard", "block_seqno", "mc_block_seqno", "lt"]


def key_of(cell, wc):
    """The key (KEYS) of a transaction from the chain."""
    d = describe(cell)
    tt = d["kind"] in ("tick", "tock")
    status, change = ["uninit", "frozen", "active", "nonexist"], {0: "unchanged", 2: "frozen", 3: "deleted", None: None}
    code, run, act = d.get("compute.exit_code"), "compute.success" in d, "action.success" in d

    def flag(k, there=run):
        return bool(d[k]) if there else None
    return ["tick_tock" if tt else d["kind"], d["kind"] == "tock" if tt else None, status[d["orig_status"]], status[d["end_status"]],
            bool(d.get("destroyed")), bool(d["credit_first"]) if "credit_first" in d else None, change[d.get("storage.status")],
            bool(d.get("storage.due")), bool(d.get("credit.due")),
            {None: None, 0: "no_state", 1: "bad_state", 2: "no_gas"}.get(d.get("compute.skipped"), "suspended"),
            99 if run and not -32 <= code < 64 else code, flag("compute.success"), flag("compute.msg_state"), flag("compute.activated"),
            d.get("compute.gas_credit") is not None, d.get("action.code"), change[d.get("action.status")], flag("action.valid", act),
            flag("action.no_funds", act), d.get("action.skipped", 0) > 0, d.get("action.special", 0) > 0,
            {None: None, "ok": "ok", "no funds": "nofunds", "negative": "negfunds"}[d.get("bounce")], wc]


FIELDS = {"compute_gas_used": "compute.gas_used", "compute_vm_steps": "compute.steps", "action_tot_actions": "action.total",
          "action_msgs_created": "action.messages", "action_tot_msg_size_cells": "action.cells", "storage_fees_due": "storage.due",
          "credit_due_fees_collected": "credit.due"}


def matches(cell, wc, key):
    """Whether a transaction has the key; a key may also be ["exit", code], ["max", column, value] or ["acc", address]."""
    if key[0] == "exit":
        return describe(cell).get("compute.exit_code") == key[1]
    if key[0] == "acc":
        return cell.slice().peek(260) & (1 << 256) - 1 == int(key[1], 16)
    return key_of(cell, wc) == key if key[0] != "max" else describe(cell).get(FIELDS[key[1]]) == key[2]


def listing(prefix):
    tok = None
    while True:
        q = {"list-type": "2", "prefix": prefix}
        if tok:
            q["continuation-token"] = tok
        x = urllib.request.urlopen(URL + "?" + urllib.parse.urlencode(q), timeout=60).read().decode()
        for m in re.finditer(r"<Contents><Key>([^<]*)</Key>.*?<Size>(\d+)</Size>", x):
            if int(m[2]):
                yield m[1]
        m = re.search(r"<NextContinuationToken>([^<]*)", x)
        if not m:
            return
        tok = m[1]


def version_of_mc(seqno):
    return [v for v, s, _ in VERSIONS if s <= seqno][-1]


class Scan:
    def __init__(self, a):
        import pyarrow.fs as fs
        self.s3 = fs.S3FileSystem(anonymous=True, region="us-east-2")
        self.a, self.lock, self.have = a, threading.Lock(), collections.Counter()
        self.days = {d for _, _, d in VERSIONS}
        self.rng = random.Random(1)

    def file(self, name):
        import pyarrow as pa
        import pyarrow.compute as pc
        import pyarrow.parquet as pq
        day = name.split("date=")[1][:10]
        change = day in self.days
        pf = pq.ParquetFile(self.s3.open_input_file(BUCKET + "/" + name), pre_buffer=True)
        meta, names = pf.metadata, pf.schema_arrow.names
        top = {}
        for i in range(meta.num_row_groups):
            for c in FIELDS:
                st = meta.row_group(i).column(names.index(c)).statistics
                if st is not None and st.has_min_max and st.max is not None:
                    top[c] = max(top.get(c, 0), st.max)
        counts, examples = collections.Counter(), []
        for g in range(meta.num_row_groups):
            t = pf.read_row_group(g, columns=COLUMNS + (["mc_block_seqno"] if change else []))
            code = t["compute_exit_code"].combine_chunks()
            own = pc.or_(pc.less(code, -32), pc.greater_equal(code, 64))
            pos = {c: pc.greater(pc.coalesce(t[c], 0), 0) for c in ("storage_fees_due", "credit_due_fees_collected",
                                                                      "action_skipped_actions", "action_spec_actions")}
            cols = [t["descr"], t["is_tock"], t["orig_status"], t["end_status"], t["destroyed"], t["credit_first"],
                    t["storage_status_change"], pos["storage_fees_due"], pos["credit_due_fees_collected"], t["skipped_reason"],
                    pc.if_else(own, pa.scalar(99, pa.int32()), code), t["compute_success"], t["compute_msg_state_used"],
                    t["compute_account_activated"], pc.is_valid(t["compute_gas_credit"]), t["action_result_code"],
                    t["action_status_change"], t["action_valid"], t["action_no_funds"], pos["action_skipped_actions"],
                    pos["action_spec_actions"], t["bounce"], t["block_workchain"]]
            cols += [pa.array([version_of_mc(x) if x is not None else -1 for x in t["mc_block_seqno"].to_pylist()], pa.int32()) if change
                     else pa.repeat(pa.scalar([v for v, _, d in VERSIONS if d <= day][-1], pa.int32()), t.num_rows)]
            k = pa.table(cols, names=KEYS + ["version"]).append_column("row", pa.array(range(t.num_rows), pa.int64()))
            r = k.group_by(KEYS + ["version"]).aggregate([("row", "count"), ("row", "min"), ("row", "max"), ("row", "mean")]).to_pylist()
            where = None
            for x in r:
                key, v = [x[c] for c in KEYS], x["version"]
                ks = (v, json.dumps(key))
                counts[ks] += x["row_count"]
                with self.lock:
                    want = min(4, self.a.quota - self.have[ks], x["row_count"])
                    self.have[ks] += max(0, want)
                if want <= 0:
                    continue
                if where is None:
                    where = pf.read_row_group(g, columns=WHERE)
                rows = [x["row_min"], x["row_max"]][:want]
                if want > 2:
                    # two more, looked for from random places on
                    cond = None
                    for c in KEYS + ["version"]:
                        e = pc.is_null(k[c]) if x[c] is None else pc.equal(pc.coalesce(k[c], pa.scalar(x[c], k[c].type)), pa.scalar(x[c], k[c].type)) \
                            if k[c].null_count == 0 else pc.and_(pc.is_valid(k[c]), pc.coalesce(pc.equal(k[c], pa.scalar(x[c], k[c].type)), False))
                        cond = e if cond is None else pc.and_(cond, e)
                    idx = pc.indices_nonzero(cond).to_pylist()
                    rows = self.rng.sample(idx, want)
                for i in rows:
                    examples.append([v, key] + [where[c][i].as_py() for c in WHERE])
        return {"file": name, "rows": meta.num_rows, "counts": [[v, json.loads(k), n] for (v, k), n in counts.items()],
                "examples": examples, "max": top}

    def run(self):
        path = self.a.out + "/scan.jsonl"
        done = set()
        if os.path.exists(path):
            for line in open(path):
                r = json.loads(line)
                done.add(r["file"])
                for e in r["examples"]:
                    self.have[e[0], json.dumps(e[1])] += 1
        lst = self.a.out + "/files.txt"
        if not os.path.exists(lst):
            with open(lst + ".tmp", "w") as f:
                f.writelines(x + "\n" for x in listing(PREFIX))
            os.replace(lst + ".tmp", lst)
        files = [x for x in open(lst).read().split() if x not in done and self.a.first <= x.split("date=")[1][:10] <= self.a.last]
        # mixed, so that the examples of a key come from different times
        self.rng.shuffle(files)
        t0, n = time.time(), [0, 0, 0]
        with open(path, "a") as out, ThreadPoolExecutor(self.a.threads) as ex:
            def one(name):
                for attempt in range(4):
                    try:
                        r = self.file(name)
                        break
                    except Exception as e:  # noqa: BLE001 (the network; the file is named and left for the next run)
                        err = e
                        time.sleep(3 * attempt + 1)
                else:
                    print("FAILED", name, repr(err)[:200], flush=True)
                    n[2] += 1
                    return
                with self.lock:
                    out.write(json.dumps(r) + "\n")
                    out.flush()
                    n[0] += 1
                    n[1] += r["rows"]
                    if n[0] % 200 == 0:
                        print("%d of %d files, %d transactions, %d failed, %d s" % (n[0], len(files), n[1], n[2], time.time() - t0), flush=True)
            list(ex.map(one, files))
        print("done: %d files, %d transactions, %d failed, %d s" % (n[0], n[1], n[2], time.time() - t0))


def report(out):
    by, total = collections.defaultdict(collections.Counter), collections.Counter()
    vers = set()
    for line in open(out + "/scan.jsonl"):
        for v, key, n in json.loads(line)["counts"]:
            k = dict(zip(KEYS, key))
            vers.add(v)
            total[v] += n
            by["kind", k["descr"] + (" tock" if k["is_tock"] else "")][v] += n
            by["status", "%s -> %s" % (k["orig_status"], k["end_status"])][v] += n
            for c in ("destroyed", "due", "credit_due", "compute_msg_state_used", "compute_account_activated", "external", "skipped", "special"):
                if k[c]:
                    by["flag", c][v] += n
            by["storage", str(k["storage_status_change"])][v] += n
            by["compute skipped", str(k["skipped_reason"])][v] += n
            by["exit code", "%s%s" % ("own" if k["exit"] == 99 else k["exit"], " failed" if k["compute_success"] is False else "")][v] += n
            by["action code", "%s%s%s" % (k["action_result_code"], " no funds" if k["action_no_funds"] else "", " invalid" if k["action_valid"] is False else "")][v] += n
            by["action status", str(k["action_status_change"])][v] += n
            by["bounce", "%s%s" % (k["bounce"], " after a failed action phase" if k["bounce"] and k["action_result_code"] else "")][v] += n
    vs = sorted(vers)
    print("%-46s %13s " % ("", "all") + " ".join("%10s" % ("v%d" % v) for v in vs))
    print("%-46s %13d " % ("transactions", sum(total.values())) + " ".join("%10d" % total[v] for v in vs))
    for (a, b), c in sorted(by.items(), key=lambda x: (x[0][0], -sum(x[1].values()))):
        print("%-46s %13d " % (a + ": " + b, sum(c.values())) + " ".join("%10d" % c[v] for v in vs))


def plan(a):
    """At most `--per-key` examples of every key in every version, four times as many of a key with less than 200
    transactions in the version."""
    vs = {int(v) for v in a.versions.split(",")} if a.versions else None
    skip = {json.dumps(x[:4]) for p in a.skip for e in json.load(open(p)) for x in e.get("at", [])}
    found, count = collections.defaultdict(list), collections.Counter()
    for line in open(a.out + "/scan.jsonl"):
        for v, key, n in json.loads(line)["counts"]:
            count[v, json.dumps(key)] += n
        for v, key, wc, shard, seqno, _mc, lt in json.loads(line)["examples"]:
            if vs is None or v in vs:
                found[v, json.dumps(key)].append((random.Random(lt).random(), [wc, shard, seqno, lt, key]))
    eras = collections.defaultdict(list)
    for (v, key), xs in found.items():
        xs = [x for _, x in sorted(xs, key=lambda x: x[0])]
        eras["v%d-rare" % v] += [x for x in xs[:a.per_key * (4 if count[v, key] < 200 else 1)] if json.dumps(x[:4]) not in skip]
    json.dump([{"era": e, "at": x} for e, x in sorted(eras.items())], open(a.plan, "w"))
    print({e: len(x) for e, x in sorted(eras.items())}, sum(map(len, eras.values())))


def sample(a):
    """`--count` random transactions of the days [--from, --to], an entry of the plan (added to it, if the file exists):
    a part `--tick-tock` of them tick-tock ones, as many others of the masterchain, the rest of the workchain, where most
    of the masterchain's are the same few messages to the elector. With `--exit CODE` all that end with the exit code."""
    import pyarrow.compute as pc
    import pyarrow.fs as fs
    import pyarrow.parquet as pq
    s3, rng = fs.S3FileSystem(anonymous=True, region="us-east-2"), random.Random(a.era)
    vs = {int(v) for v in a.versions.split(",")} if a.versions else None
    files = [x for x in open(a.out + "/files.txt").read().split() if a.first <= x.split("date=")[1][:10] <= a.last]
    files = rng.sample(files, len(files) if a.exit is not None else min(len(files), 300))

    def one(name):
        pf = pq.ParquetFile(s3.open_input_file(BUCKET + "/" + name), pre_buffer=True)
        out = []
        for g in range(pf.metadata.num_row_groups) if a.exit is not None else [rng.randrange(pf.metadata.num_row_groups)]:
            t = pf.read_row_group(g, columns=WHERE + ["descr", "compute_exit_code"])
            o, w = pc.equal(t["descr"], "ord"), pc.equal(t["block_workchain"], 0)
            strata = [(pc.and_(o, w), 1 - 2 * a.tick_tock), (pc.and_(o, pc.invert(w)), a.tick_tock), (pc.invert(o), a.tick_tock)]
            if a.exit is not None:
                strata = [(pc.coalesce(pc.equal(t["compute_exit_code"], a.exit), False), 1)]
            for mask, part in strata:
                idx = pc.indices_nonzero(mask).to_pylist()
                rng.shuffle(idx)
                n = part * a.count / len(files)
                for i in idx[:int(n) + (rng.random() < n % 1)] if a.exit is None else idx:
                    wc, shard, seqno, mc, lt = (t[c][i].as_py() for c in WHERE)
                    if vs is None or version_of_mc(mc) in vs:
                        out.append([wc, shard, seqno, lt, None if a.exit is None else ["exit", a.exit]])
        return out
    with ThreadPoolExecutor(a.threads) as ex:
        at = [x for xs in ex.map(one, files) for x in xs]
    p = json.load(open(a.sample)) if os.path.exists(a.sample) else []
    json.dump(p + [{"era": a.era, "at": at}], open(a.sample, "w"))
    print(a.era, len(files), "files,", len(at), "transactions")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--threads", type=int, default=24)
    ap.add_argument("--from", dest="first", default="2019-11-15")
    ap.add_argument("--to", dest="last", default="2026-12-31")
    ap.add_argument("--quota", type=int, default=30)
    ap.add_argument("--report", action="store_true")
    ap.add_argument("--plan")
    ap.add_argument("--sample")
    ap.add_argument("--era")
    ap.add_argument("--count", type=int, default=1000)
    ap.add_argument("--tick-tock", type=float, default=0.1)
    ap.add_argument("--exit", type=int)
    ap.add_argument("--per-key", type=int, default=3)
    ap.add_argument("--versions")
    ap.add_argument("--skip", nargs="*", default=[])
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    if a.report:
        return report(a.out)
    if a.sample:
        return sample(a)
    if a.plan:
        return plan(a)
    Scan(a).run()


if __name__ == "__main__":
    sys.exit(main())
