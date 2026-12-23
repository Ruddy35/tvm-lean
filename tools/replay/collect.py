#!/usr/bin/env python3
"""Real transactions of the TON mainnet with everything their execution depends on.

  collect.py --servers global.config.json --out DIR --plan plan.json [--threads 4] [--seed 1]

The source is the public liteservers of the global configuration; the ones that keep all blocks and
states ("archive") answer for any block since 2019. Nothing is trusted: a block has the hash its
masterchain block gives, an account state the hash of the transaction's own `state_update`, a
configuration comes from its key block.

`plan.json`: [{"era": name, "from": seqno, "to": seqno, "points": n, "accounts": k, "mc_every": j,
"elections": e, "rare": r, "scan": b}]: `n` masterchain blocks of [from, to) at random; at each, a shard block with
transactions, `k` of its accounts (different operations first) and all their transactions in the block; at
every `j`-th, the masterchain block itself (tick-tock); `e` more blocks with messages to the elector. `r` more points look at `b`
consecutive shard blocks each and take the accounts whose transactions end in a way seen less than three times
in the era (`outcome`: statuses, exit and action codes, bounce), so that the rare ones come in.
{"era": name, "at": [[wc, shard, seqno, lt, key], ...]}: the accounts of these blocks with a transaction of that lt and
outcome (`outcomes.py`, which finds them in an index of the whole history).

`--part i/n`: the i-th of n processes that share the plan and DIR (the reading of blocks is most of the work).

DIR/records/<era>.<i>.jsonl: one record per account and block,
  {"era", "block": [wc, shard, seqno, root, file], "mc": seqno of the masterchain block referred to, "gv",
   "utime", "block_lt", "seed", "config", "libs", "prev_blocks", "wc", "addr",
   "account": ShardAccount before the first transaction (base64), "txs": [transaction cells (base64)]}
where config, libs and prev_blocks are hashes of cells in DIR/cells/<hash>.boc (libs and prev_blocks may be
null: prev_blocks if nothing in the code can read them)."""
import argparse
import base64
import collections
import fcntl
import json
import os
import random
import sys
import tempfile
import threading
import time
import traceback
import urllib.error
import urllib.request
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from blocks import (MC, MC_SHARD, Block, Transaction, config_param, describe, global_version, message_op,  # noqa: E402
                    shard_account, shards_of, vm_stack_entry_prev_blocks)
from cells import LIBRARY, Builder, Cell, dict_build, parse, serialize  # noqa: E402
from lite import Lite, LsError  # noqa: E402
from outcomes import matches  # noqa: E402

ACCOUNT_NONE = Builder().uint(0, 1).cell()


def library_refs(root, out):
    """The hashes of the library cells under `root`."""
    seen, stack = set(), [root]
    while stack:
        c = stack.pop()
        if c.hash() in seen:
            continue
        seen.add(c.hash())
        if c.special and c.kind == LIBRARY:
            out.add(c.data[1:33])
        stack += c.refs


# PREVMCBLOCKS, PREVKEYBLOCK, PREVMCBLOCKS_100; GETPARAM 13; GETPARAMLONG 13
PREV_BLOCKS = ["111110000011010000", "1111100000101101", "111110001000000100001101"]


def may_read_prev_blocks(roots, limit=4000):
    """Whether there is an instruction that takes c7[13] at any bit of the cells under `roots`. The previous blocks are 32
    queries, and few contracts look at them; one that does and is missed here shows as a difference between C++ and the
    chain."""
    seen, stack = set(), list(roots)
    while stack and len(seen) < limit:
        c = stack.pop()
        if id(c) in seen:
            continue
        seen.add(id(c))
        if c.nbits >= 16:
            bits = bin(1 << 8 * len(c.data) | int.from_bytes(c.data, "big"))[3:]
            if any(p in bits for p in PREV_BLOCKS):
                return True
        stack += c.refs
    return False


def library_path(proof, have):
    """The dictionary of the public libraries as far as a proof of the masterchain state shows it, for the versions before 4,
    where a look-up is charged for every cell on its way (`VmState::load_library`, crypto/vm/vm.cpp): the libraries of `have`
    at their places, an empty cell for everything else."""
    s = parse(proof)[0].refs[0].refs[2].slice()
    s.uint(128)
    for _ in range(2):
        s.grams()
        s.maybe_ref()

    def copy(c):
        if c.special:
            return have.get(c.data[2:34]) or Builder().cell()
        return have.get(c.hash()) or Cell(c.data, c.nbits, [copy(r) for r in c.refs])
    root = s.maybe_ref()
    return copy(root) if root is not None else None


def outcome(tx):
    """What a transaction did, as far as it is told without its state: the key of the search for rare ones."""
    d = describe(tx.cell)
    code = d.get("compute.exit_code")
    return (d["kind"], d["orig_status"], d["end_status"], d.get("storage.status", 0), d.get("credit.due") is not None,
            d.get("compute.skipped"), code if code is None or -32 < code < 100 else "own", d.get("compute.msg_state", 0),
            d.get("action.code"), d.get("action.status", 0), d.get("action.skipped", 0) > 0,
            d.get("action.special", 0) > 0, d.get("bounce"), d["destroyed"])


class Tonapi:
    """The liteserver queries of tonapi.io, without a key: one request in 1.2 s, of all the processes on this machine
    together. For blocks and states the public archive liteservers do not hold (from the end of October 2026 to the day
    before today)."""

    def __init__(self):
        self.lock = open(os.path.join(tempfile.gettempdir(), "replay-tonapi.lock"), "a+")
        self.threads = threading.Lock()

    def get(self, path, api="liteserver/"):
        with self.threads:
            for attempt in range(4):
                fcntl.flock(self.lock, fcntl.LOCK_EX)
                try:
                    time.sleep(max(0.0, min(1.2, os.fstat(self.lock.fileno()).st_mtime + 1.2 - time.time())))
                    os.utime(self.lock.fileno())
                finally:
                    fcntl.flock(self.lock, fcntl.LOCK_UN)
                try:
                    req = urllib.request.Request("https://tonapi.io/v2/" + api + path,
                                                 headers={"User-Agent": "python", "Accept": "application/json"})
                    with urllib.request.urlopen(req, timeout=30) as r:
                        return json.loads(r.read())
                except urllib.error.HTTPError as e:
                    if e.code != 429 or attempt == 3:
                        raise ConnectionError("tonapi: %d" % e.code)
                    time.sleep(10 * (attempt + 1))

    @staticmethod
    def name(b):
        return "(%d,%016x,%d,%s,%s)" % (b[0], b[1] % (1 << 64), b[2], b[3].hex(), b[4].hex())

    def block(self, b):
        return bytes.fromhex(self.get("get_block/" + self.name(b))["data"])

    def lookup(self, wc, shard, seqno):
        r = self.get("(%d,%016x,%d)" % (wc, shard % (1 << 64), seqno), "blockchain/blocks/")
        return wc, shard, seqno, bytes.fromhex(r["root_hash"]), bytes.fromhex(r["file_hash"])

    def account(self, b, wc, addr):
        r = self.get("get_account_state/%d:%s?target_block=%s" % (wc, addr.hex(), self.name(b)))
        return None, None, None, bytes.fromhex(r["state"])


class Collector:
    def __init__(self, servers, out, interval):
        self.servers, self.out, self.interval = servers, out, interval
        self.local, self.lock = threading.local(), threading.Lock()
        self.next, self.ids, self.cfg, self.prev, self.keyinfo = 0, {}, {}, {}, {}
        self.clients, self.tonapi, self.seen = [], Tonapi(), collections.Counter()
        os.makedirs(out + "/cells", exist_ok=True)
        os.makedirs(out + "/records", exist_ok=True)

    def ls(self):
        if not hasattr(self.local, "ls"):
            with self.lock:
                s = self.servers[self.next % len(self.servers)]
                self.next += 1
                self.local.ls = Lite(s, min_interval=self.interval)
                self.clients.append(self.local.ls)
        return self.local.ls

    def save(self, cell):
        h = cell.hash().hex()
        p = "%s/cells/%s.boc" % (self.out, h)
        if not os.path.exists(p):
            t = "%s.%d" % (p, threading.get_ident())
            with open(t, "wb") as f:
                f.write(serialize(cell))
            os.replace(t, p)
        return h

    def mc_id(self, seqno):
        if seqno not in self.ids:
            self.ids[seqno] = self.ls().lookup(MC, MC_SHARD, seqno=seqno)
        return self.ids[seqno]

    def ask(self, what, *args):
        """A query of the liteservers, of tonapi if they do not hold the block or its state."""
        try:
            return getattr(self.ls(), what)(*args)
        except LsError as e:
            if "gc'd" in e.msg or "not in db" in e.msg:
                return getattr(self.tonapi, what)(*args)
            raise

    def load(self, id_):
        return Block(self.ask("block", id_), id_)

    def config(self, mc):
        """(hash, global version, key block seqno) of the configuration in the state after the masterchain block `mc`."""
        if mc not in self.keyinfo:
            b = self.load(self.mc_id(mc))
            self.keyinfo[mc] = mc if b.key_block else b.prev_key_seqno
        key = self.keyinfo[mc]
        if key not in self.cfg:
            if key == 0:
                root = self.zerostate_config(mc)
            else:
                root = self.load(self.mc_id(key)).config()
            self.cfg[key] = (self.save(root), global_version(root)[0])
        return self.cfg[key] + (key,)

    def zerostate_config(self, mc):
        """The configuration before the first key block, from the state after `mc`: a Merkle proof of
        `McStateExtra` (`masterchain_state_extra#cc26 shard_hashes config:ConfigParams ...`)."""
        _, _, proof = self.ls().config_all(self.mc_id(mc), 0)
        state = parse(proof)[0].refs[0]
        extra = state.refs[-1]
        s = extra.slice()
        if s.uint(16) != 0xcc26:
            raise ValueError("not a masterchain state extra")
        s.maybe_ref()
        s.uint(256)
        return s.next_ref()

    def prev_blocks(self, mc, key, gv):
        """c7[13] in the state after the masterchain block `mc` (None before version 4)."""
        if gv < 4:
            return None
        if (mc, gv >= 9) not in self.prev:
            last = [self.mc_id(s) for s in range(mc, max(mc - 16, -1), -1)]
            hundreds = [self.mc_id(s) for s in range(mc // 100 * 100, -1, -100)[:16]] if gv >= 9 else None
            self.prev[mc, gv >= 9] = self.save(vm_stack_entry_prev_blocks(last, self.mc_id(key), hundreds))
        return self.prev[mc, gv >= 9]

    def libs(self, mc, roots, gv):
        want, have, missing, proofs = set(), {}, set(), []
        for r in roots:
            library_refs(r, want)
        while want:
            try:
                got = self.ls().libraries(self.mc_id(mc), sorted(want), proofs)
            except LsError as e:
                if "gc'd" not in e.msg:
                    raise
                # no public source has the state: the libraries of the last block (their contents have the hash asked
                # for; one published or removed since then would show as a difference between C++ and the chain)
                got = self.ls().libraries(self.ls().masterchain_info(), sorted(want))
            missing |= want - set(got)
            new = set()
            for h, boc in got.items():
                c = parse(boc)[0]
                if c.hash() != h:
                    raise ValueError("library hash")
                have[h] = c
                library_refs(c, new)
            want = new - set(have) - missing
        if have and gv < 4 and len(proofs) == 1:
            return self.save(library_path(proofs[0], have))
        d = dict_build({int.from_bytes(h, "big"): (lambda b, c=c: b.add_ref(c)) for h, c in have.items()}, 256)
        return self.save(d) if d else None

    def account(self, blk, addr, tx):
        """The `ShardAccount` before the transaction `tx`, the first of the account in the block."""
        _, _, _, state = self.ask("account", blk.prev_of(addr), blk.wc, addr)
        acc = parse(state)[0] if state else ACCOUNT_NONE
        if acc.hash() != tx.old_hash:
            raise ValueError("the account state is not the one the transaction starts from")
        return shard_account(acc, tx.prev_hash, tx.prev_lt)

    def records(self, era, blk, picked):
        """The records of the accounts `picked` [(address, transactions)] of a block."""
        mc = blk.master_ref[1] if blk.not_master else blk.prev[0][1]
        if blk.not_master:
            self.ids[mc] = (MC, MC_SHARD, mc, blk.master_ref[2], blk.master_ref[3])
        cfg_hash, gv, key = self.config(mc)
        out = []
        for addr, txs in picked:
            acc = self.account(blk, addr, txs[0])
            code = acc.refs[0].refs + [t.in_msg for t in txs if t.in_msg]
            libs = self.libs(mc, [acc] + [t.in_msg for t in txs if t.in_msg], gv)
            if libs:
                with open("%s/cells/%s.boc" % (self.out, libs), "rb") as f:
                    code += parse(f.read())
            prev = self.prev_blocks(mc, key, gv) if may_read_prev_blocks(code) else None
            out.append({"era": era, "block": [blk.wc, blk.shard, blk.seqno, blk.id[3].hex(), blk.id[4].hex()], "mc": mc,
                        "gv": gv, "utime": blk.utime, "block_lt": blk.start_lt, "seed": blk.rand_seed.hex(),
                        "config": cfg_hash, "libs": libs, "prev_blocks": prev, "wc": blk.wc, "addr": addr.hex(),
                        "account": base64.b64encode(serialize(acc)).decode(),
                        "txs": [base64.b64encode(serialize(t.cell)).decode() for t in txs]})
        return out

    @staticmethod
    def transactions(blk):
        return [(a, [Transaction(c) for c in cs]) for a, cs in blk.accounts()]

    @staticmethod
    def pick(rng, accs, k, limit=12):
        """`k` accounts, different first operations first."""
        accs = [a for a in accs if len(a[1]) <= limit]
        rng.shuffle(accs)
        seen, first, rest = set(), [], []
        for a in accs:
            op = message_op(a[1][0])
            (rest if op in seen else first).append(a)
            seen.add(op)
        return (first + rest)[:k]

    def shard_point(self, era, rng, mc, k):
        """`k` accounts of a shard block with transactions at or before the masterchain block `mc`."""
        shards = [s for s in shards_of(self.ls().shards(self.mc_id(mc))) if s[0] == 0]
        id_ = rng.choice(shards)
        for _ in range(400):
            if id_[2] == 0:
                return []
            blk = self.load(id_)
            accs = self.transactions(blk)
            if accs:
                return self.records(era, blk, self.pick(rng, accs, k))
            id_ = rng.choice(blk.prev_ids())
        return []

    def rare_point(self, era, rng, mc, scan):
        """Accounts of `scan` shard blocks before the masterchain block `mc` with outcomes seen less than three times."""
        out = []
        id_ = rng.choice([s for s in shards_of(self.ls().shards(self.mc_id(mc))) if s[0] == 0])
        for _ in range(scan):
            if id_[2] == 0:
                break
            blk = self.load(id_)
            picked = []
            for a in self.transactions(blk):
                keys = [(era,) + outcome(t) for t in a[1]]
                with self.lock:
                    if len(a[1]) <= 12 and any(self.seen[k] < 3 for k in keys):
                        self.seen.update(keys)
                        picked.append(a)
            if picked:
                out += self.records(era, blk, picked)
            id_ = rng.choice(blk.prev_ids())
        return out

    def at_point(self, era, rng, block, wants):
        """The accounts of `block` (wc, shard, seqno) with a transaction [lt, key] of `wants`; if key is null (a random
        transaction), four others of a workchain block too."""
        wc, shard, seqno = block
        try:
            id_ = self.ls().lookup(wc, shard, seqno=seqno)
        except LsError as e:
            if "not in db" not in e.msg and "not found" not in e.msg:
                raise
            id_ = self.tonapi.lookup(wc, shard, seqno)
        blk = self.load(id_)
        picked, accs = [], self.transactions(blk)
        for lt, key in wants:
            found = [a for a in accs if len(a[1]) <= 400 and any(
                t.lt == lt and (key is None or matches(t.cell, wc, key)) for t in a[1])]
            if not found:
                print("NOT FOUND", era, block, lt, key, flush=True)
            picked += [a for a in found[:1] if a[0] not in [b[0] for b in picked]]
        if wc == 0 and any(key is None for _, key in wants):
            picked += [a for a in self.pick(rng, accs, 5) if a[0] not in [b[0] for b in picked]][:4]
        return self.records(era, blk, picked)

    def mc_point(self, era, mc):
        blk = self.load(self.mc_id(mc))
        return self.records(era, blk, [a for a in self.transactions(blk) if len(a[1]) <= 12])

    def election_point(self, era, rng, mc):
        """A masterchain block with a message to the elector, in the time of the elections before the end of the
        current validator set."""
        with open("%s/cells/%s.boc" % (self.out, self.config(mc)[0]), "rb") as f:
            cfg = parse(f.read())[0]
        p15, p34 = config_param(cfg, 15).slice(), config_param(cfg, 34).slice()
        _, start, end = p15.uint(32), p15.uint(32), p15.uint(32)
        p34.uint(8 + 32)
        until = p34.uint(32)
        lo, hi = until - start, until - end
        if hi - lo > 4000:
            lo += 600
        id_ = self.ls().lookup(MC, MC_SHARD, utime=rng.randrange(lo, max(lo + 1, hi - 60)))
        for i in range(300):
            blk = self.load(id_ if i == 0 else self.mc_id(id_[2] + i))
            accs = [a for a in self.transactions(blk) if any(t.kind == "ord" for t in a[1]) and len(a[1]) <= 12]
            if accs:
                return self.records(era, blk, accs)
        return []


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--servers", required=True)
    ap.add_argument("--index", default="14,15", help="which liteservers of the file (they must be archive ones)")
    ap.add_argument("--out", required=True)
    ap.add_argument("--plan", required=True)
    ap.add_argument("--threads", type=int, default=4)
    ap.add_argument("--interval", type=float, default=0.05, help="least time between two queries of a connection, s")
    ap.add_argument("--seed", default="1")
    ap.add_argument("--part", default="0/1")
    ap.add_argument("--start", type=int, default=0, help="leave out the first points (of a run that was stopped)")
    a = ap.parse_args()
    part, parts = (int(x) for x in a.part.split("/"))
    servers = json.load(open(a.servers))["liteservers"]
    col = Collector([servers[int(i)] for i in a.index.split(",")], a.out, a.interval)
    jobs = []
    for e in json.load(open(a.plan)):
        rng = random.Random("%s %s" % (a.seed, e["era"]))
        at = collections.defaultdict(list)
        for wc, shard, seqno, lt, key in e.get("at", []):
            at[wc, shard, seqno].append((lt, key))
        jobs += [(e["era"], "at", b, w) for b, w in at.items()]
        for i in range(e.get("points", 0)):
            mc = rng.randrange(e["from"], e["to"])
            jobs.append((e["era"], "shard", mc, e.get("accounts", 4)))
            if e.get("mc_every") and i % e["mc_every"] == 0:
                jobs.append((e["era"], "mc", mc, 0))
        for _ in range(e.get("rare", 0)):
            jobs.append((e["era"], "rare", rng.randrange(e["from"], e["to"]), e.get("scan", 50)))
        for _ in range(e.get("elections", 0)):
            jobs.append((e["era"], "elections", rng.randrange(e["from"], e["to"]), 0))
    wlock, count = threading.Lock(), [0, 0, 0]

    def run(job):
        era, what, mc, k = job
        rng = random.Random("%s %s" % (a.seed, job))
        try:
            recs = (col.shard_point(era, rng, mc, k) if what == "shard" else col.mc_point(era, mc) if what == "mc"
                    else col.at_point(era, rng, mc, k) if what == "at" else col.rare_point(era, rng, mc, k) if what == "rare" else col.election_point(era, rng, mc))
        except (LsError, ConnectionError, ValueError, IndexError, AttributeError) as e:
            with wlock:
                count[2] += 1
                print("FAILED", job, repr(e), traceback.extract_tb(e.__traceback__)[-1][1:3], flush=True)
            return
        with wlock:
            with open("%s/records/%s.%d.jsonl" % (a.out, era, part), "a") as f:
                for r in recs:
                    f.write(json.dumps(r) + "\n")
            count[0] += 1
            count[1] += sum(len(r["txs"]) for r in recs)
            if count[0] % 20 == 0:
                print("%d of %d points, %d transactions, %d failed, %d queries" % (
                    count[0], len(jobs), count[1], count[2], sum(c.calls for c in col.clients)), flush=True)
    random.Random(a.seed).shuffle(jobs)
    jobs = jobs[part::parts][a.start:]
    with ThreadPoolExecutor(a.threads) as ex:
        list(ex.map(run, jobs))
    print("done: %d points, %d transactions, %d failed" % tuple(count))


if __name__ == "__main__":
    main()
