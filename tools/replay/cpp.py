#!/usr/bin/env python3
"""The transactions of `collect.py` through the C++ transaction emulator (`libemulator.so`), against the chain.

  cpp.py --data DIR [--out DIR/cases] [--jobs 6] [era ...]

A record holds the account before its first transaction; the state before the next one is what C++ made of
the last, as far as its hash is the one the chain's transaction names. For every transaction with a known
state it writes to OUT/<era>.jsonl a case for `tvm-lean-replay` (Apps/Replay.lean): the inputs, the hashes of
the chain's transaction and new account, those of C++ or its error, and prints the counts by outcome.
The library: TVMLEAN_EMULATOR_LIB (see tools/txoracle/txoracle.py)."""
import argparse
import base64
import collections
import ctypes
import fileinput
import glob
import json
import multiprocessing
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "txoracle"))
from blocks import Transaction, config_param, differences, message_op, shard_account  # noqa: E402
from cells import dict_items, parse, serialize  # noqa: E402
from features import features  # noqa: E402

_lib, _data, _b64, _pre = None, None, {}, {}
VERB = 0  # what the VM log has: 0 only its end, 5 every step with the gas and the stack


def init(data):
    global _lib, _data
    import txoracle
    _lib, _data = txoracle.load(), data
    f = _lib.transaction_emulator_set_prev_blocks_info
    f.restype, f.argtypes = ctypes.c_bool, [ctypes.c_void_p, ctypes.c_char_p]


def cell_b64(h):
    if h is None:
        return None
    if h not in _b64:
        if len(_b64) > 400:
            _b64.clear()
        with open("%s/cells/%s.boc" % (_data, h), "rb") as f:
            _b64[h] = base64.b64encode(f.read())
    return _b64[h]


def precompiled(config):
    """The code hashes of configuration parameter 45."""
    if config not in _pre:
        with open("%s/cells/%s.boc" % (_data, config), "rb") as f:
            p = config_param(parse(f.read())[0], 45)
        s = p.slice() if p is not None else None
        _pre[config] = {k.to_bytes(32, "big").hex() for k, _ in dict_items(s.maybe_ref(), 256)} if s and s.uint(8) == 0xc0 else set()
    return _pre[config]


def emulate(case):
    lib = _lib
    em = lib.transaction_emulator_create(cell_b64(case["config"]), VERB)
    if not em:
        return {"success": False, "error": "cannot create the emulator (config)"}
    try:
        lib.transaction_emulator_set_unixtime(em, case["utime"])
        lib.transaction_emulator_set_lt(em, case["lt"])
        lib.transaction_emulator_set_rand_seed(em, case["seed"].encode())
        if case["libs"] and not lib.transaction_emulator_set_libs(em, cell_b64(case["libs"])):
            return {"success": False, "error": "cannot set the libraries"}
        if case["prev_blocks"] and not lib.transaction_emulator_set_prev_blocks_info(em, cell_b64(case["prev_blocks"])):
            return {"success": False, "error": "cannot set the previous blocks"}
        acc = case["account"].encode()
        if case["kind"] == "ord":
            p = lib.transaction_emulator_emulate_transaction(em, acc, case["msg"].encode())
        else:
            p = lib.transaction_emulator_emulate_tick_tock_transaction(em, acc, case["kind"] == "tock")
        res = json.loads(ctypes.string_at(p).decode())
        lib.string_destroy(p)
        return res
    finally:
        lib.transaction_emulator_destroy(em)


def run(line):
    r = json.loads(line)
    out, acc = [], parse(base64.b64decode(r["account"]))[0].refs[0]
    for i, b in enumerate(r["txs"]):
        cell = parse(base64.b64decode(b))[0]
        t = Transaction(cell)
        if acc is None or acc.hash() != t.old_hash:
            out.append({"era": r["era"], "gv": r["gv"], "cpp": "unknown state"})
            break
        case = {k: r[k] for k in ("era", "gv", "mc", "config", "libs", "prev_blocks", "utime", "seed", "block_lt")}
        op = message_op(t)
        case.update(id="%d:%s:%d" % (r["wc"], r["addr"], t.lt), lt=t.lt, kind=t.kind,
                    op="%s%s%s" % (op[0], " bounced" if op[1] else "", " %08x" % op[2] if op[2] is not None else ""),
                    account=base64.b64encode(serialize(shard_account(acc, t.prev_hash, t.prev_lt))).decode(),
                    msg=base64.b64encode(serialize(t.in_msg)).decode() if t.in_msg else "", tx=b,
                    tx_hash=cell.hash().hex(), new_hash=t.new_hash.hex())
        case["code"] = code_hash(acc)
        before, acc = acc, None
        if t.kind not in ("ord", "tick", "tock"):
            case["cpp"] = "not run: " + t.kind
            out.append(case)
            break
        res = emulate(case)
        if res.get("success"):
            tx = parse(base64.b64decode(res["transaction"]))[0]
            new = parse(base64.b64decode(res["shard_account"]))[0].refs[0]
            case["cpp_tx"], case["cpp_new"] = tx.hash().hex(), new.hash().hex()
            same_new = new.hash() == t.new_hash
            case["cpp"] = "same" if tx.hash() == cell.hash() and same_new else "differs"
            if case["cpp"] != "same":
                case["cpp_boc"] = res["transaction"]
                case["diff"] = {k: list(v) for k, v in differences(cell, tx).items()}
            if same_new:
                acc = new
        else:
            case["cpp"] = "error"
            case["cpp_error"] = ("not accepted, exit code %s" % res.get("vm_exit_code") if res.get("external_not_accepted")
                                 else res.get("error"))
        case["feat"] = features(cell, before, t.in_msg, parse(base64.b64decode(res["actions"]))[0] if res.get("actions") else None)
        if case["code"] in precompiled(case["config"]):
            case["feat"].append("precompiled")
        if case["cpp"] != "same" and res.get("vm_log"):
            case["vm_log_end"] = res["vm_log"][-600:]
        case["lt_block"] = t.lt - t.lt % 1000000 == r["block_lt"]
        out.append(case)
    return out


def code_hash(acc):
    """The hash of the code of an account, None if it has none."""
    s = acc.slice()
    if not s.uint(1):
        return None
    s.uint(2)
    if s.uint(1):
        s.uint(s.uint(5))
    s.uint(8 + 256)
    for _ in range(2):
        s.uint(8 * s.uint(3))
    # storage_used of old accounts has public_cells, storage_info of new ones an extra: both are read in the model;
    # here the state is found from the end: the code is the first reference of an active account
    active = [r for r in acc.refs]
    return active[0].hash().hex() if active else None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", required=True)
    ap.add_argument("--out")
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("eras", nargs="*")
    a = ap.parse_args()
    out = a.out or a.data + "/cases"
    os.makedirs(out, exist_ok=True)
    files = collections.defaultdict(list)
    for p in sorted(glob.glob(a.data + "/records/*.jsonl")):
        files[os.path.basename(p).split(".")[0]].append(p)
    total = collections.Counter()
    with multiprocessing.Pool(a.jobs, init, (a.data,)) as pool:
        for era, paths in sorted(files.items()):
            if a.eras and era not in a.eras:
                continue
            n, diffs, seen = collections.Counter(), collections.Counter(), set()
            with fileinput.input(paths) as f, open("%s/%s.jsonl" % (out, era), "w") as g:
                for cases in pool.imap(run, f, 4):
                    for c in cases:
                        if c.get("id") in seen:
                            continue
                        if "id" in c:
                            seen.add(c["id"])
                            g.write(json.dumps(c) + "\n")
                        n[c["cpp"]] += 1
                        if c["cpp"] == "differs":
                            diffs[" ".join(k for k in c["diff"] if k not in ("new_hash", "prev_hash"))] += 1
                        elif c["cpp"] == "error":
                            diffs[c["cpp_error"]] += 1
            total += n
            print("%-12s %5d  %s" % (era, sum(n.values()), "  ".join("%s=%d" % x for x in sorted(n.items()))), flush=True)
            for k, v in diffs.most_common(12):
                print("      %4d  %s" % (v, k), flush=True)
    print("total", dict(total))


if __name__ == "__main__":
    main()
