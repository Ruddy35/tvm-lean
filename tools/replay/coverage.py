#!/usr/bin/env python3
"""The outcomes a transaction can have by the C++ code, how many transactions of the whole history had each (the index of
`outcomes.py`), and how many of the cases replayed through C++ and the model do.

  coverage.py --index DIR --data DIR... [--model NAME]     a Markdown table

--index: the directory of `outcomes.py`; --data: the directories of `collect.py` after `cpp.py`; --model: where in each of
them the output of `tvm-lean-replay` is (a subdirectory, default `fast`). Lines are those of crypto/block/transaction.cpp
of the reference (ton @ 3d478cb)."""
import argparse
import base64
import collections
import glob
import json
import multiprocessing
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from blocks import MC  # noqa: E402
from cells import parse  # noqa: E402
from outcomes import KEYS, key_of  # noqa: E402

FAIL = {32: ("2138, 2148", "the action list is not a list"), 33: ("2157", "more than 255 actions"),
        34: ("2190, 2233", "an invalid or unsupported action"), 35: ("2796, 2798", "a message with another source"),
        36: ("2803", "a message to an invalid destination"), 37: ("2849-2991, 3069, 3223", "not enough Toncoin"),
        38: ("3006, 3229", "not enough extra currency"), 39: ("3032, 3084", "a message does not fit into a cell"),
        40: ("2887-2897", "a message too large, or no funds to pay for its cells"), 41: ("2398", "no such library"),
        42: ("2413", "a TVM exception while a library is changed"), 43: ("2403", "a library too large"),
        44: ("2815, 2996", "too many extra currencies"), 45: ("2782", "invalid extra flags of a message"),
        46: ("2362, 2365", "a library action not allowed (version 15)"), 47: ("3044, 3096", "messages too large together (version 15)"),
        50: ("2125", "the state exceeds the limits")}


def rows():
    """(group, name, lines, predicate on the key or None, predicate on the words of `features.py` or None)."""
    def k(**want):
        return lambda x: all(x[a] in b if isinstance(b, tuple) else x[a] == b for a, b in want.items())

    def w(rx):
        r = re.compile(rx)
        return lambda f: any(r.fullmatch(x) for x in f)
    out = [("compute phase skipped", n, ln, k(skipped_reason=n), None) for n, ln in (
        ("no_state", "1907"), ("bad_state", "1884, 1890, 1895, 1902, 1914, 1923"), ("no_gas", "1854, 1864, 1943"), ("suspended", "1878"))]
    out += [("action phase, code", "%d: %s" % (c, t), ln, k(action_result_code=c), None) for c, (ln, t) in FAIL.items()]
    out += [("action phase", "actions skipped (mode 2)", "2688", k(skipped=True), None),
            ("action phase", "code 34 while the list is read", "2190", k(action_result_code=34, action_valid=False), None)]
    out += [("bounce", n, ln, k(bounce=b), None) for n, b, ln in (("sent", "ok", "3503"), ("no funds", "nofunds", "3462"), ("negative funds", "negfunds", "never written"))]
    out += [("bounce", "after a failed action phase", "3375", lambda x: bool(x["bounce"]) and bool(x["action_result_code"]), None),
            ("bounce", "a bounced message in the new format", "3393", None, w("message: bounced, new format"))]
    out += [("account", "%s -> %s" % (a, b), ln, k(orig_status=a, end_status=b), None) for a, b, ln in (
        ("nonexist", "active", "2021"), ("nonexist", "uninit", "862"), ("nonexist", "nonexist", "3558"), ("uninit", "active", "2021"),
        ("uninit", "uninit", ""), ("uninit", "nonexist", "3558, 1096"), ("active", "frozen", "1106"), ("active", "nonexist", "2299"),
        ("active", "uninit", "2299, 3605"), ("frozen", "active", "1868"), ("frozen", "frozen", ""), ("frozen", "nonexist", "1096"), ("frozen", "uninit", "3605"))]
    out += [("account", "frozen by the storage phase", "1106", k(storage_status_change="frozen"), None),
            ("account", "deleted by the storage phase", "1092", k(storage_status_change="deleted"), None),
            ("account", "deleted by mode 32 (action phase)", "2298", k(action_status_change="deleted"), None),
            ("account", "due payment left by the storage phase", "1087", k(due=True), None),
            ("account", "due payment paid from the message", "1140", k(credit_due=True), None),
            ("account", "starts with a due payment", "283", None, w("account: due payment")),
            ("account", "anycast address", "1949", None, w("account: anycast"))]
    out += [("compute phase", "exit code %d%s" % (c, "" if ok else ", failed"), "", k(exit=c, compute_success=ok), None) for c, ok in (
        (-14, True), (-14, False), (-13, False), (1, True), (2, False), (3, False), (4, False), (5, False), (6, False), (7, False), (8, False), (9, False),
        (9, True), (10, False), (11, False), (12, False), (13, False), (14, False))]
    out += [("compute phase", "at least a million of gas", "", None, w("gas used >= 1000000")),
            ("compute phase", "precompiled contract (config 45)", "1955", None, w("precompiled"))]
    out += [("message", n, "", None, w(r)) for n, r in (
        ("internal with StateInit", "internal message with StateInit"), ("external with StateInit", "external message with StateInit"),
        ("StateInit with libraries", "message StateInit: libraries"), ("StateInit with tick-tock flags", "message StateInit: tick-tock.*"),
        ("StateInit with a fixed prefix length", "message StateInit: fixed prefix.*"), ("StateInit without code", "message StateInit: no code"),
        ("anycast destination", "message destination: anycast"), ("anycast source", "message source: anycast"), ("extra currencies", "message: extra currencies"),
        ("extra flags 1-3 (version 12)", "message: extra flags or IHR fee [123]"))]
    out += [("action", n, ln, None, w(r)) for n, ln, r in (
        ("SETCODE", "2337", "action: set code"), ("SETLIBCODE, CHANGELIB", "2351", "action: change library.*"),
        ("a message with extra currencies", "2960", "sent message: extra currencies"), ("a message with StateInit", "2712", "internal sent message with StateInit"),
        ("an external message out", "2738", "sent message: external"))]
    return out


def of_case(line):
    c = json.loads(line)
    return c["id"], c["gv"], c["cpp"], c.get("cpp_tx"), c.get("cpp_new"), key_of(parse(base64.b64decode(c["tx"]))[0], int(c["id"].split(":")[0])), c.get("feat", [])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--index", required=True)
    ap.add_argument("--data", nargs="+", required=True)
    ap.add_argument("--model", default="fast")
    ap.add_argument("--jobs", type=int, default=4)
    a = ap.parse_args()
    chain, vers = collections.Counter(), collections.defaultdict(set)
    R = rows()
    total = 0
    keys = collections.Counter()
    for line in open(a.index + "/scan.jsonl"):
        for v, key, n in json.loads(line)["counts"]:
            keys[v, json.dumps(key)] += n
    for (v, key), n in keys.items():
        x = dict(zip(KEYS, json.loads(key)))
        total += n
        for i, (_, _, _, p, _) in enumerate(R):
            if p and p(x):
                chain[i] += n
                vers[i].add(v)
    model, have, same, cpp, ex, seen, words, wex = {}, collections.Counter(), collections.Counter(), collections.Counter(), {}, set(), collections.Counter(), {}
    with multiprocessing.Pool(a.jobs) as pool:
        for d in a.data:
            for f in glob.glob("%s/%s/*.jsonl" % (d, a.model)):
                for line in open(f):
                    r = json.loads(line)
                    model[r["id"]] = (r.get("tx"), r.get("new"))
            for f in glob.glob(d + "/cases/*.jsonl"):
                for i_, gv, how, tx, new, key, feat in pool.imap_unordered(of_case, open(f), 50):
                    if i_ in seen:
                        continue
                    seen.add(i_)
                    x = dict(zip(KEYS, key))
                    m = model.get(i_)
                    for w in feat:
                        words[w] += 1
                        wex.setdefault(w, i_)
                    for i, (_, _, _, p, q) in enumerate(R):
                        if p(x) if p else q(feat):
                            have[i] += 1
                            cpp[i] += how == "same"
                            same[i] += m is not None and m == (tx, new)
                            if not p:
                                vers[i].add(gv)
                            if i not in ex or how == "same" and ex[i][1] != "same":
                                ex[i] = (i_, how)
    print("%d transactions in the index, %d replayed\n" % (total, len(seen)))
    print("| Outcome | C++ line | On the chain | Versions | Replayed | C++ = chain | model = C++ | Example |\n|---|---|---:|---|---:|---:|---:|---|")
    group = None
    for i, (g, n, ln, p, _) in enumerate(R):
        if g != group:
            print("| **%s** | | | | | | | |" % g)
            group = g
        vs = sorted(vers[i])
        print("| %s | %s | %s | %s | %d | %d | %d | %s |" % (n, ln, chain[i] if p else "", "%d-%d" % (vs[0], vs[-1]) if vs else "", have[i], cpp[i], same[i],
                                                   "`%s`" % ex[i][0] if i in ex else ""))
    print("\nWords of features.py:")
    for w, n in sorted(words.items()):
        print("%7d  %-70s %s" % (n, w, wex[w]))


if __name__ == "__main__":
    main()
