#!/usr/bin/env python3
"""The codes most used on the TON mainnet with real accounts that run them.

  corpus.py --servers global.config.json --codes codes.json --out DIR [--accounts 3] [--names] [--small 6000]

`codes.json`: `usage.py --codes`. For every code: the state of `--accounts` of the accounts it names, as it is now, from the
public liteservers (`tools/replay/lite.py`), if the account still has the code; the code (its hash is the one asked for) and the
libraries that code and data refer to, those of the libraries too. `--names`: what tonapi.io calls the accounts and which
interfaces it finds in them (a request a second; only addresses from the chain are sent).

DIR/corpus.jsonl, a line per code, in the order of `codes.json`:
  {"rank", "hash", "wc", "tx", "ran", "split": [ran, external, tick-tock] where known, "gas", "accounts", "estimate", "share", "last", "code": base64, "cells", "library": whether the code cell is a
   reference to a library, "impl": hash of the code it stands for, "names", "interfaces", "addresses":
   [{"address", "balance", "lt", "data": base64, or "data_hash" and "data_size" if above --small bytes, "then": the day at the end of which it was so, if
   no account has the code now}], "libs": [hashes]}
or {..., "missing": why} if no account that runs it was found (the addresses then are the last ones the index saw).
DIR/libs.jsonl: {"hash", "boc"}, every library once. DIR/data/<hash>.boc: all the data cells. DIR/meta.json: the masterchain block, the
global version, the totals of `codes.json`. A second run asks only for what is not there."""
import argparse
import base64
import calendar
import json
import os
import socket
import struct
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "replay"))
from blocks import MC, MC_SHARD, global_version  # noqa: E402
from cells import LIBRARY, dict_items, parse, serialize  # noqa: E402
from collect import Tonapi, library_refs  # noqa: E402
from features import skip_address  # noqa: E402
from lite import Lite, LsError  # noqa: E402


def contents(state):
    """(status, balance, code, data) of an account state (block.tlb, `Account`)."""
    s = state.slice()
    if not s.uint(1):
        return "nonexist", 0, None, None
    skip_address(s, set(), "account")
    for _ in range(2):
        s.uint(8 * s.uint(3))
    if s.uint(3):
        s.uint(256)
    s.uint(32)
    if s.uint(1):
        s.grams()
    s.uint(64)
    balance = s.grams()
    s.maybe_ref()
    if not s.uint(1):
        return "frozen" if s.uint(1) else "uninit", balance, None, None
    if s.uint(1):
        s.uint(5)
    if s.uint(1):
        s.uint(2)
    return "active", balance, s.maybe_ref(), s.maybe_ref()


def size(root):
    seen, stack = set(), [root]
    while stack:
        c = stack.pop()
        if c.hash() not in seen:
            seen.add(c.hash())
            stack += c.refs
    return len(seen)


class Source:
    def __init__(self, servers, archive=None):
        self.servers, self.i, self.ls, self.api, self.days = servers, 0, None, Tonapi(), {}
        self.mc, self.archive = self.ask("masterchain_info"), Source(archive) if archive else self

    def ask(self, what, *args, tries=8):
        for attempt in range(tries):
            try:
                if self.ls is None:
                    self.ls = Lite(self.servers[self.i % len(self.servers)])
                return getattr(self.ls, what)(*args)
            except (OSError, socket.error, LsError, ValueError, struct.error) as e:
                err, self.ls = e, None
                self.i += 1
                time.sleep(min(attempt, 3))
        raise err

    def account(self, address, block=None):
        """The state cell or None. The code in it is checked by its hash later; the rest is what the server answers."""
        wc, h = address.split(":")
        if block is None:
            _, _, _, state = self.ask("account", self.mc, int(wc), bytes.fromhex(h))
            return parse(state)[0] if state else None
        try:
            _, _, _, state = self.archive.ask("account", block, int(wc), bytes.fromhex(h), tries=2)
        except (LsError, OSError):
            # no public liteserver keeps the state of that time
            _, _, _, state = self.api.account(block, int(wc), bytes.fromhex(h))
        return parse(state)[0] if state else None

    def before(self, day):
        """The last masterchain block of a day."""
        if day not in self.days:
            t = calendar.timegm(time.strptime(day, "%Y-%m-%d")) + 86400
            self.days[day] = self.archive.ask("lookup", MC, MC_SHARD, None, None, t)
        return self.days[day]

    def libs(self, roots, have):
        want = set()
        for r in roots:
            library_refs(r, want)
        used = set()
        while want:
            used |= want
            ask = sorted(want - set(have))
            for h, boc in (self.ask("libraries", self.mc, ask) if ask else {}).items():
                c = parse(boc)[0]
                if c.hash() != h:
                    raise ValueError("library hash")
                have[h] = c
            new = set()
            for h in want & set(have):
                library_refs(have[h], new)
            want = new - used
        return used


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--servers", required=True)
    ap.add_argument("--codes", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--accounts", type=int, default=3)
    ap.add_argument("--small", type=int, default=6000)
    ap.add_argument("--archive", help="which of the servers (0,1,...) keep the states of all times: for codes no account has now")
    ap.add_argument("--names", action="store_true")
    a = ap.parse_args()
    os.makedirs(a.out + "/data", exist_ok=True)
    asked = json.load(open(a.codes))
    top = asked.pop("top")
    servers = json.load(open(a.servers))["liteservers"]
    src = Source(servers, [servers[int(i)] for i in a.archive.split(",")] if a.archive else None)
    api = src.api
    old, libs = {}, {}
    if os.path.exists(a.out + "/corpus.jsonl"):
        old = {(c["hash"], c["wc"]): c for c in map(json.loads, open(a.out + "/corpus.jsonl"))}
    if os.path.exists(a.out + "/libs.jsonl"):
        libs = {bytes.fromhex(x["hash"]): parse(base64.b64decode(x["boc"]))[0] for x in map(json.loads, open(a.out + "/libs.jsonl"))}
    _, _, proof = src.ask("config_all", src.mc, 0)
    s = parse(proof)[0].refs[0].refs[-1].slice()
    s.uint(16)
    s.maybe_ref()
    s.uint(256)
    gv = global_version(s.next_ref())[0]
    out = []
    for i, c in enumerate(top):
        e = {"rank": i + 1, "hash": c["code"], "share": round(c["ran"] / asked["ran"], 6)}
        e.update({k: c[k] for k in ("wc", "tx", "ran", "split", "gas", "accounts", "estimate", "last")})
        was = old.get((c["code"], c["wc"]))
        if was and "missing" not in was and (was.get("names") is not None or not a.names):
            out.append(dict(was, **e))
            continue
        code, got = None, []
        # now, else at the end of the last day the index saw the code, or of the day before
        eve = time.strftime("%Y-%m-%d", time.gmtime(calendar.timegm(time.strptime(c["last"], "%Y-%m-%d")) - 86400))
        for address, then in [(x, d) for d in (None, c["last"], eve) for x in c["examples"]]:
            if got and got[-1][0].get("then") != then:
                break
            try:
                st = src.account(address, then and src.before(then))
            except (OSError, LsError, ValueError) as x:
                print(address, repr(x)[:150], file=sys.stderr)
                continue
            status, balance, co, data = contents(st) if st else ("nonexist", 0, None, None)
            if co is None or co.hash().hex() != c["code"]:
                continue
            code = co
            d = serialize(data) if data is not None else b""
            x = dict({"address": address.lower(), "balance": balance}, **({"then": then} if then else {}))
            if data is not None:
                h = data.hash().hex()
                open("%s/data/%s.boc" % (a.out, h), "wb").write(d)
                x.update({"data": base64.b64encode(d).decode()} if len(d) <= a.small else {"data_hash": h, "data_size": len(d)})
            got.append((x, data))
            if len(got) == a.accounts:
                break
        if code is None:
            e.update(missing="no account with this code among those of the index", addresses=[{"address": x.lower()} for x in c["examples"][:3]])
        else:
            used = src.libs([code] + [d for _, d in got if d is not None], libs)
            impl, n = code, 0
            while impl.special and impl.kind == LIBRARY and impl.data[1:33] in libs and n < 8:
                impl, n = libs[impl.data[1:33]], n + 1
            e.update(code=base64.b64encode(serialize(code)).decode(), cells=size(impl), library=bool(code.special and code.kind == LIBRARY),
                     impl=impl.hash().hex(), addresses=[x for x, _ in got], libs=sorted(h.hex() for h in used))
        if a.names:
            names, inter = [], []
            for x in e["addresses"][:2]:
                try:
                    r = api.get(x["address"], "accounts/")
                    names += [r["name"]] if r.get("name") else []
                    inter += [y for y in r.get("interfaces") or [] if y not in inter]
                except (OSError, ValueError, KeyError) as err:
                    print("tonapi", x["address"], repr(err)[:100], file=sys.stderr)
            e.update(names=sorted(set(names)), interfaces=inter)
        out.append(e)
        if i % 20 == 19:
            print(i + 1, "codes", flush=True)
    for path, rows in (("corpus.jsonl", out), ("libs.jsonl", [{"hash": h.hex(), "boc": base64.b64encode(serialize(c)).decode()} for h, c in sorted(libs.items())])):
        with open(a.out + "/" + path + ".tmp", "w") as f:
            f.writelines(json.dumps(x) + "\n" for x in rows)
        os.replace(a.out + "/" + path + ".tmp", a.out + "/" + path)
    json.dump(dict(asked, mc=src.mc[2], global_version=gv, collected=int(time.time())), open(a.out + "/meta.json", "w"))
    bad = [e["rank"] for e in out if "missing" in e]
    print("%d codes, %d without an account: %s; %d libraries; masterchain block %d, global version %d" % (len(out), len(bad), bad[:40], len(libs), src.mc[2], gv))


if __name__ == "__main__":
    main()
