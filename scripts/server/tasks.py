#!/usr/bin/env python3
"""The checks of a commit as tasks of scripts/server/dispatch.py, and the summary of their results.

    tasks.py check [VERSIONS]   > tasks.jsonl   the full check: unit tests, the opcode check, the oracle and
                                                the fuzz of every version in shards, the transactions
    tasks.py contracts [NAME..] > tasks.jsonl   contract-check of the examples (all, or those named)
    tasks.py proved [RANK..]    > tasks.jsonl   contract-check of the codes of tools/corpus that are proved, by their rank,
                                                with the data of a real account; `--share` prints their share of the runs
    tasks.py summary DIR                        the counts of a full check in DIR (dispatch.py --out)

The summary fails if a task is missing or failed, if the versions did not all run the same number of
cases, or if a shard's log has no summary line: a check that lost cases does not pass.
Estimates (seconds of one core) only order the queue: the longest first.
"""
import json, os, re, sys
from pathlib import Path

# TASKS_DIR: the working copy on the servers to run in, e.g. ws/wt/int (scripts/server/on.sh); default ws/tvm-lean
ENV = f'. $HOME/ws/env.sh; cd $HOME/{os.environ.get("TASKS_DIR", "ws/tvm-lean")} && '
FUZZ, TX_FUZZ = 8, 3000
# example -> code, estimate (docs/project/status.md), extra arguments
CONTRACTS = {
    "wallet3": ("wallet3", 310, ""), "wallet2": ("wallet2", 270, ""), "simple-wallet": ("simple-wallet", 210, ""),
    "simple-wallet-ext": ("simple-wallet-ext", 270, ""), "upgradable-wallet": (None, 230, ""),
    "highload-wallet": ("highload1", 770, ""), "highload-wallet-v2": ("highload2", 70, ""),
    "restricted-wallet": ("restricted1", 970, ""), "restricted-wallet2": ("restricted2", 2400, ""),
    "restricted-wallet3": ("restricted3", 2400, ""), "jetton-wallet": ("jetton.wallet", 3500, ""),
    "jetton-minter": ("jetton.minter", 1500, ""), "nft-collection": ("nft.collection", 1230, ""),
    "nft-item": ("nft.item", 2550, ""), "wallet4": ("wallet4", 2100, ""), "wallet5": ("wallet5", 8300, ""),
    "storage": ("storage", 1500, ""),
}


def emit(id, cmd, est, slots=1):
    print(json.dumps({"id": id, "cmd": ENV + cmd, "est": est, "slots": slots}))


def check(versions):
    T, X = ".lake/build/bin/tvm-lean-tests --no-progress --jobs 1", ".lake/build/bin/tvm-lean-tx-test"
    emit("unit", f"{T} --unit-only", 5)
    emit("opcode-check", ".lake/build/bin/tvm-lean-tests --opcode-check", 60)
    emit("tx-fuzz", f"{X} --fuzz {TX_FUZZ}", 300)
    for v in versions:
        emit(f"tx-v{v}", f"{X} --versions {v}", 400)
        for k in range(2):
            emit(f"oracle-v{v}-{k}", f"TVMLEAN_GLOBAL_VERSION={v} {T} --oracle-only --shard {k}/2", 240)
        for k in range(FUZZ):
            emit(f"fuzz-v{v}-{k}", f"TVMLEAN_GLOBAL_VERSION={v} {T} --fuzz-only --shard {k}/{FUZZ}", 340)


def contracts(names):
    for n in names or CONTRACTS:
        code, est, args = CONTRACTS[n]
        src = f"list:tools/txoracle/contracts.txt#{code}.code" if code else f"tools/contract-check/examples/{n}.boc"
        name = "".join(w.title() for w in n.split("-"))
        emit(f"cc-{n}", f"LEAN_NUM_THREADS=1 tools/contract-check/contract-check '{src}' tools/contract-check/examples/{n}.lean "
             f"--name {name} --out $HOME/ws/runs/cc-{os.path.basename(os.environ.get("TASKS_DIR", "tvm-lean"))}/{n}/Check.lean {args}", est, 2 if args else 1)


# rank in tools/corpus/corpus.jsonl -> the invariant's file under tools/contract-check
PROVED = {1: "examples/wallet5", 2: "examples/wallet4", 3: "corpus/highload-v3r1", 5: "corpus/jetton-governed", 6: "corpus/wallet-v3",
          10: "corpus/jetton-wallet-v1", 11: "corpus/jetton-v2", 12: "corpus/wallet-v3", 16: "corpus/highload-v2r2",
          24: "examples/highload-wallet-v2", 32: "examples/jetton-wallet", 73: "examples/nft-item"}


def proved(ranks, share=False):
    root = Path(__file__).resolve().parents[2] / "tools/corpus"
    codes = {r["rank"]: r for r in map(json.loads, (root / "corpus.jsonl").open())}
    libs = {r["hash"]: r["boc"] for r in map(json.loads, (root / "libs.jsonl").open())}
    ranks = ranks or list(PROVED)
    if share:
        print(f"{len(ranks)} codes, {100 * sum(codes[r]['share'] for r in ranks):.1f} % of the runs of the VM"); return
    out = f'$HOME/ws/runs/proved-{os.path.basename(os.environ.get("TASKS_DIR", "tvm-lean"))}'
    for r in ranks:
        c = codes[r]
        code, lib = (libs[c["impl"]], " --as-library") if c["library"] else (c["code"], "")
        emit(f"rank{r}", f"LEAN_NUM_THREADS=1 tools/contract-check/contract-check b64:{code} tools/contract-check/{PROVED[r]}.lean "
             f"--name Rank{r} --data b64:{c['addresses'][0]['data']} --out {out}/{r}/Check.lean --timeout 7000{lib}", 500 if r in (1, 3, 5, 11) else 120)


def summary(d):
    ok, per = True, {}
    for rc in sorted(Path(d).glob("*.rc")):
        i, code = rc.stem, rc.read_text().strip()
        log = rc.with_suffix(".log").read_text()
        if code != "0":
            ok = False; print(f"{i}: exit {code}")
        m = re.match(r"(oracle|fuzz|tx)-v(\d+)", i)
        if not m:
            continue
        n = (re.findall(rf"^suites=.* {m[1]}=(\d+) .*failures=(\d+)$", log, re.M) if m[1] != "tx"
             else re.findall(r"^tx: cases=(\d+) .*failures=(\d+)$", log, re.M))
        if not n:
            ok = False; print(f"{i}: no summary line"); continue
        c = per.setdefault(m[1], {}).setdefault(int(m[2]), [0, 0, 0])
        c[0] += int(n[-1][0]); c[1] += int(n[-1][1]); c[2] += 1
    for kind, vs in per.items():
        counts = {c[0] for c in vs.values()}
        print(f"{kind}: versions {min(vs)}..{max(vs)} ({len(vs)}), cases {sum(c[0] for c in vs.values())}, "
              f"failures {sum(c[1] for c in vs.values())}" + (f", {counts.pop()} a version" if len(counts) == 1 else ""))
        # the transaction cases depend on the version; those of the oracle and the fuzz do not
        if kind != "tx" and len({c[0] for c in vs.values()}) != 1:
            ok = False; print(f"{kind}: the versions ran different numbers of cases: {({v: c[0] for v, c in vs.items()})}")
        if any(c[1] for c in vs.values()) or len({c[2] for c in vs.values()}) != 1:
            ok = False
    print("check: OK" if ok and per else "check: FAILED")
    return 0 if ok and per else 1


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[:1] == ["check"]:
        check([int(x) for x in a[1].split(",")] if a[1:] else range(17))
    elif a[:1] == ["contracts"]:
        contracts(a[1:])
    elif a[:1] == ["proved"]:
        proved([int(x) for x in a[1:] if x != "--share"], "--share" in a)
    elif a[:1] == ["summary"] and a[1:]:
        sys.exit(summary(a[1]))
    else:
        sys.exit(__doc__)
