"""What is given of a contract to its author of rules: a package.

    python3 tools/pipeline/prepare.py CODE DATA OUT [--state FILE | --balance N --address A --now T] [--seconds S] [--no-standard] [--no-map]

CODE and DATA as `contract-check` takes them (a BOC file, `b64:...`, `list:...`). OUT gets code.boc, data.boc, contract.json, the listing of the
instructions (listing.txt), the cells of the data (data.txt), the behaviour map (map.md, map.json) and the page of the general questions
(standard.md, standard.json); and cost.json, what each step took. Nothing here depends on the author or on what the contract is meant to do."""
from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gates  # noqa: E402
import runs  # noqa: E402

ROOT = gates.ROOT


def cells(c: runs.Cell, path="data") -> list[str]:
    n = len(c.bits)
    h = "".join("%x" % int(c.bits[i:i + 4], 2) for i in range(0, n - n % 4, 4)) + (" b" + c.bits[n - n % 4:] if n % 4 else "")
    out = ["%s: %d bits, %d references: x{%s}" % (path, n, len(c.refs), h)]
    for i, r in enumerate(c.refs):
        out += cells(r, "%s.%d" % (path, i))
    return out[:400]


def measured(cmd: list[str], env: dict) -> tuple[str, dict]:
    """The output of a command; its exit status, seconds, and the memory of the largest of its processes."""
    t0 = time.time()
    with tempfile.TemporaryFile("w+") as f:
        p = subprocess.Popen(cmd, cwd=ROOT, env=env, stdout=f, stderr=subprocess.DEVNULL)
        _, status, use = os.wait4(p.pid, 0)
        p.returncode = os.waitstatus_to_exitcode(status)
        f.seek(0)
        return f.read(), {"exit": p.returncode, "seconds": round(time.time() - t0, 1), "GB": round(use.ru_maxrss / 2 ** 20, 1)}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("code")
    ap.add_argument("data")
    ap.add_argument("out", type=Path)
    ap.add_argument("--balance", type=int, default=10 * runs.TON)
    ap.add_argument("--address", default="0:" + "11" * 32)
    ap.add_argument("--now", type=int, default=1_790_000_000)
    ap.add_argument("--state", type=Path, help="a file with `address`, `balance_nano` and `block_time` of the account, instead of those three")
    ap.add_argument("--gv", type=int, default=13, help="the global version of the runs (the proofs are of every one)")
    ap.add_argument("--seconds", type=int, default=600, help="for the map, and for the general questions, each")
    ap.add_argument("--no-standard", action="store_true")
    ap.add_argument("--no-map", action="store_true")
    a = ap.parse_args()
    if a.state:
        s = json.loads(a.state.read_text())
        a.address, a.balance, a.now = s["address"], int(s["balance_nano"]), int(s["block_time"])
    cost, t0 = {}, time.time()
    a.out.mkdir(parents=True, exist_ok=True)
    code, data = gates.boc(a.code), gates.boc(a.data)
    (a.out / "code.boc").write_bytes(code)
    (a.out / "data.boc").write_bytes(data)
    (a.out / "contract.json").write_text(json.dumps({"balance": a.balance, "address": a.address, "now": a.now, "gv": a.gv}))
    c = gates.Contract(code, data, a.balance, a.address, a.now, a.gv)
    with tempfile.TemporaryDirectory(dir=a.out) as d:
        places = gates.listing(c, Path(d))
    lines, last = [], None
    for p in places:
        here = (tuple(p["path"]), p.get("proc"))
        if here != last:
            lines.append("-- cell %s%s" % ("/".join(map(str, p["path"])) or "root", "" if p.get("proc") is None else ", method %d%s" % (
                p["proc"], {0: " (internal messages)", -1: " (external messages)", -2: " (tick-tock)"}.get(p["proc"], " (a get-method: no message runs it)"))))
        last = here
        lines.append("%s:%d %s" % ("/".join(map(str, p["path"])) or "root", p["bit"], p["instr"]))
    (a.out / "listing.txt").write_text("\n".join(lines) + "\n")
    (a.out / "listing.json").write_text(json.dumps(places))
    cost["listing"] = {"seconds": round(time.time() - t0, 1), "instructions": len(places)}
    (a.out / "data.txt").write_text("\n".join(cells(runs.of_boc(data))) + "\n")
    env = dict(os.environ)
    if not a.no_map:
        w = a.out / "map.work"
        out, cost["map"] = measured([str(ROOT / "tools/contract-map/contract-map"), str(a.out / "code.boc"), "--name", "Contract", "--out", str(w), "--lang", "en", "--seconds", str(a.seconds)], env)
        for ext in ("md", "json"):
            if (w / ("Contract." + ext)).exists():
                shutil.copy(w / ("Contract." + ext), a.out / ("map." + ext))
        print("map:", (out.strip().splitlines() or ["failed"])[-3:][0][:200])
        shutil.rmtree(w, ignore_errors=True)
    if not a.no_standard:
        w = a.out / "standard.work"
        out, cost["standard"] = measured([str(ROOT / "tools/contract-check/contract-check"), str(a.out / "code.boc"), "--standard", "--name", "Contract", "--out", str(w / "Contract.lean"), "--timeout", str(a.seconds)], env)
        for ext in ("md", "json"):
            if (w / ("Contract.standard." + ext)).exists():
                shutil.copy(w / ("Contract.standard." + ext), a.out / ("standard." + ext))
        print("standard:", (out.strip().splitlines() or ["failed"])[-1][:200])
        shutil.rmtree(w, ignore_errors=True)
    for k in ("map", "standard"):
        if k in cost:
            cost[k]["bytes"] = (a.out / (k + ".md")).stat().st_size if (a.out / (k + ".md")).exists() else 0
    (a.out / "cost.json").write_text(json.dumps(cost))
    # the author must not learn from a path what the contract is called here, or whether it is sound
    for x in a.out.glob("*.*"):
        if x.suffix in (".md", ".txt", ".json"):
            t = x.read_text()
            for d in {str(a.out), str(a.out.resolve())}:
                t = t.replace(d + "/", "")
            x.write_text(t)
            if a.out.name in t or a.out.resolve().parent.name + "/" in t:
                sys.exit("%s names the place of the package: %s" % (x, a.out))
    print("package:", ", ".join(sorted(x.name for x in a.out.iterdir())))
    return 0


if __name__ == "__main__":
    sys.exit(main())
