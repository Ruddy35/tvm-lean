#!/usr/bin/env python3
"""A queue of checks over several servers, some of which may vanish (spot instances).

    dispatch.py --servers servers.txt --tasks tasks.jsonl --out DIR [--lost 180] [--poll 10]

servers.txt: a line `<name> <slots> <address>` per server, `#` comments. The address is an ssh host
(an alias of ~/.ssh/config) or `local:DIR` (commands run here, in DIR: for tests). The file is read
again at every poll: a server may be added or taken out while the queue runs.
tasks.jsonl: a JSON object per line: `id` (unique, a file name), `cmd` (shell, run in ~/ws/tvm-lean of
the server), `est` (seconds, the longest first; optional), `slots` (default 1).

A task runs detached on its server (`~/ws/q/<queue>/<id>/`: log, pid, rc; the queue is named after DIR, so
several may share the servers, each killing only what is left of its own), so that a lost connection does not
stop it, and at a low priority (nice 10), so that work done on the server by hand goes first. A server that does not answer for `--lost` seconds is lost: its tasks go back to the queue, and
if it comes back what it still runs of them is killed. A task whose process is gone without an exit
status (a reboot), or was killed (137, 143: out of memory, preemption), is run again, at most
`MAX_TRIES` times. Any other exit status is a result, never run again. The log and the status of a
finished task are copied to DIR/<id>.log and DIR/<id>.rc at once, so a server lost later loses nothing;
a dispatcher started again on the same DIR goes on from there (`state.json`: what runs where).
Exit status: 0 only if every task finished with 0.
"""
import argparse, json, os, re, shlex, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

MAX_TRIES = 5
Q = "$HOME/ws/q"  # + "/<name of the queue>", set in `main`


def run(addr: str, script: str, timeout: int = 40):
    """The script's output on the server, or None if the server does not answer."""
    if addr.startswith("local:"):
        d = addr[6:]
        if not Path(d).is_dir():
            return None
        cmd, env = ["bash", "-s"], dict(os.environ, HOME=d)
    else:
        cmd = ["ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=20", "-o", "ServerAliveInterval=10", addr, "bash -s"]
        env = None
    try:
        # the last line tells a complete answer from a connection cut in the middle
        r = subprocess.run(cmd, input=script + "\necho; echo __END__\n", capture_output=True, text=True,
                           errors="replace", timeout=timeout, env=env)
    except subprocess.TimeoutExpired:
        return None
    return r.stdout[: r.stdout.rindex("\n__END__")] if r.stdout.rstrip().endswith("__END__") else None


# kills the task of the directory `$1` with all it started: found by a variable of their environment, since a program may put
# its children in sessions of their own (contract_check.py does)
KILL = """killtask() { for f in $(grep -slzx "DISPATCH_TASK=$1" /proc/[0-9]*/environ); do p=${f#/proc/}; kill -9 ${p%/environ} 2>/dev/null; done; }
"""


def start(addr: str, t: dict):
    d = f"{Q}/{t['id']}"
    # `rc` appears only when it is complete
    body = f"cd $HOME/ws/tvm-lean && ({t['cmd']}\n) > {d}/log 2>&1; echo $? > {d}/rc.tmp; mv {d}/rc.tmp {d}/rc"
    return run(addr, KILL + f"killtask {d}; rm -rf {d}; mkdir -p {d}\nDISPATCH_TASK={d} setsid nohup nice -n 10 bash -c {shlex.quote(body)} > /dev/null 2>&1 < /dev/null &\n"
                     f"echo $! > {d}/pid")


def poll(addr: str, ids: list):
    """The status of the tasks `ids` on the server: `run`, `gone` or the exit status; None if it is silent.
    What else runs there from the queue is killed (a server that was lost and came back)."""
    s = KILL + f"""mkdir -p {Q}; cd {Q}; keep=' {' '.join(ids)} '
for d in */; do d=${{d%/}}; [ -f "$d/pid" ] || continue
  case "$keep" in *" $d "*) ;; *) killtask {Q}/$d; rm -rf "$d"; continue;; esac
  if [ -f "$d/rc" ]; then echo "$d $(cat "$d/rc")"; elif kill -0 $(cat "$d/pid") 2>/dev/null; then echo "$d run"; else sleep 0.2
    [ -f "$d/rc" ] && echo "$d $(cat "$d/rc")" || echo "$d gone"; fi
done"""
    out = run(addr, s)
    if out is None:
        return None
    st = dict(l.split() for l in out.splitlines() if len(l.split()) == 2)
    return {i: st.get(i, "gone") for i in ids}


def servers(path: str) -> dict:
    out = {}
    for l in Path(path).read_text().splitlines():
        w = l.split("#")[0].split()
        if len(w) == 3:
            out[w[0]] = (int(w[1]), w[2])
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--servers", required=True); ap.add_argument("--tasks", required=True); ap.add_argument("--out", required=True)
    ap.add_argument("--lost", type=float, default=180); ap.add_argument("--poll", type=float, default=10)
    a = ap.parse_args()
    out = Path(a.out); out.mkdir(parents=True, exist_ok=True)
    global Q
    Q += "/" + re.sub(r"[^\w.+-]", "_", out.resolve().name)
    tasks = {}
    for l in Path(a.tasks).read_text().splitlines():
        if l.strip():
            t = json.loads(l)
            if t["id"] in tasks or not re.fullmatch(r"[\w.+-]+", t["id"]):
                sys.exit(f"dispatch: bad or repeated task id {t['id']!r}")
            tasks[t["id"]] = t
    sf = out / "state.json"
    st = json.loads(sf.read_text()) if sf.exists() else {}
    on = {i: s for i, s in st.get("on", {}).items() if i in tasks}          # task -> its server
    tries = st.get("tries", {})
    given_up = set()
    seen: dict = {}

    def say(*x):
        line = time.strftime("%H:%M:%S ") + " ".join(map(str, x))
        print(line, flush=True)
        with open(out / "dispatch.log", "a") as f:
            f.write(line + "\n")

    def back(i, why):
        s = on.pop(i)
        if tries.get(i, 0) >= MAX_TRIES:
            given_up.add(i); say(f"{i}: {why} on {s}, given up after {tries[i]} tries")
        else:
            say(f"{i}: {why} on {s}, back to the queue")

    done = lambda i: (out / f"{i}.rc").exists()
    ex = ThreadPoolExecutor(32)
    while True:
        srv = servers(a.servers); now = time.time()
        for i in [i for i, s in on.items() if s not in srv]:
            back(i, "server taken out")
        mine = {s: [i for i in on if on[i] == s] for s in srv}
        got = dict(zip(srv, ex.map(lambda s: poll(srv[s][1], mine[s]), srv)))
        for s, r in got.items():
            if r is None:
                if now - seen.setdefault(s, now) > a.lost:
                    for i in mine[s]:
                        back(i, "server lost")
                continue
            seen[s] = now
            for i, x in r.items():
                if x == "run":
                    continue
                if x in ("gone", "137", "143"):
                    back(i, "process gone" if x == "gone" else f"killed ({x})")
                    continue
                log = run(srv[s][1], f"cat {Q}/{i}/log", 120)
                if log is None:
                    continue  # asked again at the next poll
                (out / f"{i}.log").write_text(log); (out / f"{i}.rc").write_text(x + "\n"); on.pop(i)
                say(f"{i}: exit {x} on {s}")
        wait = sorted((t for i, t in tasks.items() if not done(i) and i not in on and i not in given_up),
                      key=lambda t: -t.get("est", 0))
        jobs = []
        free = {s: srv[s][0] - sum(tasks[i].get("slots", 1) for i in on if on[i] == s) for s in srv if got[s] is not None}
        for t in wait:
            s = max(free, key=free.get, default=None)
            if s is None or free[s] < t.get("slots", 1):
                continue
            free[s] -= t.get("slots", 1); on[t["id"]] = s; tries[t["id"]] = tries.get(t["id"], 0) + 1; jobs.append((s, t))
        # recorded before the tasks start: a dispatcher stopped here finds them `gone`, never twice running
        tmp = out / "state.tmp"; tmp.write_text(json.dumps({"on": on, "tries": tries})); tmp.replace(sf)
        for (s, t), r in zip(jobs, ex.map(lambda j: start(srv[j[0]][1], j[1]), jobs)):
            say(f"{t['id']}: {'started' if r is not None else 'no answer at the start'} on {s}")
        if not on and not [t for t in wait if t["id"] not in given_up]:
            break
        time.sleep(a.poll)
    bad = [i for i in tasks if i in given_up or (out / f"{i}.rc").read_text().strip() != "0"]
    say(f"finished: {len(tasks) - len(bad)} of {len(tasks)} with exit 0" + (f"; failed: {' '.join(bad)}" if bad else ""))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
