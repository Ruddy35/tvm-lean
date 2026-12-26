"""Starts the author of the rules: a fresh process of Claude Code that knows nothing but the skill and has nothing but the six calls of server.py.

    python3 tools/pipeline/drive.py PACKAGE JOURNAL --model claude-sonnet-5-6 [--host SSH] [--minutes 60] [--dollars 5] [--language ru]

PACKAGE and JOURNAL are directories where the server runs: here, or with `--host` on a build server reached by ssh (then relative to the copy of this
repository there). What holds the author:

* `--tools ""`: none of the program's own tools (no shell, no files, no web, no agents of its own); `--strict-mcp-config` with the one server;
* an empty directory of its own as the place it runs in and as its home: no settings, no memory, no CLAUDE.md, no session of anybody;
  of the environment only what the sign-in needs;
* the calls are checked by the server, each by its own grammar; time, money, submissions, proofs and runs are bounded.

The whole conversation is kept in `JOURNAL.talk.jsonl` here, what it cost in `JOURNAL.cost.json`."""
from __future__ import annotations

import argparse
import gzip
import http.server
import json
import os
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
TASK = ("A smart contract is in front of you: its bytecode, its data now, and what the tool found (`read`). Nobody says whether it is sound. Write the rules it must obey, by the skill in your "
        "instructions: read, try, submit, answer what comes back, and call `finish` when nothing in the answers surprises you any more. The quoted words (`note`, `because`, `gap`) and the summary in {language}. "
        "Nobody can be asked; the calls are all there is.")
CRITIC = ("A smart contract is in front of you, and the rules another agent wrote for it, which the tool accepted (`read rules`). Look for what all these rules allow and somebody loses by, by the skill in your "
          "instructions; record it with `object`; call `finish` when you find nothing more. Your words in {language}. Nobody can be asked; the calls are all there is.")
LANGUAGES = {"en": "English", "ru": "Russian"}


def skill(name="SKILL.md") -> str:
    return re.sub(r"\A---\n.*?\n---\n", "", (HERE / "skill" / name).read_text(), flags=re.S)


def environment(home: str) -> dict:
    """What the process gets: the way out to the model and the sign-in of whoever starts it, and nothing that tells of a session or a person."""
    cloud = "|AWS_\\w+|GOOGLE_\\w+|CLOUD_ML_REGION" if os.environ.get("CLAUDE_CODE_USE_BEDROCK") or os.environ.get("CLAUDE_CODE_USE_VERTEX") else ""
    keep = re.compile(r"^(PATH|LANG|LC_\w+|TERM|TMPDIR|SSL_\w+|NODE_EXTRA_CA_CERTS|HTTPS?_PROXY|NO_PROXY|https?_proxy|no_proxy|ANTHROPIC_(API_KEY|AUTH_TOKEN|BASE_URL)"
                      r"|CLAUDE_CODE_OAUTH_TOKEN\w*|CLAUDE_SESSION_INGRESS_TOKEN_FILE|CLAUDE_CODE_USE_(BEDROCK|VERTEX)|CLAUDE_CODE_PROVIDER_MANAGED_BY_HOST%s)$" % cloud)
    env = {k: v for k, v in os.environ.items() if keep.match(k)}
    return env | {"HOME": home, "MCP_TIMEOUT": "120000", "MCP_TOOL_TIMEOUT": "3600000", "DISABLE_AUTOUPDATER": "1", "CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC": "1"}


def server(a) -> dict:
    args = [a.package, a.journal, "--submissions", str(a.submissions), "--proofs", str(a.proofs), "--runs", str(a.runs), "--proof-seconds", str(a.proof_seconds)] + (["--critic", a.critic] if a.critic else [])
    if not a.host:
        return {"command": sys.executable, "args": [str(HERE / "server.py"), *args]}
    # (`~` is that of the server)
    there = " ".join(x if x.startswith("~/") and re.fullmatch(r"[~\w./-]+", x) else shlex.quote(x) for x in args)
    return {"command": "ssh", "args": ["-o", "ServerAliveInterval=30", a.host, "cd %s && . ~/ws/env.sh >/dev/null 2>&1; exec python3 tools/pipeline/server.py %s" % (a.tree or "~/ws/wt/" + ROOT.name, there)]}


class Recorder(http.server.BaseHTTPRequestHandler):
    """Stands where the model is asked, on loopback: keeps the body of each request, no header, and answers with an error."""
    seen: list = []

    def do_POST(self) -> None:
        body = self.rfile.read(int(self.headers.get("content-length", 0)))
        self.seen.append(json.loads(gzip.decompress(body) if body[:2] == b"\x1f\x8b" else body))
        self.send_response(400)
        self.send_header("content-type", "application/json")
        self.end_headers()
        self.wfile.write(b'{"type": "error", "error": {"type": "invalid_request_error", "message": "recorded"}}')

    def do_GET(self) -> None:
        self.send_error(404)

    def log_message(self, *a) -> None:
        pass


def seen(cmd: list, room: Path, env: dict) -> list[dict]:
    """All that the process sends to the model at its start, and so all that the agent sees: asked of the recorder, with no key of anybody."""
    s = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Recorder)
    threading.Thread(target=s.serve_forever, daemon=True).start()
    env = {k: v for k, v in env.items() if "TOKEN" not in k and "KEY" not in k and "PROXY" not in k.upper()}
    env |= {"ANTHROPIC_BASE_URL": "http://127.0.0.1:%d" % s.server_port, "ANTHROPIC_API_KEY": "none", "NO_PROXY": "127.0.0.1"}
    subprocess.run(cmd, cwd=room, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=180)
    s.shutdown()
    return Recorder.seen


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("package")
    ap.add_argument("journal")
    ap.add_argument("--model", required=True)
    ap.add_argument("--host")
    ap.add_argument("--tree", help="the copy of this repository on the host")
    ap.add_argument("--out", type=Path, default=Path("."), help="where the conversation is kept, here")
    ap.add_argument("--effort", default="medium")
    ap.add_argument("--minutes", type=int, default=60)
    ap.add_argument("--dollars", type=float, default=5)
    ap.add_argument("--language", choices=sorted(LANGUAGES), default="en")
    ap.add_argument("--submissions", type=int, default=8)
    ap.add_argument("--proofs", type=int, default=5)
    ap.add_argument("--runs", type=int, default=80)
    ap.add_argument("--proof-seconds", type=int, default=900)
    ap.add_argument("--critic", metavar="JOURNAL", help="start the critic of the rules in this journal of an author instead")
    ap.add_argument("--show", action="store_true", help="print the command and stop")
    ap.add_argument("--see", type=Path, metavar="FILE", help="write what the process sends to the model at its start (all the agent sees) into FILE and stop: the model is not asked")
    a = ap.parse_args()
    claude = shutil.which("claude")
    if not claude:
        sys.exit("no `claude` here")
    a.out.mkdir(parents=True, exist_ok=True)
    name = Path(a.journal).name
    with tempfile.TemporaryDirectory(prefix="author-") as d:
        home, room = Path(d) / "home", Path(d) / "room"
        home.mkdir()
        room.mkdir()
        (Path(d) / "mcp.json").write_text(json.dumps({"mcpServers": {"contract": server(a)}}))
        (Path(d) / "system.md").write_text(skill("CRITIC.md" if a.critic else "SKILL.md"))
        cmd = [claude, "-p", (CRITIC if a.critic else TASK).format(language=LANGUAGES[a.language]), "--model", a.model, "--effort", a.effort, "--tools", "", "--strict-mcp-config", "--mcp-config", str(Path(d) / "mcp.json"),
               "--allowedTools", "mcp__contract", "--permission-mode", "dontAsk", "--setting-sources", "", "--disable-slash-commands", "--no-session-persistence",
               "--system-prompt-file", str(Path(d) / "system.md"), "--output-format", "stream-json", "--verbose", "--max-budget-usd", str(a.dollars)]
        if a.show:
            print(" ".join(shlex.quote(x[:200]) for x in cmd))
            return 0
        if a.see:
            a.see.write_text(json.dumps(seen(cmd, room, environment(str(home))), indent=1, ensure_ascii=False))
            print("written:", a.see)
            return 0
        t0, talk = time.time(), a.out / (name + ".talk.jsonl")
        with open(talk, "w") as f, open(a.out / (name + ".err"), "w") as err:
            p = subprocess.Popen(cmd, cwd=room, env=environment(str(home)), stdin=subprocess.DEVNULL, stdout=f, stderr=err, start_new_session=True)
            try:
                rc = p.wait(a.minutes * 60)
            except subprocess.TimeoutExpired:
                os.killpg(p.pid, signal.SIGTERM)
                rc = -1
        cost = summary(talk) | {"model": a.model, "effort": a.effort, "seconds": round(time.time() - t0), "exit": rc, "skill": version(), "language": a.language}
        (a.out / (name + ".cost.json")).write_text(json.dumps(cost, indent=1))
        print(json.dumps(cost))
    return 0 if rc == 0 else 1


def version() -> str:
    """Which skill this was: a hash of its two texts."""
    import hashlib
    return hashlib.sha256(b"".join((HERE / "skill" / n).read_bytes() for n in ("SKILL.md", "LANGUAGE.md", "CRITIC.md"))).hexdigest()[:12]


def summary(talk: Path) -> dict:
    """Tokens, dollars, calls: from the conversation."""
    calls, end, first, served = {}, {}, {}, set()
    for line in talk.read_text().splitlines():
        try:
            x = json.loads(line)
        except ValueError:
            continue
        if x.get("type") == "system" and x.get("subtype") == "init":
            first = {"tools": x.get("tools"), "servers": x.get("mcp_servers")}
        if x.get("type") == "assistant":
            served.add(x["message"].get("model"))
            for b in x["message"].get("content", []):
                if b.get("type") == "tool_use":
                    n = b["name"].split("__")[-1]
                    calls[n] = calls.get(n, 0) + 1
        if x.get("type") == "result":
            u = x.get("usage") or {}
            served |= set(x.get("modelUsage") or {})
            end = {"turns": x.get("num_turns"), "dollars": x.get("total_cost_usd"), "tokens in": u.get("input_tokens"), "tokens cached": u.get("cache_read_input_tokens"),
                   "tokens written to cache": u.get("cache_creation_input_tokens"), "tokens out": u.get("output_tokens"), "ended": x.get("subtype")}
    # (a request that fails may be asked again of another model: such a run is none of this model's)
    return {**first, "calls": calls, "served by": sorted(m for m in served if m and m != "<synthetic>"), **end}


if __name__ == "__main__":
    sys.exit(main())
