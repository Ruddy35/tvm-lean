"""The server spoken to as a client does: every call, and what it must refuse.

    python3 tools/pipeline/tests/door.py PACKAGE JOURNAL RULES        (a package of `vault`; the rules are submitted, which takes minutes)"""
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
p = subprocess.Popen([sys.executable, str(HERE.parent / "server.py"), sys.argv[1], sys.argv[2]], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
n = 0


def ask(method, **params):
    global n
    n += 1
    p.stdin.write(json.dumps({"jsonrpc": "2.0", "id": n, "method": method, "params": params}) + "\n")
    p.stdin.flush()
    return json.loads(p.stdout.readline())["result"]


def call(name, **a):
    r = ask("tools/call", name=name, arguments=a)
    return ("REFUSED " if r["isError"] else "") + r["content"][0]["text"]


show = int(sys.argv[4]) if len(sys.argv) > 4 else 600
ask("initialize", protocolVersion="2025-06-18", capabilities={}, clientInfo={"name": "t", "version": "1"})
print([t["name"] for t in ask("tools/list")["tools"]])
print(call("read", document="listing", find="SENDRAWMSG"))
print(call("calc", expression="muldivc(10, 7, 3) - 2**70 // 3"))
s = "0:" + "55" * 32
print(call("run", messages=[{"from": "stranger", "body": "uint32 1, uint32 9"}, {"from": s, "body": "uint32 2, coins 2000000000"}, {"from": "stranger", "body": "uint32 2, coins 2000000000"}]))
for name, a in [("read", {"document": "../../../etc/passwd"}), ("read", {"document": "journal"}), ("calc", {"expression": "__import__('os').system('id')"}), ("calc", {"expression": "9**9**9"}),
                ("run", {"messages": [{"body": "cell /etc/passwd"}]}), ("run", {"messages": [{"body": "uint32 2, coins 5", "from": "owner; rm -rf"}]}), ("shell", {"cmd": "id"}),
                ("submit", {"rules": "x", "path": "/tmp/x"}), ("finish", {"summary": "nothing"})]:
    r = call(name, **a)
    assert r.startswith("REFUSED"), (name, a, r)
    print("refused:", name, json.dumps(a)[:70], "->", r[8:120])
if len(sys.argv) > 3:
    print(call("submit", rules=Path(sys.argv[3]).read_text())[:show])
    print(call("finish", summary="tried")[:200])
p.stdin.close()
p.wait()
