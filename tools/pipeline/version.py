"""What a run is made with, as checksums: a series is of one version, and says which.

    python3 tools/pipeline/version.py                 prints them
    python3 tools/pipeline/version.py --same FILE     fails if they are not those in FILE (written there by the first form)

agent: all that is written for the agent (the skill, the language, the task, the calls: server.py and drive.py hold their texts); tool: the programs of the
pipeline, of contract-check and of the map; proof: the Lean sources; built: the program of the gates and the library of the tactics as they were built."""
from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent


def digest(files: list[Path]) -> str:
    h = hashlib.sha256()
    for f in sorted(files):
        h.update(str(f.relative_to(ROOT)).encode() + b"\0" + hashlib.sha256(f.read_bytes()).digest())
    return h.hexdigest()[:16] if files else "none"


def versions() -> dict[str, str]:
    py = [f for d in ("pipeline", "contract-check", "contract-map", "boc2lean") for f in (ROOT / "tools" / d).glob("*.py")]
    lib = ROOT / ".lake" / "build"
    return {"agent": digest([*(HERE / "skill").glob("*.md"), HERE / "server.py", HERE / "drive.py"]), "tool": digest(py),
            "proof": digest([f for d in ("TvmLean", "Apps") for f in (ROOT / d).rglob("*.lean")]),
            "built": digest([f for f in (lib / "bin" / "tvm-lean-pipe", lib / "lib" / "libtvmCheckNative.so") if f.exists()])}


def main() -> int:
    v = versions()
    if sys.argv[1:2] == ["--same"]:
        was = json.loads(Path(sys.argv[2]).read_text())
        other = [k for k in v if v[k] != was.get(k)]
        if other:
            sys.exit("not the version of the series: other are %s" % ", ".join(other))
    print(json.dumps(v))
    return 0


if __name__ == "__main__":
    sys.exit(main())
