#!/usr/bin/env python3
"""books.py CODE.boc BOOKS.lean [--runs N] [--seed K]: a concrete run of the model that breaks a statement of the books, if one is found.

BOOKS.lean is a file as contract-check takes it, with lines `-- contract-check: rule Books.Kept account` (`Owed`, `Share`, `Fair`): the statements are read from
them. The contract runs on data and messages made of small numbers (TvmLean/Proofs/Books/Runs.lean); each run that commits is asked of the statements by a program
of which it is proved that it says no only where the statement is false (TvmLean/Proofs/Books/Decide.lean). Exit status: 1 if a run breaks a statement, 0 if none was
found, 2 if nothing was run (no run committed, an error). None found proves nothing: that is contract-check's.
"""

import argparse
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools" / "boc2lean"))
import boc2lean  # noqa: E402


def statements(text: str) -> list[tuple[str, str]]:
    out = []
    for m in re.finditer(r"^-- contract-check: rule Books\.(Kept|Owed|Share|Fair)\s+(.*)$", text, re.M):
        out.append((f"{m[1]} {m[2]}".strip(), f".{m[1].lower()} {m[2]}"))
    return out


def module(code: bytes, books: str, runs: int, seed: int) -> str:
    imports = "\n".join(l for l in books.splitlines() if l.startswith("import ") and "Books.Close" not in l)
    body = "\n".join(l for l in books.splitlines() if not l.startswith("import "))
    # (the names in a statement are resolved as in the file itself)
    items = ",\n  ".join(f'("{n}", {t})' for n, t in statements(books))
    return f"""{imports}
import TvmLean.Proofs.Books.Runs

namespace BooksRun
open TvmLean

{body}

def stmts : List (String × Books.Runs.Stmt) := [{items}]

#eval show IO Unit from do
  match Check.Conc.cellOfHex "{code.hex()}" with
  | .error e => IO.println s!"ERROR {{e}}"
  | .ok code =>
    let (found, committed) := Books.Runs.search code stmts {seed} {runs}
    IO.println s!"RUNS {runs} COMMITTED {{committed}}"
    for (n, x) in found do IO.println (match x with | some t => s!"BROKEN {{n}}\\n  {{t}}" | none => s!"not broken: {{n}}")
end BooksRun
"""


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("code")
    ap.add_argument("books", type=Path)
    ap.add_argument("--runs", type=int, default=4000)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--timeout", type=int, default=600)
    args = ap.parse_args()
    text = args.books.read_text()
    if not statements(text):
        print("ERROR: no statement of the books in the file")
        return 2
    code = boc2lean.load_source(args.code if ":" in args.code else f"file:{Path(args.code).resolve()}")
    lib = ROOT / ".lake" / "build" / "lib" / "libtvmCheckNative.so"
    with tempfile.TemporaryDirectory(prefix="books-") as t:
        f = Path(t) / "Run.lean"
        f.write_text(module(code, text, args.runs, args.seed))
        cmd = ["lake", "env", "lean", "--tstack=65536", *([f"--load-dynlib={lib}"] if lib.exists() else []), str(f)]
        r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=args.timeout)
    out = r.stdout.strip()
    print(out if r.returncode == 0 else f"ERROR\n{(out + r.stderr)[:3000]}")
    m = re.search(r"COMMITTED (\d+)", out)
    if r.returncode or not m or m[1] == "0":
        return 2
    return 1 if re.search(r"^BROKEN", out, re.M) else 0


if __name__ == "__main__":
    sys.exit(main())
