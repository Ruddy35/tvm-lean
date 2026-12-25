#!/usr/bin/env python3
"""Tests of contract-map: the words of the page, and whole maps.

    python3 tools/contract-map/tests/run.py [--full]

Without `--full`: the reading of the trees of the JSON (no Lean). With it also the maps of two small contracts (one
to two minutes each, the library built: `lake build TvmLean.Proofs.Check.MapCheck`): `vault`, whose money and owner
only the owner can move, and `vaultbug`, the same contract with a third message that lets anyone set the owner. The
page of the second must say so, that of the first must not, and concrete runs of the model must be on the paths.
"""
from __future__ import annotations

import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent.parent
sys.path.insert(0, str(HERE.parent))
import words as w  # noqa: E402

DATA = "hex:b5ee9c7201010101002c000053800f2b7253d353501fbd4f6b7eabd6ac34842c6c6d316a536952f6ea12479d67ffa000000000000000b0"
OP = ["read", ["slice", "body", "0", 0], 32]
F = ["f", "body", "32", "u", 64]
bad = 0


def check(name, got, want):
    global bad
    if got != want:
        bad += 1
        print("FAIL %s\n  got  %s\n  want %s" % (name, got, want))
    else:
        print("ok   " + name)


def trees():
    def text(c):
        return w.cond(w.norm(w.simplify(c)))
    check("op code", text(["=", OP, ["lit", "0" * 30 + "10"]]), "op = 2")
    check("negation", text(["not", ["=", OP, ["n", 7]]]), "op ≠ 7")
    check("bounced", text(["not", ["not", ["=", ["app", "land", w.FLAGS, ["n", 1]], ["n", 0]]]]), "the message is not a bounced one")
    check("sender", text(["=", ["f", "msg", "4", "addr", None], ["param", 8]]), "sender = my_address")
    check("range", w.norm(["not", ["or", ["<", F, ["n", 0]], ["≤", ["n", 256], F]]]), ["fits", F, [0, 256]])
    check("number on the right", w.norm(["<", ["n", 5], F]), [">", F, ["n", 5]])
    check("over the integers", text(["<", ["n", -1], ["v", "x"]]), "x ≥ 0")
    check("amounts", text(["<", ["+", ["f", "msg", "9", "coins", None], ["n", 50000000]], ["v", "val"]]), "msg[9: coins] + 0.05 TON < msg.value")
    check("what a run needs", w.classify(w.norm(["reach", "data", "96"])), "size")
    check("a width", w.classify(w.norm(["<", F, ["n", str(2 ** 64)]])), "width")
    after = ["+", ["n", 4], ["*", ["n", 8], ["f", "data", "0", "u", 4]]]
    check("a field after one of unknown size", w.expr(["f", "data", after, "u", 64]), "data[4 + (8 · data[0:+4]):+64]")
    check("a slice from there on", w.expr(["slice", "data", after, 0]), "data[4 + (8 · data[0:+4]):]")
    w.LANG = "ru"
    check("Russian", text(["not", ["sig", ["v", "h"], ["v", "s"], ["v", "k"]]]), "неверна подпись `s` под `h` ключом `k`")
    w.LANG = "en"


def full():
    with tempfile.TemporaryDirectory() as d:
        for name, code, free in [("Vault", REPO / "tools/contract-check/examples/layout/vault/vault.boc", False),
                                 ("VaultBug", REPO / "tools/contract-check/examples/layout/vault/vaultbug.boc", True)]:
            r = subprocess.run([sys.executable, str(HERE.parent / "contract_map.py"), str(code), "--name", name, "--out", d,
                                "--lang", "en,ru", "--check", "200", "--state", DATA], cwd=REPO, capture_output=True, text=True)
            check(name + ": mapped", r.stdout.split(" ")[0], "MAPPED")
            page, ru = (Path(d) / f"{name}.md").read_text(), (Path(d) / f"{name}.ru.md").read_text()
            check(name + ": the owner's right", bool(re.search(r"Only the address stored in `field0` — a message with op `2`", page)), True)
            check(name + ": anyone can set the owner", "anyone can change `field0`" in page, free)
            check(name + ": the same in Russian", "кто угодно может изменить `field0`" in ru, free)


trees()
if "--full" in sys.argv[1:]:
    full()
print("%d failed" % bad)
sys.exit(bad > 0)
