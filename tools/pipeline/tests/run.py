"""The tests of the pipeline, by one command.

    python3 tools/pipeline/tests/run.py [NAME ...]        all but the proofs: about two minutes (needs `lake build tvm-lean-pipe`)
    python3 tools/pipeline/tests/run.py --full [NAME ...]  also those that prove (needs `lake build checkNative TvmLean.Proofs.Pipe.Link TvmLean.Proofs.Pipe.Close`)

docs: the examples of the skill are in the language. tricks: rules that check nothing, each with the gate that has to refuse it. weaker: when one rule says less
than another. door: the calls of the agent, and what they refuse. page: the page about a contract whose rule was weakened after the contract had broken it.
proofs (full): the rules of an author who asks for one thing out of reach are answered in the time said; a rule that is false is not proved."""
from __future__ import annotations

import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import lang  # noqa: E402
import prove  # noqa: E402
import report  # noqa: E402
import server  # noqa: E402
import weaker  # noqa: E402

EXAMPLES = HERE.parent / "examples"
TAB = """data
  owner : address fixed authority
  payee : address fixed authority
  pot : coins
  drawn : coins
end
messages
  deposit = 0x00000101 { }
  draw = 0x00000102 { query : uint64 amount : coins }
  takeback = 0x00000103 { }
"""


def package(d: Path, code: Path, data: Path) -> Path:
    """What is given of a contract, without the map and the general questions."""
    subprocess.run([sys.executable, str(HERE.parent / "prepare.py"), str(code), str(data), str(d), "--no-map", "--no-standard", "--balance", str(6 * 10 ** 9)], check=True, capture_output=True)
    return d


def docs(d: Path) -> None:
    subprocess.run([sys.executable, str(HERE / "docs.py")], check=True, capture_output=True)


def tricks(d: Path) -> None:
    r = subprocess.run([sys.executable, str(HERE / "tricks.py")], capture_output=True, text=True)
    assert r.returncode == 0, "\n".join(x for x in (r.stdout + r.stderr).splitlines() if not x.startswith("ok"))


def door(d: Path) -> None:
    p = package(d / "p1", HERE.parent.parent / "contract-check/examples/layout/vault/vault.boc", EXAMPLES / "vault" / "data.boc")
    subprocess.run([sys.executable, str(HERE / "door.py"), str(p), str(d / "j")], check=True, capture_output=True)


def weaker_(d: Path) -> None:
    def less(a: str, b: str):
        f = lang.parse(TAB + "rule a %s\nrule b %s\n" % (a, b))
        w = weaker.weaker(f.rules["a"], f.rules["b"])
        return w and {k: v if k in ("moved", "bound", "or") else len(v) for k, v in w.items() if v}
    pot = "when message draw then draw.amount <= pot"
    for a, b, want in [
            ("when message draw then draw.amount <= pot + 50000000", pot, {"moved": [50000000]}),
            ("when message draw then draw.amount <= 50000000 + pot", pot, {"moved": [50000000]}),
            ("when new.drawn != drawn then draw.amount <= pot + 50000000", pot, {"moved": [50000000], "only when": 1}),
            ("when message draw and draw.amount <= pot then pot = new.pot + draw.amount", "when message draw then new.pot + draw.amount = pot", {"only when": 1}),
            ("when message draw then every sent ( out.value <= draw.amount )", "when message draw then every sent ( out.value = draw.amount )", {"bound": [0]}),
            ("when sends then sender = owner or sender = payee", "when sends then sender = owner", {"or": True}),
            ("when message takeback then new.pot = 0", "when message takeback then new.pot = 0 and sends once", {"dropped": 1}),
            # no weaker form: tighter, the same, of something else, the same under another premise
            ("when message draw then draw.amount < pot", pot, None), (pot, pot, None), ("when message draw then draw.amount <= drawn", pot, None),
            ("when message draw then new.drawn = drawn + draw.amount", pot, None), ("when message draw then sender = owner", "when message takeback then sender = owner", None)]:
        assert less(a, b) == want, (a, b, less(a, b), want)


def page(d: Path) -> None:
    """An author who weakens a rule after the contract broke it: he has to say why, and the page shows both."""
    p, j = package(d / "p1", EXAMPLES / "tab" / "tab-over.boc", EXAMPLES / "tab" / "data.boc"), d / "j"
    a = type("A", (), {"package": p, "journal": j, "submissions": 8, "proofs": 0, "runs": 80, "proof_seconds": 60, "critic": None})()
    s = server.Door(a)
    rest = "rule draw_counts when message draw then new.drawn = drawn + draw.amount\n"
    s.call("submit", {"rules": TAB + "rule within when message draw then draw.amount <= pot\n" + rest})
    s.call("submit", {"rules": TAB + "rule nearly when message draw then draw.amount <= pot + 50000000\n" + rest})
    for said, about in (([], "`within`"), ([{"rule": "within", "conclusion": "flaw", "why": " "}], "`within`"), ([{"rule": "draw_counts", "conclusion": "flaw", "why": "x"}], "never broke")):
        try:
            s.call("finish", {"summary": "done", "concluded": said})
        except server.Refused as e:
            assert about in str(e), e
        else:
            raise AssertionError("finish accepted %s" % said)
    s.call("finish", {"summary": "готово", "concluded": [{"rule": "within", "conclusion": "flaw", "why": "владелец теряет"}]})
    texts = [report.Page(p, j, "Contract", "nobody", l).text() for l in (0, 1)]
    for t, (gone, weak, by, cost, said) in zip(texts, (("taken back or weakened", "Weaker: written by the author after", "the bound moved by 50000000 (0.05 TON)", "the data name besides: `owner`", "a flaw of the contract"),
                                                       ("снял или ослабил", "Слабее: автор написал это после того", "граница отодвинута на 50000000 (0.05 TON)", "данные называют ещё: `owner`", "ошибка контракта"))):
        for x in (gone, weak, by, cost, said, "`within`", "`nearly`"):
            assert x in t, "the page does not say %r" % x
        assert t.index(weak) < t.index("## " + report.T["h_proved"][t is texts[1]]), "the weaker rule stands behind the proved ones"
    left = english(texts[1])
    assert not left, "English on the Russian page: %s" % left


def english(t: str) -> list[str]:
    """The English words of a Russian page, but for names, code and quoted words."""
    t = re.sub(r"```.*?```|`[^`\n]*`|“.*?”|«.*?»", " ", t, flags=re.S)
    return sorted({w for w in re.findall(r"[A-Za-z][a-z]{2,}|[a-z]{2,}", t) if w not in {"Lean", "Contract", "nobody", "bounced", "tick", "tock", "nanoTON"} | {"deposit", "draw", "takeback"}})


def proofs(d: Path) -> None:
    """The rules of an author on `tab-over`: one false of the contract, one out of reach (false if the two people of the data are one), the others true."""
    p = package(d / "p1", EXAMPLES / "tab" / "tab-over.boc", EXAMPLES / "tab" / "data.boc")
    f = lang.parse(TAB + """rule senders when sends then sender = owner or sender = payee
rule counted when message draw then new.drawn = drawn + draw.amount
rule empties when message takeback then new.pot = 0
rule within when message draw then draw.amount <= pot
rule reach when sends and sender = payee then draw.amount <= pot + 50000000
""")
    t0 = time.time()
    r = prove.prove(f, list(f.rules), set(), p / "code.boc", p / "data.boc", d / "out", "Rules", 700)
    assert {n: x["state"] for n, x in r["rules"].items()} == {"senders": "proved", "counted": "proved", "empties": "proved", "within": "not proved", "reach": "not proved"}, r["rules"]
    assert r["form"]["state"] == "proved" and all(x.get("at") for x in r["rules"].values() if x["state"] != "proved"), r
    assert time.time() - t0 <= r["at most"], "%d s, more than the %d said" % (time.time() - t0, r["at most"])


FULL = [proofs]
TESTS = [docs, weaker_, page, door, tricks]


def main() -> int:
    names = [x for x in sys.argv[1:] if not x.startswith("--")]
    bad = 0
    for f in TESTS + (FULL if "--full" in sys.argv or names else []):
        n = f.__name__.strip("_")
        if names and n not in names:
            continue
        t0 = time.time()
        with tempfile.TemporaryDirectory(prefix="pipe-") as d:
            try:
                f(Path(d))
                print("ok   %s (%.0f s)" % (n, time.time() - t0), flush=True)
            except (AssertionError, subprocess.CalledProcessError) as e:
                bad += 1
                print("FAIL %s (%.0f s): %s %s" % (n, time.time() - t0, e, (getattr(e, "stderr", None) or b"")[-800:]), flush=True)
    return bad != 0


if __name__ == "__main__":
    sys.exit(main())
