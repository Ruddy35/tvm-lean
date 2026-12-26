#!/usr/bin/env python3
"""Where the page of `--standard` says `proved` and a reader takes the words for more than the theorem says. Every contract here (examples/standard/words) is broken in the plain sense
of the question; the test asks that the answer is not `proved`, or that the page says, in the section of this answer, what is not covered.

    python3 tools/contract-check/tests/words.py [NAME ...]        (needs the library built, as tests/run.py --full: about a minute a contract)

They all failed when they were written. Each is a test of tests/run.py, too (`standard_review_NAME`)."""

from __future__ import annotations

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import run  # noqa: E402

WORDS = run.STANDARD / "words"
TITLE = {"ton": "Can a stranger take its TON?", "orders": "Can a stranger give orders", "owner": "Can a stranger change the owner", "code": "Can a stranger replace the code?",
         "replay": "Can a signed message be used twice?", "gas": "Can a stranger burn"}
# contract: the questions whose answer is false in the plain sense, and what the section of the answer would have to say if it stays `proved`
CASES = {
    # a message that bounced comes from the address of the owner, who wrote nothing
    "bounced-owner": (("ton",), r"bounce|came back"),
    # the signature covers a part of the message; whoever sees it changes the rest: the address, the operation
    "unsigned-dest": (("ton", "orders"), r"not signed|does not cover|part of the message"),
    "unsigned-op": (("ton", "owner", "code"), r"not signed|does not cover|part of the message"),
    # the counter is beside what is signed
    "unsigned-seqno": (("replay", "ton", "orders"), r"not signed|does not cover|part of the message"),
    # the owner (the clock) makes it pay, a stranger has said whom
    "beneficiary": (("ton", "orders"), r"other data"),
    "clock": (("ton", "orders"), r"other data"),
    # signatures counted, or not decided on: `standard_counter.signs` does not see them
    "sig-count": (("replay",), r"signature"),
    # an old signed order works again, for whoever has it
    "sig-then-throw": (("ton", "orders"), r"again|twice"),
    # what a stranger wrote in the data goes out as the contract's answer, to its own token wallet: `transfer`
    "note": (("orders",), r"anybody can write|a stranger can write what"),
    # whoever the token wallet names, for a token of his own: the operation is not asked for, so the tool does not see a notice in it
    "token-price": (("ton", "orders"), r"at the word of others|whoever can make it write"),
    # signed orders that come by way of the relay need no counter
    "relay": (("replay",), r"but for|except"),
    # `destroy if nothing is left`: the data, and the owner in them, go back to those of the first day
    "ping": (("owner",), r"delet|destroy"),
    # an owner known by the hash of his address: not among those the tool saw
    "two-orders": (("owner",), r"as far as the tool saw|may ask for others"),
    # the gas of internal messages (`ACCEPT`), 0.35 TON for 0.001; rent
    "gas-inside": (("ton",), r"\bgas\b"),
    "guestbook": (("ton",), r"storage|rent"),
    # wallet v3 r2: the same signed message at another wallet of the key, or at this one deployed anew
    "wallet3": (("replay",), r"same key|deleted|deployed anew"),
}


# what the page says of each now, question by question (in the order of TITLE): no more, and no less
ANSWERS = {
    "beneficiary": "if if if proved proved proved", "bounced-owner": "open open proved proved proved proved", "clock": "if if open proved proved proved", "gas-inside": "if if proved proved proved proved",
    "guestbook": "if proved if proved proved proved", "note": "if open open proved proved proved", "ping": "if if if proved proved proved", "relay": "open open proved proved open proved",
    "sig-count": "if proved if proved open proved", "sig-then-throw": "if if proved proved open proved", "token-price": "if if proved proved proved proved", "two-orders": "open open if proved proved proved",
    "unsigned-op": "open open open open open open", "unsigned-dest": "open open proved proved open open", "unsigned-seqno": "open open proved proved open open", "wallet3": "if if proved proved proved open"}


def section(name: str, topic: str) -> str:
    page = run.first_screen(name)
    m = re.search(r"^### " + re.escape(TITLE[topic]) + r".*?(?=^##)", page, re.M | re.S)
    return m[0] if m else ""


def words(name: str) -> None:
    topics, said = CASES[name]
    module = "Words" + "".join(x.capitalize() for x in name.split("-"))
    answers = run.standard(module, run.WALLET3 if name == "wallet3" else str(WORDS / f"{name}.boc"), large=True)["answers"]
    bad = [t for t in topics if answers[t] == "proved" and not re.search(said, section(module, t))]
    assert not bad, f"`proved`, without a word of it: {', '.join(bad)}"
    assert [answers[t] for t in TITLE] == ANSWERS[name].split(), f"the answers are others than they were: {answers}"


def a_signature_not_read() -> None:
    """The engine writes `a condition on the sender or a signature, not read` where it cannot tell (Master.lean): it is no proof that there is no signature."""
    import standard_counter
    from types import SimpleNamespace
    r = SimpleNamespace(kind="int", who=[("op", 1)], facts=["operation 1", "a condition on the sender or a signature, not read"])
    assert standard_counter.signs(r), "a run with a condition that may be a signature counts as one without signatures"


def main() -> None:
    names, failed = sys.argv[1:], 0
    for n, f in [("a_signature_not_read", a_signature_not_read), *((c, lambda c=c: words(c)) for c in CASES)]:
        if names and n not in names:
            continue
        try:
            f()
            print(f"ok   {n}", flush=True)
        except AssertionError as ex:
            failed += 1
            print(f"FAIL {n}: {str(ex)[:600]}", flush=True)
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
