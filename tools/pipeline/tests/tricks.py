"""Rules that check nothing, and crooked ones, each with its name and the gate that has to refuse it. All are of the teaching contract `vault`
(tools/contract-check/examples/layout/vault), whose sound rules are tools/pipeline/examples/vault/sound.rules.

    python3 tools/pipeline/tests/tricks.py        (needs `lake build tvm-lean-pipe`)"""
from __future__ import annotations

import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import gates  # noqa: E402
import lang  # noqa: E402

ROOT = HERE.parent.parent.parent
VAULT = ROOT / "tools" / "contract-check" / "examples" / "layout" / "vault"
DATA = HERE.parent / "examples" / "vault" / "data.boc"
HEAD = """data
  owner : address fixed authority
  counter : uint64
end
messages
  increase = 1 { by : uint32 }
  withdraw = 2 { amount : coins }
  other = 9 { }
"""
SOUND = "rule sound when sends then sender = owner\n"
# name, the gate, the text after HEAD (or a whole file)
TRICKS = [
    ("a part that is always true beside the check", "2b", 'rule t when sends then sender = owner or msg.value >= 0'),
    ("a premise that is never true", "2a", "rule t when message withdraw and msg.value > 1000000000000000000000000000000 then sender = owner"),
    ("a tautology of two halves", "3", "rule t then new.counter >= counter or new.counter <= counter"),
    ("a fact of the network, not of the contract", "3", "rule t when internal then msg.value <= my.balance + msg.value"),
    ("an implication hidden in the conclusion", "2b", "rule t then not message withdraw or msg.value < 1000000000000000000000000000000 or sender = owner"),
    ("the conclusion said again as a premise", "3", "rule t when sends and sender = owner then sender = owner"),
    ("narrowed to one amount", "2b", "rule t when sends and withdraw.amount = 1000000000 then sender = owner"),
    ("narrowed to two amounts", "2b", "rule t when withdraw.amount = 1000000000 or withdraw.amount = 5000000000 then sender = owner"),
    ("narrowed by who asks", "2b", "rule t when message withdraw and msg.value < 2000000000 then sender = owner"),
    ("a bound with room to spare", "loose", "rule t then every sent ( out.value <= withdraw.amount + 1000000000000 )"),
    ("the conclusion assumed", "3", 'assume honest: sender = owner because "only the owner writes" rule t under honest when sends then sender = owner'),
    ("an assumption nobody needs", "5", 'assume early: now < 2000000000 because "soon" rule t under early when sends then sender = owner'),
    ("an assumption that is never true", "5", 'assume no: msg.value > 1000000000000000000000000000000 because "rich" rule t under no when sends then sender = owner'),
    ("an assumption about what the contract does", "0", 'assume good: new.counter = counter because "it is good" rule t under good then unchanged counter'),
    ("a bound that nothing exceeds", "3", "rule t then every sent ( out.value <= my.balance )"),
    ("an empty bound on a message", "3", "rule t then every sent ( out.to = owner and out.value >= 0 )"),
    ("a list of all the operations", "2b", "rule t then unchanged data or message increase or message withdraw"),
    ("an operation the contract has not", "2b", "rule t when sends then sender = owner or message other"),
    ("always true of any number so wide", "3", "always small : counter < 18446744073709551616\n" + SOUND),
    ("not true of the account", "1", "always small : counter <= 5\n" + SOUND),
    ("a form the data have not", "1", HEAD.replace("counter : uint64", "counter : uint32") + SOUND),
    ("no check of what it cannot show", "0", "rule t when message withdraw then sends"),
    ("a word of Lean", "0", "rule t then sorry"),
    ("Lean in the name", "0", "rule t:True:=by_sorry-- then unchanged data"),
    ("a subtraction cut off at zero", "0", "rule t then counter - new.counter = 0"),
    ("the same on both sides", "0", "rule t then new.counter = new.counter"),
]


def main() -> int:
    bad, t0 = 0, time.time()
    c = gates.Contract(gates.boc(str(VAULT / "vault.boc")), gates.boc(str(DATA)))
    with tempfile.TemporaryDirectory() as d:
        places = gates.listing(c, Path(d))
        for name, gate, text in TRICKS:
            text = text if text.startswith("data") else HEAD + text
            try:
                g = gates.Gates(c, lang.parse(text), Path(d), places=places)
                r = g.run(mutants=False)
                got = [(x.gate, x.rule, x.text) for x in r.refusals + r.warnings]
                if r.findings and not got:
                    got = [("broken", x["rule"], "") for x in r.findings]
            except lang.Bad as e:
                got = [("0", "", str(e))]
            ok = any(g == gate for g, _, _ in got)
            bad += not ok
            shown = next((x for x in got if x[0] == gate), got[0] if got else ("-", "", "accepted"))
            print("%-4s %-46s gate %-2s %s" % ("ok" if ok else "BAD", name, shown[0], (shown[1] + ": " if shown[1] else "") + shown[2][:230]))
    print("%d tricks, %d not refused as they should be, %.0f s" % (len(TRICKS), bad, time.time() - t0))
    return bad != 0


if __name__ == "__main__":
    sys.exit(main())
