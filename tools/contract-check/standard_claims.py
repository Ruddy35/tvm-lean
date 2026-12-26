"""The sentences the page of `contract-check --standard` may print as proved, each with its theorem and with what it does not say: the table of tools/README.md is made of them (`python3
tools/contract-check/standard_claims.py` prints it, tests/run.py compares). An answer is `proved` only if it begins with one of them (`Claim`, standard_answers.py `of`), and nothing else may be said to be
proved: so a new sentence needs a line here first.

What all theorems have in common (`HEAD`): they are about the model of whole transactions, of an account while it exists with this code and data that are an ordinary cell."""

from __future__ import annotations

from words import T

HEAD = """In all of them: `T` is any transaction of the account (an internal, an external, a bounced message, tick-tock) in which a run of the code `C` takes effect, while the code is `C` and the account
exists; `d`, `d'` the data before and after it, ordinary cells; `m` the message. `W` is a list of names (`Tx.Who`); **`m` is of `W`** says: for some name in `W`, `m` is an internal message whose source
address is the one the name gives (the bits in `d` at a place, the hash of a code and data, a key of a dictionary in `d`) and, for a name `fresh`, one that did not come back (`Tx.Fresh`), or `m` has at the place named a signature that is good for the key named and for the
part of the body named. Nothing is said of who sent `m` or why. The fields and lists come from the tool's own search; that they are the ones that matter is no theorem. What an answer needs besides
stands beside it on the page as a condition (standard_rests.py)."""

# key: (the sentence on the page, the theorem in plain mathematics, what it does not say)
CLAIMS = {
    "sends-nothing": ("The contract never sends anything, to anybody.",
                      "In no `T` is a message sent (`Tx.SendsBy []`).",
                      "Gas, fees, rent. What the network itself sends back when a run fails."),
    "sends-told": ("Only ... makes the contract send anything.",
                   "If a message is sent in `T`, `m` is of `W` (`Tx.SendsBy W`).",
                   "To whom, how much, how often. What of `m` is signed. Who can make the address write. An old signed message may be meant."),
    "sends-to": ("Whoever sets off a payment, all of it goes to the address in ...",
                 "Every message sent in `T` goes to the bits that `d` has at one of these places (`Tx.SendsTo`).",
                 "What the one who gets it does with it. Who sets it off, how often."),
    "back-one-within": ("Whoever writes to it gets at most one message back, with no more TON than came with theirs.",
                        "If `m` is not of `W`: every message sent goes to the source address of `m` and carries at most the value of `m`, and there is at most one (`Tx.SendsBack`/`AnswersBy`, `SendsWithin`, `SendsOnce`).",
                        "The fees of that message and the gas may come on top, out of the contract's own TON. What the message says."),
    "one-within": ("For any message it gets it sends one at most, with no more TON than came.",
                   "If `m` is not of `W`: at most one message is sent and it carries at most the value of `m` (`Tx.SendsWithin`, `SendsOnce`).",
                   "To whom, and what it says (tokens move by messages with hardly any TON). Fees and gas on top."),
    "back-within": ("Each message goes back to whoever wrote, with no more TON than they sent.",
                    "If `m` is not of `W`: every message sent goes to the source address of `m` and carries at most the value of `m` (`Tx.SendsBack`, `SendsWithin`).",
                    "How many there are: the sum may be more than came."),
    "sends-back": ("Whatever the contract sends goes back to whoever wrote, to no other contract.",
                   "If `m` is not of `W`: every message sent goes to the source address of `m` (`Tx.SendsBack`/`AnswersBy`).",
                   "What the answer says, and whether the contract that wrote, perhaps at a stranger's word, obeys it."),
    "only-answers": ("By these operations it only answers.",
                     "If `m` is an internal message with this operation and not of `W`: `d' = d`, no code is installed, at most one message is sent, to the source address of `m`, with at most the value of `m` (`Tx.Guarded`).",
                     "What the answer says: that is read off the code."),
    "data-never": ("The data of the contract never changes.",
                   "In every `T`: `d' = d` (`Tx.DataKept []`).",
                   "That the account stays: deleted and deployed anew it has the data it is deployed with."),
    "data-told": ("The data change only by ...",
                  "In every `T`: `d' = d`, or `m` is of `W` (`Tx.DataKept W`).",
                  "What is then written, and out of what. That those named are all the contract obeys."),
    "field-never": ("`field...` never changes.",
                    "In every `T` the bits of `d'` at the place are those of `d` (`Tx.FieldKept s []`).",
                    "The other fields. The account deleted and deployed anew."),
    "field-told": ("`field...` changes only by ...",
                   "In every `T`: the bits at the place are the same in `d'` and `d`, or `m` is of `W` (`Tx.FieldKept s W`).",
                   "The other fields; that this is the only owner or key (it is one the tool saw the contract ask for). What the new value is made of."),
    "names-inside": ("The addresses the contract asks for are in the references of its data.",
                     "In every `T`: `d' = d`, or `m` is of `W` (`Tx.DataKept W`).",
                     "Who an address in a reference is, if a library cell stands in the way there (the name then says nothing)."),
    "code-never": ("The code never changes, by anyone.",
                   "In every state that can be reached the code is `C`; or no `T` installs a code (`reachable`; `Tx.CodeBy []`).",
                   "The account deleted: at its address only the same first code and data can be deployed."),
    "code-told": ("Nothing replaces the code but ...",
                  "If `T` installs a code, `m` is of `W` (`Tx.CodeBy W`).",
                  "Which code. What of `m` is signed."),
    "pays-never": ("The contract never pays for an external message, one that comes from outside the network.",
                   "No run on an external message, whatever its end, comes to an instruction that makes the account pay for gas (`Check.RunsPay`, nobody).",
                   "Messages of other contracts."),
    "pays-signed": ("The contract pays for an external message, one that comes from outside the network, only if it is signed ...",
                    "If a run on an external message `m`, whatever its end, comes to an instruction that makes the account pay for gas, `m` is of `W` (`Check.RunsPay`).",
                    "How often one signed message is paid for: a run that fails afterwards saves nothing, the counter neither. Messages of other contracts."),
    "pays-counted": ("It pays only if the message also carries the counter ...",
                     "As before, and `m` has at its place the number that `d` has at the counter's (`Tx.Counted`).",
                     "The same."),
    "outside-idle": ("A message from outside the network changes nothing here and makes the contract send nothing.",
                     "No external `m` is of any `W`, so it changes nothing, sends nothing and installs no code (`Tx.Guarded`).",
                     "Signatures inside messages of other contracts (that is asked apart)."),
    "outside-none": ("The contract accepts no message from outside the network.",
                     "No external message takes effect (`Tx.ExternalSigned []`).",
                     "The same."),
    "counter": ("Each carries the counter in ... The counter then grows and never becomes smaller.",
                "With `n` the number of `d` at the place: in every `T` it is no smaller in `d'`; if `m` is external, the bits of its body at the place named are `n`, and it is greater in `d'` (`Tx.CounterGuard`). So no external "
                "message takes effect twice in a series of transactions in which the account is not deployed (`no_replay`).",
                "That these bits are signed (a condition, by where the signature is). The same message at another account of the key. The account deleted, or deployed by the first message itself. Messages of other contracts."),
    "counter-inside": ("The same holds of a signed message that another contract brings.",
                       "If `m` is internal, not of `W`, and does anything, it carries `n` and `n` grows (`Tx.InsideGuard`, `no_replay_inside`).",
                       "Messages of `W`, for whom no counter is asked; that no signature is checked on their way is what the tool met, no theorem."),
    "list-told": ("Who may add to the list, or take from it: only ...",
                  "In every `T`: `d' = d`, or `m` is of `W` (`Tx.DataKept W`).",
                  "A malformed dictionary: its names say nothing."),
    "configured": ("That whoever writes, or signs, is the one named there (by the network's configuration) is proved.",
                   "`m` is of the name the configuration gives, the one `T` runs with (`Tx.Where.config`).",
                   "Who that is: whoever controls the configuration can name another. That the configuration is a dictionary of ordinary cells is assumed in the statement."),
    "part": ("Of external (internal) messages only it is proved: ...",
             "One of the rules above, of the `T` with a message of this kind alone (`obeys_ext`, `obeys_int`).",
             "The contract as a whole: what the other kind of message does. So such an answer is `not looked at`."),
}

# the other sentences with the word, by how they begin: labels, headings, what the word means, and those that say what is not proved; none says something of the contract
WORDS = ("No, proved", "Proved, but only if", "Not proved", "Proved: ", "And what is proved here holds only if ", " it is proved: ", "Whoever has a signed message, and anybody can read those",
         "**Proved: ", "**All ", "Proved under a condition: ", "what is proved of it", "What is proved", "As the tool read it off the code. Of this only the rules above are proved.", "**Proved** means: ",
         "**Proved, but only if** means: ", "**Harmless answers.** ", "The rules proved", "Nothing proved", "proved")


class Claim(str):
    """A sentence that is a theorem, by its key in `CLAIMS`."""
    key: str = ""


def claim(key: str, en: str, ru: str) -> Claim:
    assert key in CLAIMS, key
    out = Claim(T(en, ru))
    out.key = key
    return out


def keyed(key: str, said: str) -> Claim:
    """A claim with something added that is none (its exceptions)."""
    assert key in CLAIMS, key
    out = Claim(said)
    out.key = key
    return out


def table() -> str:
    """The table of tools/README.md."""
    return "\n".join(["| on the page | the theorem | what it does not say |", "|---|---|---|", *(f"| {a} | {b} | {c} |" for a, b, c in CLAIMS.values())])


if __name__ == "__main__":
    print(HEAD + "\n\n" + table())
