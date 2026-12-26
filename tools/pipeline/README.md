# The pipeline: an agent writes the rules of a contract, gates refuse the empty ones, the rest is proved

    python3 tools/pipeline/prepare.py CODE DATA PACKAGE                     # what is given of the contract: listing, map, general questions
    python3 tools/pipeline/drive.py PACKAGE JOURNAL --model MODEL           # a blank agent writes rules; it has six calls and nothing else
    python3 tools/pipeline/drive.py PACKAGE JOURNAL2 --model MODEL --critic JOURNAL      # a second one looks for what they forget
    python3 tools/pipeline/report.py PACKAGE JOURNAL --critic JOURNAL2      # the page, English and Russian
    python3 tools/pipeline/score.py KEY.json JOURNALS PACKAGES              # what the authors were worth, on contracts nobody here has seen

`lake build tvm-lean-pipe checkNative` first. The language is described for its author in `skill/LANGUAGE.md`; the way of working in `skill/SKILL.md`.

| File | What it does |
|---|---|
| `lang.py` | the text into trees; everything that is no word of the language is refused with its line (gate 0) |
| `TvmLean/Proofs/Pipe/Rule.lean` | what a rule means, once for the whole language: `Rule.Holds`, over the same `Tx.Env`, data and actions as `contract-check` |
| `TvmLean/Proofs/Pipe/Check.lean` | a rule decided on one transaction; `Rule.not_holds_of_check`: if it says broken, the rule is false of it |
| `emit.py`, `Pipe/Link.lean` | the Lean text for `contract-check`, and a module with a theorem for each rule: what was proved implies `Holds`; so the writer of the text is not trusted |
| `Apps/Pipe.lean` (`tvm-lean-pipe`) | transactions of the model, the rules on them, other outcomes of them, broken copies of the code |
| `runs.py` | the states and the messages: by the fields and messages described, their bounds, the paths of the map, what the author tried; each from everybody the data name and from a stranger |
| `gates.py` | the gates below |
| `prove.py` | `contract-check --engine --data`, a rule not shown left out and the rest proved again, then the meaning; all within a bound the author is told (`most`), 25 s for a rule at an end of a path |
| `submit.py`, `server.py` | one submission; the calls of the agent (MCP). The journal is written here, every submission stays in it |
| `drive.py`, `skill/` | the process of the agent: no tools of its own, no settings, no memory, an empty home |
| `report.py`, `say.py`, `weaker.py`, `score.py` | the page; a rule in words from its tree; what one rule says less than another; the measure |
| `version.py` | the checksums of a run |

## The gates

| Gate | A rule is refused if |
|---|---|
| 0 | it is no word of the language: what would hide a fault has no word (a subtraction, `new.` in an assumption, `then sends`) |
| 1 | what is said of the data is not true of the account's |
| 2a | its premise is true of no transaction that took effect |
| 2b | a part of it does nothing: struck out so that the rule says more, still no transaction breaks it |
| 3 | it, or a part of what it says, is true of a code that does anything: no other data, no other message makes it false |
| 5 | an assumption is true nowhere, or the rules under it do not need it |
| role | an `authority` for whom the contract does nothing it does not do for a stranger |

Beside them: a rule **the contract itself breaks** is no refusal but a finding, with the transaction, and stays in the report whatever the author does next. A number no transaction comes near is said
(`loose`). A rule the contract broke and the weaker one written after it stand side by side on the page; `finish` asks the author what he concluded of every rule ever broken: a flaw, his own mistake, or unclear. **4**: each instruction broken in turn (a check taken out, a comparison turned, operands swapped, the rounding, a constant, the mode of sending, data not stored); of the copies that do harm the report says on how many of the
harmful transactions a rule notices; those that only refuse more or leave a message out are counted apart, and so are those no transaction came to (a measure of the transactions, not of the rules). **6**: for each operation and each part
of its outcome, whether any rule notices when only this part is other.

Gates 2 to 6 are about the transactions tried, which the report counts, with the code they came to. Only what is `proved` is about all of them.

## What cannot be proved yet

Rules with a signature, a record of a dictionary, `out.op`, an `address?` of a message: they are parsed and decided on transactions, and answered `no text`. A condition with products of fields may be too hard for the closers.
What a message carries at least (`out.value >= x`, `=`) is not provable: the network's fees go off it. The templates of accounting ("a share never gets cheaper", "the debts are covered") have their place in the grammar and no words yet.
`only ... changes` needs data described to their end. That a message must be sent cannot be said at all.

## How a series is run

`version.py` prints the checksums of what an agent is told, of the programs, of the Lean sources and of what was built. A series is of one version: write them down first, compare before each run (`version.py --same FILE`); they
stand in every journal and on every page. `drive.py ... --see FILE` writes the whole first request of an agent into FILE without asking the model: all it knows at its start. The program asks other models when requests fail: `served by` in
`JOURNAL.cost.json` says which answered, and a run another model answered in is no run of the one named.

## Tests

    python3 tools/pipeline/tests/run.py              # two minutes: docs, weaker, page, door, tricks
    python3 tools/pipeline/tests/run.py --full       # and what proves: some ten minutes

`docs`: the examples of the skill are in the language. `weaker`: when one rule says less than another. `page`: an author who weakens a rule after the contract broke it has to say why, and the page shows both, whom it costs, and on the Russian
one no English. `door`: the calls, and what they refuse. `tricks`: 26 rules that check nothing, each with the gate that has to refuse it. `proofs` (full): the rules of an author, one of them out of reach, answered within the time said, the
others proved, a false one never.

A pair of teaching contracts to try the whole on: `examples/tab` (`tab.tolk`, sound, with `sound.rules`; `tab-believes`, `tab-twice`, `tab-over`: the same with an error of accounting behind a correct check of who asks).
