# Tools

Small helper scripts for spec indexing, test scaffolding, validation runs, and backlog sync.

## Generate spec index

```sh
python3 tools/gen_spec_index.py
```

Outputs:

- `docs/progress/tvm_spec_index.json`
- `docs/progress/tvm_spec_index.csv`
- `TvmLean/Spec/Index.lean`

## Generate test scaffold + import index

```sh
python3 tools/gen_test_scaffold.py
```

Outputs:

- `Tests/Instr/<Family>/*.lean` skeletons (for missing instructions)
- `Tests/All.lean`

## Generate progress table

```sh
python3 tools/gen_instruction_progress.py
```

Outputs:

- `docs/progress/instructions_full.csv`

## Cell literals for proofs (BOC to Lean)

```sh
python3 tools/boc2lean/boc2lean.py --module TvmLean.Proofs.Contracts.Wallet3Code \
  --out TvmLean/Proofs/Contracts/Wallet3Code.lean wallet3Code=list:tools/txoracle/contracts.txt#wallet3.code
```

Turns any BOC (a file, base64, hex, or an entry of `tools/txoracle/contracts.txt`) into a Lean module
with `def <name> : Cell` as nested cell literals, the BOC, its representation hash and a `#guard` that
the project's BOC reader reads the BOC as the literal (`--kernel-hash`: also a kernel-checked theorem
on the hash). The script's docstring has the details.

## Invariants of a contract over all transactions

> **The answers of `contract-check --standard` made before 27 December 2026 say more than was proved.** The theorems behind them are true, but a review of the words against
> the theorems found 14 ways in which a reader takes more from "No, proved" than they say (a part of a message that is not signed, a message that bounced, a key that signs for two accounts, a receiver that anybody can set, ..).
> Since then an answer that needs more than its theorem says so in the same line, "proved, but only if ...", or is not proved: make old pages anew. The contracts of the review are in
> `contract-check/examples/standard/words`, each with its test.


```sh
tools/contract-check/contract-check list:tools/txoracle/contracts.txt#wallet3.code \
  tools/contract-check/examples/wallet3.lean --name Wallet3
```

From a contract's code (a BOC: a file, or any source of `tools/boc2lean`) and a file with the
invariant of its data (`Inv.lean`: a predicate on the data cell, the definitions it needs, and the
lines `-- contract-check: invariant/params/hints`), generates a Lean module that states, for every
shard account reachable by transactions (any messages, times, configurations, libraries,
tick-tock; from start states and deployments that satisfy the invariant, the theorem's
hypotheses), that the account keeps the code and data satisfying the invariant
(`TvmLean.Tx.Reachable.code_fixed`), and proves its obligation with no proof about the contract:
the code runs symbolically from every state the compute phase may start it from (an external
message, an internal message, tick-tock; global version from 4 and below; any gas, `c7`,
libraries, loaded cells), every path to its end (`ran_case`, TvmLean/Proofs/Check/Tactic.lean).
It checks the module (`lake env lean`, under `--wrap`, e.g. a memory cap) and prints `PROVED` with
the axioms of the theorem and the code's hash (hex and base64, to compare with the network), or `NOT
PROVED` with every path not proved: the kind of transaction, the code position (cell, bit,
instruction), the exit code, the path condition and the goal left. The paths a budget stopped
(`--step-heartbeats`, `--max-steps`, `--timeout`), those where no rule takes the next step, and those
that end with the invariant not shown are counted apart: only the last say anything of the
invariant. Every step and every check has a bound, and a line every 5 minutes says where the runs
stand. `--rule-seconds N` gives each rule N seconds at the end of each path (no bound without it): what no closer shows by then is
reported as not shown there, whatever hangs is given up (TvmLean/Proofs/Check/TimeLimit.lean), and `rules_out_of_time` of the verdict names
those whose time was over, which says nothing against them. `--grace N` is what a check may take after `--timeout` to report and end, before
it is killed. `--only runs_ext,...` checks some kinds of transaction only, `--cut N` sets how often a path is
cut into auxiliary theorems. The runs of a kind of transaction are proved for every global version at once
(`--by-version`: from version 4 on and below it by themselves, twice the time).

A step is taken by the specification of its instruction and one theorem for its exceptions and gas
(TvmLean/Proofs/Check/FastStep.lean); where that does not apply, or everywhere with `--no-fast`, by
`simp` over the goal, several times slower. The end of a loop's condition or body, a write, a lookup, the first or
last key of a dictionary known well-formed (TvmLean/Proofs/Exec/FineDict.lean, FineMinMax.lean) and the address
`REWRITESTDADDR` reads (`Slice.stdAddr`, TvmLean/Proofs/Exec/FineAddr.lean) are such steps too: each by its few
outcomes, what it made a variable of which the run keeps what it is.
What the bits of the code say at a place comes from the theorem of
their first byte (TvmLean/Proofs/Fast/Decode.lean): some 10 ms of the kernel, where the whole decoder takes 150.

`--engine` runs the code by the engine (TvmLean/Proofs/Engine/): a run of the VM from a symbolic state is a
proposition (what is left to show of it) that the kernel computes, some milliseconds for an instruction, and one theorem
(`run_sound`, TvmLean/Proofs/Engine/Run.lean) says that it implies the statement of the run. The search
(TvmLean/Proofs/Engine/Search.lean) follows the forks and proves the loops by induction; the ends of the paths are closed as
without it. A state whose next instruction the engine has no rule for goes on by the steps above, and a kind of transaction
the engine leaves something of is run again without it, so that the verdict is never less than without `--engine`; with
`--engine-only` what is left is reported. It is not available with `--single`.
Where paths come together again the engine does not go on once for each: a state whose shape (the code about to run, the
continuations, the kinds of the values) it has met before is proved for any values of that shape, one theorem of which both are
instances (TvmLean/Proofs/Engine/General.lean). What the invariant speaks of stays: values made of the fields of the data, what
the path knows of them. If the general state fails, for a fact it has lost, the state is proved as it is: nothing is lost but
the time (`engine.general`: 0 never, 1 as described, 2 at once).

`lake build checkNative` compiles the tactics of the runs into a shared library (lakefile.lean; two minutes on 4
cores once the modules are built, seconds after a change), which `contract-check` loads if it is built of the sources
as they are (`--no-native`: not). Without it `lean` interprets them; the steps then take about 15% longer. The kernel
checks the proofs either way.

The verdict for programs is one JSON object in `<out>.json` (`--verdict FILE`), its fields and causes in
`tools/contract-check/verdict.py`, and the exit status:

| status | `verdict` | what it says | read |
|---|---|---|---|
| 0 | `PROVED` | the theorems are in the compiled module, on the standard axioms | `theorems`, `data`, `assumed` (what is to be shown beside the verdict) |
| 1 | `NOT PROVED` | a path ran to its end and the invariant (a rule) was not shown there | `paths` with `end` = `invariant` |
| 3 | `STOPPED` | no such path, but some path was not followed to its end: nothing is said of the invariant | `cause` = `{"kind", "text"}`: `no-rule`, `step-budget`, `max-steps`, `timeout`, `memory`, `checker` |
| 2 | `ERROR` | the question is wrong: usage, an Inv file that does not compile, no BOC | `cause`: `usage`, `inv` |

Each of `paths` has the kind of transaction (`run`), how it ended (`end`: `invariant`, `budget`, `no-rule`, `joined`),
the place in the code (`cell`, `bit`, `instr`), the exit code, the path condition and the goal left.

`--as-library`: the code of the account is not CODE but its library cell (exotic, `02` and the hash of CODE: 23 of the 200
codes the mainnet runs most), and the VM runs what the libraries of the transaction have under this hash. Nothing in the
model says what that is, so the theorem assumes it, and the verdict says so beside `PROVED` (`assumed` in the JSON): *in the
libraries of every transaction the hash ... is that of this code or absent (anything else is a SHA-256 collision)*. In the
statement it is `TvmLean.Tx.LibHolds code` (in `keptInLibrary code`) of each collection the VM may be given (`LibsOf`: the masterchain's public
libraries, the account's own, those of the message's `StateInit`), a premise of every step of `ReachableWith`; a lookup gives
a cell only under its own hash (`lookupLibraryIn?_hash`), so only a second cell with the hash of the code violates it. That
the library is there is not assumed: where it is absent the run fails and commits nothing, which is proved. The global
version is 9 or later (assumed and said too): before it the VM started in a cell with a reference to the library cell.

`--data BOC` gives the account's data: that it satisfies the invariant is proved first and the values
of the parameters are printed. Without it the tool warns: of an account whose data does not satisfy
the invariant the theorem says nothing. What was proved is read from the compiled module by
`tools/contract-check/Verify.lean` (the statements, the axioms, with `--only` too), not from printed
messages; `--recheck` sends the module to the kernel again. `python3
tools/contract-check/tests/run.py [--full]` tests the tool itself.

`tools/contract-check/tolk/` has contracts of Tolk 1.4 (sources, BOCs by the reference compiler,
`compile.sh`, invariants): the code current contracts are made of.

Paths that meet share the theorem of the rest of their run: a cut states the run with what the rest
does not need written out as variables (the gas, the loaded cells, the steps run, the libraries
loaded, the actions written once shown safe, the fuel outside a loop's induction), paths are also
cut where an earlier path was cut or ran from, and a cut whose statement an earlier cut proved is
closed by that theorem (`check_paths`, TvmLean/Proofs/Check/Tactic.lean; the options
`check.reuse`, `check.joinVisited`, `check.cutClean` and `check.cutFuel` turn the parts off).
The runs of a message are stated for an ordinary message cell (`msg.special = false`, which the
`CTOS` of the message needs): `Ran` records it of every compute phase of a transaction of the
model, as in C++ (TvmLean/Proofs/Tx/InMsg.lean); `reachable` is the same theorem.

The invariant speaks of the data by its layout (TvmLean/Proofs/Layout/Field.lean): `Layout.Starts data
[f₁, f₂, ...]`, the data is an ordinary cell that starts with these fields, whatever follows, or
`Layout.Is data [...]`, these fields and nothing more; a field is what an instruction reads, with its
value: `.uint 64 x`, `.int 32 x`, `.stdAddr a`, `.optStdAddr a`, `.msgAddr b`, `.coins x`, `.raw b`,
`.ref c`, `.dict r`. "The owner never changes", for a contract that keeps the owner first, is the whole
file:

```lean
-- contract-check: invariant Inv owner
-- contract-check: params (owner : Layout.Addr)
def Inv (owner : Layout.Addr) (data : Option Cell) : Prop := Layout.Starts data [.stdAddr owner]
```

What follows the fields named is not needed: the run finds it from the code's own reads
(TvmLean/Proofs/Check/Layout.lean). The bits of the data are the fields known and an unknown rest; a read
at the start of the rest succeeds, and the rest is the field read, a new variable within its width, and a
new rest (theorems about every bit string), or fails, as the instruction does on a cell too short. The
report of a path so shows the data it read as `c.bits = owner.bits ++ (natToBits x 64 ++ rest)`, and a
field stored back is the same term. A definition of the data as a term (`Data.encode` among the hints, the
older examples) still works; `examples/layout/` has the invariants of wallet v3 and the simple wallet in this
vocabulary, and test contracts in Tolk: `vault` (with `vaultbug`, where anyone may set the owner: `NOT PROVED`,
that one path), `registry` (a field of each kind), `ledger` and `tariffs` (below).

* **Cells inside the data** (a field `Cell<T>`, a storage split over references): `Layout.At c [...]`, `Layout.Exactly
  c [...]` say the same of a cell `c` that a field `.ref c` names, and the run reads and splits its bits as those of
  the data. `ledger`: "the fee, in the cell `config`, is never above 1000".
* **Dictionaries**: `.dict r` with `Dict.WF r 64` (a well-formed dictionary of 64-bit keys, what the instructions
  need to be read as a map) and `Dict.Vals P r 64` (every value satisfies `P`, a predicate on its cell, such as a
  layout). Both are facts the run keeps as the code sets and deletes, if the value set satisfies `P`
  (TvmLean/Proofs/Check/DictVals.lean); a value a lookup finds is what the map has under the key, `P` holds of it,
  and it is read by its layout. `tariffs`: "no tariff of the dictionary has a fee above 1000". Without them a
  dictionary is any, and every outcome of an instruction on it is a case. A set or a delete on a well-formed
  dictionary fails with a cell overflow only (`Dict.setRes_codes`, `Dict.delRes_codes`, TvmLean/Proofs/Exec/DictCodes.lean).
* **Bits the invariant names only as bits** (`.raw b`: the owner of an NFT collection, an address of any length)
  and the code reads as a field: read anew from there, what the invariant says of them kept for the end.
* **Any other slice** (a message, a cell the run loaded without knowing it) gets a layout at its first read too
  (`check_slice_view`, TvmLean/Proofs/Check/SliceView.lean): a field of a message is a variable within its width, not
  a term over the reads before it (the option `check.sliceView` turns it off). A cut counted from its end (the
  signature of wallet v5, the last 512 bits: `SDCUTLAST`, `SDSKIPLAST`) splits its unknown rest too
  (`check_layout_tail`, TvmLean/Proofs/Check/TailView.lean).

A contract whose code may change (`SETCODE`) adds the line `-- contract-check: code K`: `K` is the
condition on a code a committed run installs, a predicate on the body of the message (`none` for
tick-tock) and the code (e.g. "the body is signed with the owner's key"). The runs are then stated
with the action lists `Acts K` (TvmLean/Proofs/Tx/Acts.lean: the actions of every instruction of the
model, the last `SETCODE` with a code satisfying `K`), and `reachable` holds while the code is the checked
one (`TvmLean.Tx.ReachableWhile.good_codes`, TvmLean/Proofs/Tx/Upgrade.lean): the data satisfies the
invariant while the code is the checked one, and every code the account has is the checked one or
one that `K` admits for the body of some message (`Installable K`; what an installed code does is
not known). `code self` (the last `SETCODE` installs the code itself; with a line `rule` where it comes from `MYCODE`) keeps the statement of a code
that never changes (`TvmLean.Tx.Reachable.code_self`, by `Reachable.spec`).

A rule on the transactions, not only on the data ("only the owner withdraws", "the seqno grows by one, and only with a
signature"), is a line `-- contract-check: rule R`: `R env old new actions` relates what the contract sees of the
transaction (`Tx.Env`, TvmLean/Proofs/Tx/Env.lean: the kind, the sender, the body, the value, the time, ...), the data
cell before (the empty cell if the account has none), and the data and the action list a run commits. The data is spoken
of by its fields, as in an invariant: `Layout.At old [.stdAddr owner]`, and `Layout.Changes old new [.uint 32 n]
[.uint 32 (n + 1)]`, "these fields change so and nothing after them does" (TvmLean/Proofs/Layout/Change.lean). The module
then also has `obeys` and `obeys_tickTock` (TvmLean/Proofs/Tx/Rules.lean): every transaction from a reachable shard
account either applies no committed run (code and data as they were, nothing sent but the bounce) or applies one in the
environment `msgEnv configRoot sa inMsg now lt prevBlocks`, a function of the very inputs of the transaction
(TvmLean/Proofs/Tx/Inputs.lean: the body and the sender are those of `inMsg`, the balance that of the account after the
fees and the credit, ...), of which `R` holds. A path where a rule is not shown is reported with the rule's name.

The messages sent: `∀ o, Tx.Sent env actions o → ...` speaks of every message `o : Tx.OutMsg` that a `SENDRAWMSG` of the
action list sends (`o.dest`, `o.value`, `o.bounce`, `o.body`, ...; TvmLean/Proofs/Tx/OutMsg.lean), and `obeys` says that the
transaction's messages are these and the bounce, bit for bit (`Tx.Sends`). At the end of a path the header is read from the
bits the contract wrote (TvmLean/Proofs/Check/Sent.lean); of a message it did not build itself (one a signed body carries)
nothing is known. With a line `code K` beside the rules (a contract that installs codes) `obeys` is of the transactions
while the code is the checked one.

Examples, without a lemma or a hint: `layout/wallet3-rules.lean`, `layout/vault/vault-rules.lean` (a Tolk contract; every
message goes to the owner with at most the amount asked for), `layout/upgradable-wallet-rules.lean` (with `code K`), and
three that must fail, `NOT PROVED` with the rule named: `layout/vault/vaultbug-rules.lean`, where anyone may set the owner,
`layout/vault/vaultleak-rules.lean`, which pays to an address of the message, and `layout/vault/vault-sent-false.lean`, false
rules on the messages of the sound contract.

### The rules for any contract: `--standard`

```sh
tools/contract-check/contract-check CODE --standard --name Vault --out DIR/Vault.lean
```

No file is asked for: the bytecode is enough. The tool finds where in the data the contract keeps its keys, counters and
addresses, and states and proves who may do what (TvmLean/Proofs/Tx/Standard.lean, tools/contract-check/standard.py):

* an external message takes effect only if signed with a key of the data; one that took effect once never does again, nor any
  other with the same counter: the same body in another envelope, which anybody can make (`no_replay`, over any later
  transactions, while the account is not deployed anew);
* **who pays for the gas**: a run on an external message comes to an `ACCEPT` or a `SETGASLIMIT` only if the message is so signed,
  and carries the counter (`pays_ext`: `Check.RunsPay`, TvmLean/Proofs/Exec/PaysIf.lean). This is about every run, those that
  fail too, of which the other rules say nothing: a wallet that accepts before it checks keeps them all and is emptied by fees;
* of a wallet that reads signatures in internal messages too (v5): such a message does something once (`no_replay_inside`);
* each field of the data, the rest of it, the code: never changes, or only by a message signed with such a key or sent from
  such an address (`Tx.Authorised`), and which; the address may be one of a list in the data (plugins), or that of a contract
  deployed with a code of the data and with the data the code here gives it (a jetton wallet for its minter);
* who makes the contract send messages; to whom it sends (an address of the data, back to the sender), and whether a stranger
  can take out more than he brought, and with how many messages;
* the data always keeps the form the code reads, so that no message leaves data the contract cannot read.

The exit status is 0 if a rule is proved, 1 if none is, and 2 (`ERROR`, with the reason, and no page) if CODE is no BOC or cannot be read, or if every run ended by a fault of
the tool before it looked at anything: that says nothing of the contract.

The runs are followed twice at least. The first time (`Tx.Probe`, TvmLean/Proofs/Check/Standard.lean) every path that commits
is asked which of this holds of it with which places; the places decide nothing, a rule with wrong ones is not proved. Then the
rules that all paths allow are proved as any `rule`, with the form of the data as the invariant. A rule not shown there is
dropped, named, and the rest proved again. If the tool cannot follow one kind of message to its end, or tick-tock, nothing is
said of the contract as a whole, but the rules of the other kind are proved of every transaction with such a message
(`obeys_ext`, `obeys_int`; TvmLean/Proofs/Tx/KindRules.lean), whatever the data. `--timeout` is the time for all of it.

The result, in `DIR`: `Vault.lean` (`VaultExt.lean`, `VaultInt.lean`: of one kind), the module with the theorems;
`Vault.standard.html` (English and Russian; `Vault.standard.md`, `Vault.standard.ru.md`: the same text), a page for people;
`Vault.standard.json` (`answers`: the verdicts by their topics, `questions`: with their words). The page is for somebody who does not program: it begins with how many
of six answers are proved and a table of them, each `proved`, `proved, but only if ...` (`if` in the JSON, with the `conditions`), `not proved` or `not looked at` (standard_answers.py). Then, for each answer that is not proved: that this is
no hole found but something the tool could not confirm to be safe; in one line what to read in the code by hand (`look` in the JSON); and the places, as operations. The words never say
that a stranger can do something, only that the tool did not see the contract check who wrote: more it does not show. The names of the rules, the places in the code, the hashes
are under the line. An answer that rests on an owner or a key is `proved` only if who can change that one is proved too. A question asks what the theorem behind its `proved` says, and where a reader takes more from the
words than the theorem says, the answer has a condition in the same line (standard_rests.py). "All 6 answers are proved" is said only if none has one. **A condition stands unless something was found that lifts it**: silence of the tool is never a reason.
What was found comes from the first run of the engine (`evidence` in the JSON; TvmLean/Proofs/Engine/Reads.lean, `Watch` in Drive.lean), by the instructions that have run and the conditions of the ways; path by path there is none of it, so those answers are weaker.

| condition, or reason for `not proved` | of which answers | lifted if |
|---|---|---|
| the signature does not cover all that the contract reads (`not proved`) | those that trust a key | the signature is first or last and covers the rest (`SigPlace.whole_after`, `whole_last`, TvmLean/Proofs/Tx/Signed.lean), or no part of the message outside of what is signed was read on a way on which a signature is checked, but for the operation if signed messages have only one |
| no signed message can be used twice | the same | the answer on replay is `proved` |
| the key signs for no other account (with the same number) | the same | never yet: a number of the data in the signed part tells accounts apart that have different ones |
| a message that came back counts as an order (`not proved`) | those that trust an address | the rule itself says that it did not come back (`Tx.Who.fresh`): the way asks for the flag, or for an operation other than those of a bounced message |
| nobody else can make the address write | the same | the way asks for an operation (one of a notice, as of tokens that came, is `not proved` anyway) |
| what it does then does not depend on data that strangers may change; these say nothing of an owner | those with anybody named; `owner` | the data change only by those named |
| gas, fees, rent are not counted | `ton` | no `ACCEPT` or `SETGASLIMIT` runs before somebody named is known; what strangers make it send carries just what is left of their message (mode 64); strangers change no data |
| nobody has the account deleted | `owner` | no message a stranger makes it send has the mode +32 |
| it obeys no other address or key than those named | `owner` | every condition on the sender or a signature that the search met names somebody |
| its answers are no orders to whoever writes | `orders` | never yet: what is in them is read off the code |
| no library cell on the way; the list is in order; the configuration names the right one; the contract known by its code lets no stranger ask | those with such a name | never yet: hypotheses of the theorem, or what it does not speak of |
| the counter is signed (`not proved` if it is not) | `replay` | its bits are in what is signed (`SigPlace.counter_after`), wherever a signed message does something |

The questions:

| topic | the question: can a stranger | `proved` rests on | said beside it, not proved |
|---|---|---|---|
| `ton` | take its TON | `SendsBy`, or `SendsTo`, or `SendsWithin` + `SendsOnce` (+ `SendsBack`): the TON of its messages | tokens; the fees of what it sends |
| `orders` | give orders in its name: move its tokens, mint, pay out | `SendsBy` of those the data name; or `SendsBack` (of a large code `AnswersBy`), if no answer the tool saw is an order by a standard | what it sends at the word of others than those named, message by message |
| `owner` | change the owner or the key | `FieldKept` of the addresses and keys the contract asks for | which other fields change at the word of others: balances, reserves, prices |
| `code` | replace the code | `CodeBy`, or a code that never changes | what a new code does |
| `replay` | have a signed message work twice | `CounterGuard` (`no_replay`), or external messages that do nothing | internal messages, which can be repeated |
| `gas` | burn its TON on the fees of external messages | `RunsPay` | what it pays beyond an internal message's own TON |

**The tokens of an exchange, a vault, a lending contract move by its messages** to its token wallets and other contracts, which carry hardly any TON: that a stranger
cannot take its TON says nothing of them. So `orders` names every message it sends at the word of somebody the tool did not see checked (standard_orders.py): to whom, with which operation, what that
does by TEP-74 or TEP-62 (`transfer`: **this moves tokens**), whether the amount and the new owner come out of the message, and whether the tool saw a condition on who wrote.
`SendsBack` alone is no `proved`: a stranger can write by way of the contract's own token wallet (`transfer_notification`), and that one gets the answer
(`examples/standard/orders-back.tolk`). What the messages say is read off the code, not proved; so is which fields change.

**Every sentence the page prints as proved** (standard_claims.py; tests/run.py compares this table with it, and that nothing else is said to be proved):

In all of them: `T` is any transaction of the account (an internal, an external, a bounced message, tick-tock) in which a run of the code `C` takes effect, while the code is `C` and the account
exists; `d`, `d'` the data before and after it, ordinary cells; `m` the message. `W` is a list of names (`Tx.Who`); **`m` is of `W`** says: for some name in `W`, `m` is an internal message whose source
address is the one the name gives (the bits in `d` at a place, the hash of a code and data, a key of a dictionary in `d`) and, for a name `fresh`, one that did not come back (`Tx.Fresh`), or `m` has at the place named a signature that is good for the key named and for the
part of the body named. Nothing is said of who sent `m` or why. The fields and lists come from the tool's own search; that they are the ones that matter is no theorem. What an answer needs besides
stands beside it on the page as a condition (standard_rests.py).

| on the page | the theorem | what it does not say |
|---|---|---|
| The contract never sends anything, to anybody. | In no `T` is a message sent (`Tx.SendsBy []`). | Gas, fees, rent. What the network itself sends back when a run fails. |
| Only ... makes the contract send anything. | If a message is sent in `T`, `m` is of `W` (`Tx.SendsBy W`). | To whom, how much, how often. What of `m` is signed. Who can make the address write. An old signed message may be meant. |
| Whoever sets off a payment, all of it goes to the address in ... | Every message sent in `T` goes to the bits that `d` has at one of these places (`Tx.SendsTo`). | What the one who gets it does with it. Who sets it off, how often. |
| Whoever writes to it gets at most one message back, with no more TON than came with theirs. | If `m` is not of `W`: every message sent goes to the source address of `m` and carries at most the value of `m`, and there is at most one (`Tx.SendsBack`/`AnswersBy`, `SendsWithin`, `SendsOnce`). | The fees of that message and the gas may come on top, out of the contract's own TON. What the message says. |
| For any message it gets it sends one at most, with no more TON than came. | If `m` is not of `W`: at most one message is sent and it carries at most the value of `m` (`Tx.SendsWithin`, `SendsOnce`). | To whom, and what it says (tokens move by messages with hardly any TON). Fees and gas on top. |
| Each message goes back to whoever wrote, with no more TON than they sent. | If `m` is not of `W`: every message sent goes to the source address of `m` and carries at most the value of `m` (`Tx.SendsBack`, `SendsWithin`). | How many there are: the sum may be more than came. |
| Whatever the contract sends goes back to whoever wrote, to no other contract. | If `m` is not of `W`: every message sent goes to the source address of `m` (`Tx.SendsBack`/`AnswersBy`). | What the answer says, and whether the contract that wrote, perhaps at a stranger's word, obeys it. |
| By these operations it only answers. | If `m` is an internal message with this operation and not of `W`: `d' = d`, no code is installed, at most one message is sent, to the source address of `m`, with at most the value of `m` (`Tx.Guarded`). | What the answer says: that is read off the code. |
| The data of the contract never changes. | In every `T`: `d' = d` (`Tx.DataKept []`). | That the account stays: deleted and deployed anew it has the data it is deployed with. |
| The data change only by ... | In every `T`: `d' = d`, or `m` is of `W` (`Tx.DataKept W`). | What is then written, and out of what. That those named are all the contract obeys. |
| `field...` never changes. | In every `T` the bits of `d'` at the place are those of `d` (`Tx.FieldKept s []`). | The other fields. The account deleted and deployed anew. |
| `field...` changes only by ... | In every `T`: the bits at the place are the same in `d'` and `d`, or `m` is of `W` (`Tx.FieldKept s W`). | The other fields; that this is the only owner or key (it is one the tool saw the contract ask for). What the new value is made of. |
| The addresses the contract asks for are in the references of its data. | In every `T`: `d' = d`, or `m` is of `W` (`Tx.DataKept W`). | Who an address in a reference is, if a library cell stands in the way there (the name then says nothing). |
| The code never changes, by anyone. | In every state that can be reached the code is `C`; or no `T` installs a code (`reachable`; `Tx.CodeBy []`). | The account deleted: at its address only the same first code and data can be deployed. |
| Nothing replaces the code but ... | If `T` installs a code, `m` is of `W` (`Tx.CodeBy W`). | Which code. What of `m` is signed. |
| The contract never pays for an external message, one that comes from outside the network. | No run on an external message, whatever its end, comes to an instruction that makes the account pay for gas (`Check.RunsPay`, nobody). | Messages of other contracts. |
| The contract pays for an external message, one that comes from outside the network, only if it is signed ... | If a run on an external message `m`, whatever its end, comes to an instruction that makes the account pay for gas, `m` is of `W` (`Check.RunsPay`). | How often one signed message is paid for: a run that fails afterwards saves nothing, the counter neither. Messages of other contracts. |
| It pays only if the message also carries the counter ... | As before, and `m` has at its place the number that `d` has at the counter's (`Tx.Counted`). | The same. |
| A message from outside the network changes nothing here and makes the contract send nothing. | No external `m` is of any `W`, so it changes nothing, sends nothing and installs no code (`Tx.Guarded`). | Signatures inside messages of other contracts (that is asked apart). |
| The contract accepts no message from outside the network. | No external message takes effect (`Tx.ExternalSigned []`). | The same. |
| Each carries the counter in ... The counter then grows and never becomes smaller. | With `n` the number of `d` at the place: in every `T` it is no smaller in `d'`; if `m` is external, the bits of its body at the place named are `n`, and it is greater in `d'` (`Tx.CounterGuard`). So no external message takes effect twice in a series of transactions in which the account is not deployed (`no_replay`). | That these bits are signed (a condition, by where the signature is). The same message at another account of the key. The account deleted, or deployed by the first message itself. Messages of other contracts. |
| The same holds of a signed message that another contract brings. | If `m` is internal, not of `W`, and does anything, it carries `n` and `n` grows (`Tx.InsideGuard`, `no_replay_inside`). | Messages of `W`, for whom no counter is asked; that no signature is checked on their way is what the tool met, no theorem. |
| Who may add to the list, or take from it: only ... | In every `T`: `d' = d`, or `m` is of `W` (`Tx.DataKept W`). | A malformed dictionary: its names say nothing. |
| That whoever writes, or signs, is the one named there (by the network's configuration) is proved. | `m` is of the name the configuration gives, the one `T` runs with (`Tx.Where.config`). | Who that is: whoever controls the configuration can name another. That the configuration is a dictionary of ordinary cells is assumed in the statement. |
| Of external (internal) messages only it is proved: ... | One of the rules above, of the `T` with a message of this kind alone (`obeys_ext`, `obeys_int`). | The contract as a whole: what the other kind of message does. So such an answer is `not looked at`. |

`shown`: the kernel checked it, on the three standard axioms, and the statement is read back from the compiled module.
`NOT shown`: with the paths that do it unauthorised as far as the tool sees; no proof of a fault. What the messages do, path by
path, is in the words of `tools/contract-map` and is no part of the proof. A line `rules standard` in an `Inv.lean` does the same
with that file's invariant.

**The engine first.** A code of any size is first followed in one search, in which paths that come together are one (tools/contract-check/standard_large.py); path by path, as above, only
one of 800 bytes at most (its BOC) of which the engine did not follow every kind of transaction to its ends, and one with an `Inv` file of the user. `STANDARD_LARGE=1` in the environment: by
the engine alone; `0`: path by path alone. On the examples and the small codes of the corpus the six answers of the engine are the same or more, in a third to nine tenths of the time.
Path by path says besides them, on the page, that the data keep their form (`reachable`), to which addresses of the data everything goes (`SendsTo`), what stays of the data after the known
fields (`RestKept`) and with which exit codes a run fails after the contract has paid; and its rules hold of data in a library cell too. One statement says all, `Tx.Guarded F M D S T K B`
(TvmLean/Proofs/Tx/ActsBy.lean): the data change only by a message of one of `D`, a message leaves only by one of `S`, a code comes only by one of
`K`, the fields `F`, where the addresses and keys of these lists are, change only by one of `M`; but for the messages of `T` the contract sends one
message at most, with no more money than came; and but for those of `B` it only answers: what it sends goes back to whoever wrote (`Tx.AnswersBy`: to the address the message
came from, as the action phase writes it). The lists are found by a first run, which
proves nothing: at each place where the contract changes its data, sends or installs a code the engine notes what the path knows of whom
the message is (TvmLean/Proofs/Engine/Master.lean); the second run proves the statement, over every kind of transaction, for any data. What anybody
may do is in the lists too, by the operation, the first 32 bits of the body (`Tx.Who.op`): so the page has a complete list of what is done at the word of others than those named ("where in the code to look"), with the
places in the code. Where nothing is known of the message the list says `anyInternal` or `anyExternal`, and the answer that rests on it is not `proved`. **A run is never given up because of
one place**: an instruction without a rule, a loop the engine does not close, code out of a message or of the data (a new code that runs at once), an end that is not shown,
the time that is over: from there on the run may do anything, and whoever told it to is in every list. The page says of such an operation that the tool could not
follow what it does, and why; so the lists stay true, only longer than they need be. (States of one shape are proved at once, for any values: a place only such a
state comes to lets go of nothing, the states are then followed as they are.) When the time of the first run is over (0.4 of `--timeout`; an external message and tick-tock have 30 % of what is left each at most, and go first) every
run still open is such a place, "the time is over", and the second run proves with what was found, without another look at the places let go of. For the operations the page also says what is sent: to whom, with which operation,
how much, as far as the first run saw it. A sender whose address the contract computes from a code in its data (another wallet of the same jetton, a pool of a router, an account of an exchange) is one of the named,
by what it is deployed with (`Tx.Who.siblingIn`, TvmLean/Proofs/Engine/Siblings.lean): the code, a reference of the data; and its data taken apart into what the contract that asks puts there, also in the cells
in them (`Tx.InitCells`). The page says whether they name this contract, and what of them is free: whoever deploys such a contract chooses it. A part the tool cannot name is said to be free.
What such a contract asks for is up to its code, which is not looked at. A contract that asks for another of its own code (`MYCODE`: a jetton wallet) names it so (`Tx.Who.siblingOf`), and one whose code is a constant of its code by where that is. Not named: a code out of the message, an address compared by its hash alone, or hashed by `HASHEXT`.

**Harmless answers**: an operation of everybody that is in the list `S` and in none of `D`, `K`, `T`, `B` changes nothing, and sends one message at most, back to whoever wrote, with no more than came. If the tool saw what
the answers are, and none moves something by a standard, such operations are listed apart (`answers` in the JSON); if they are all TON or answers by a standard, `orders` is proved under the condition that whoever wrote takes them for no orders. A notice that tokens
or an NFT came is none of these (a contract may pay for one), nor is a value of the contract's own data that a stranger may have written.
**The counter of what is signed** is a second rule of the same search, `Tx.CounterBy s w q w' q' who` (TvmLean/Proofs/Tx/Counter.lean, tools/contract-check/standard_counter.py):
`CounterGuard` and `InsideGuard` in one, of data that are an ordinary cell, with the counter in the `w` bits at the bit `q` of the body of an external message, in the `w'` at `q'` of an
internal one; the module has `no_replay` and `no_replay_inside` of it. The first run writes at every end which numbers of the data the message carried and whether they grew; if one is
carried by all, the second states the rule beside `Tx.Guarded`, and is repeated without it if it is this one that is not shown. Not stated if a run was let go of (whoever may do anything
may do anything with the counter), and no other guard is known: of a set of the messages seen with a time limit (highload wallets) the page says `not proved`.
The rules speak of data that are an ordinary cell. What this way does not look
at: the form of the data; an address in a cell the data refer to is named as the one there, said if the
references to it are ordinary cells, no libraries. Times (one core, 3 to 10 GB): 459 instructions 3 min
in all, 3619 instructions (a router of a DEX) 6 min for each of the two runs.

What is not stated: that the contract accepts any message at all; that the holder of a key means well. Two things are said without a
theorem: that no instruction but `ACCEPT` and `SETGASLIMIT` makes the account pay for an external message (read off the model:
`GasLimits.changeLimit` has no other caller), and with which exit codes a run may fail after it has paid (a list of what the probe met:
nothing is saved then, the counter neither, and the signed message can be sent again).

Besides an address or a key that lies in the data as it is, the way for large codes names (`Tx.Who`; tools/contract-check/standard_names.py has the words):
an account by its number, in its workchain or in any (`account`), one of a list the data keeps, as the extensions and plugins of wallets (`listedIn`), who signs
with a key of a cell or of a dictionary (`signerAt`, `signerIn`; `CHKSIGNU` or `CHKSIGNS`, whose signature covers no references). The cell is one the data
leads to, or a parameter of the network's configuration (`Where.config`): the elector (1), the config contract (0), the validators of the current set (34).
**Of such a name the page says, beside every answer that rests on it, that whoever controls the configuration can name another, and what is assumed**: the
configuration of the transaction is a dictionary of ordinary cells (`Dict.WF` in the statement itself; the network refuses another, `valid_config_data` in
block.cpp); the same of a list in the data. An account in any workchain is `not proved`: its twin in another can be deployed by anybody. Who may add to a list
is asked of the data as a whole, not of the bit the list is behind. A name that is an address stands in the lists as `fresh`, if every way that rests on it asks for the flag of a bounced message or for an operation: told by it, and the message did not come back (`Tx.Fresh`).
Not named yet: a list behind another optional reference, whose number is no constant.
Contracts: `counter.tolk` (a signed order from outside and inside a message), `counter-inside.tolk`, `counter-reset.tolk` with this guard broken; `configured.tolk`, `numbers.tolk`, `listed.tolk`, and `configured-faulty.tolk`, `listed-faulty.tolk` with each check broken.

Each rule is broken by a contract of `tools/contract-check/examples/standard`: `guarded.tolk` has them all, `faulty.tolk` is the
same without the checks, `wallet3-noseqno.fif` is wallet v3 without the comparison of the seqno (only the replay is not shown),
`wallet3-accept-first.fif` with `ACCEPT` before the checks (only who pays is not shown); `orders.tolk` moves its tokens at anybody's word, `orders-owner.tolk` asks for
its owner first, `orders-back.tolk` sends the tokens on that anybody says have come; `child.tolk` and `children.tolk` obey contracts they know by what these are deployed with, and the second three that are none (an address out of the
message, a code out of the message, the hash of something else than a `StateInit`); `answers.tolk` has two harmless answers and one of each kind that is none.

`--precheck` prints, before a proof, which instructions and control-flow patterns of the code
symbolic execution does not cover (`tools/spec-coverage`, below).

The runs need nothing about the code beyond the invariant (TvmLean/Proofs/Check/Unknown.lean,
TvmLean/Proofs/Check/Loops.lean):

* loads of cells are taken by their outcomes (`check_havoc`): normally or out of gas, with new gas
  and loaded cells (and, for cells that may be libraries, loaded libraries): the cells of a message
  or of a dictionary the code does not know, and those of the code itself, whose gas followed load
  by load is a term that grows with each load;
* dictionaries the code does not know, of a message or of the data: every outcome of a lookup,
  `DICT*GETNEXT`/`GETPREV`/`MIN`/`MAX`, a delete or a set is a case, and what the map of the
  dictionary says of it is added (`check_dict_facts`, TvmLean/Proofs/Exec/Dict/Near.lean: the key
  found by `DICTIGETNEXT` is the least key of the map after the given one, its value the map's);
  an invariant can speak of a dictionary of the data through its map (`Dict.value`, `Dict.WF`);
* calls with arguments and return values (`CALLXARGS`, `RETARGS`, `CALLDICT`), configuration
  parameters (`CONFIGPARAM` of an unknown configuration);
* fees (`GETGASFEE`, `GETFORWARDFEE`, `GETSTORAGEFEE`, ...): any integer, or an exception
  (TvmLean/Proofs/Exec/FramedFees.lean): the run does not know the prices of the configuration;
* a write to a dictionary known to be well formed: the root it leaves, with the equation that says what it maps
  (TvmLean/Proofs/Exec/FineDict.lean); to the empty one, if the invariant speaks of no map: any root;
* after a `COMMIT` the state committed is shown good once: an exception of any later instruction ends the path there
  (TvmLean/Proofs/Check/Committed.lean), and at a cut the data committed is a variable that satisfies the invariant, so the
  paths a wallet has before it commits meet after it;
* the invariant of a loop is found by running it (`exploreLoop`, TvmLean/Proofs/Check/Tactic.lean, and
  TvmLean/Proofs/Check/AutoLoop.lean): first every stack entry is taken to be the same at every iteration; an
  entry a path brings back changed becomes any value of the shapes seen (`null`, an integer, a cell, a slice, ...),
  with the facts about a cell that every path keeps (`Dict.WF`, `Dict.Vals`, `SafeActs`), the data, if the loop
  sets it, any that satisfies the invariant, and the loop is run again, until every path back fits. The gas, the
  loaded cells and libraries, the counters and the action list (`SafeActs`) may always change. Of a cell the loop
  walks down one relation to the cell it started at is tried, that of a walk over an action list (below). What is not
  found: another relation of two entries, or of an entry and the data, and the bounds of an integer. For those a line
  `-- contract-check: loop k Q`, tried first: the top `k` entries may change in any way that keeps `Q` (a predicate
  of `k` values in which the parameters may appear; with a last argument of type `Cell`, of the data too, which the
  loop may then set). The option `check.autoLoop` turns the search off (a loop then changes its top entry only);
* an action list the code takes from a message after checking each node's tag (wallet v5) is a
  `SafeActs` list too (`SafeActs.sendTag`, `SafeActs.terminal`): the loop's invariant is
  `SafeActs node → SafeActs c`, "the list is good if what is left of it is", found by the run (`walkFact`,
  TvmLean/Proofs/Check/AutoLoop.lean), and its end is closed by `SafeActs.of_walk_end`.

`--progress` writes each step to the checker's log (`<out>.log`) as it goes.

`tools/contract-check/corpus/` has invariants of codes that much of the mainnet runs (`tools/corpus`): wallet v3 (r1 and
r2), the highload wallet v2r2, the jetton wallet `jetton_wallet_v1`, the highload
wallet v3r1 (its external messages proved; its internal ones not: it takes an action list from a message of its own and
puts `SETCODE` of its code after it, and that the last `SETCODE` decides is not in the statement) and the governed jetton
wallet (its code, a library, checked by itself).

`tools/contract-check/examples/` has the invariants of wallet v3, wallet v2 and the simple wallet
(the code and the key never change), and a false one of wallet v3 (the seqno is always 0: `NOT
PROVED`, the path of an accepted external message); of the highload wallet v1 (`DICTIGETNEXT` over a
dictionary of the message), the simple wallet with procedures (`CALLDICT`), the restricted wallet v1
(calls with arguments, `CONFIGPARAM`), the highload wallet v2 (a dictionary in the data and a loop
over it) and an upgradable wallet (`upgradable-wallet.fif`, assembled into
`upgradable-wallet.boc` by the reference Fift: an external message signed with the key may install a
new code; the condition `Signed key`). The modules TvmLean/Proofs/Check/Contracts/*.lean were
generated from some of them (`--out` there). It also has the invariants of the corpus of mainnet
contracts (`Tests/Tx/Corpus.lean`). The jetton wallet and the jetton minter of TEP-74, the NFT item and
the NFT collection of TEP-62 (`jetton-wallet.lean`: the owner, the master and the wallet code never
change, the balance stays a `Coins` amount; `jetton-minter.lean`: the code of the wallets never changes;
`nft-item.lean`: the index and the collection; `nft-collection.lean`: the content, the code of the items
and the royalty) state the layout of the data and nothing else: no definition of the data, hint, lemma or
loop invariant; so do wallet v4r2, wallet v5r1 and the highload wallet v2 (`wallet4.lean`, `wallet5.lean`,
`highload-wallet-v2.lean`: the code, the key and the subwallet or wallet id never change, the seqno never
decreases), the invariants of their loops found by the runs. `highload-wallet.lean` (v1) has a definition of the data
and lemmas about its reads, the other way to write an invariant. The script's docstring has the details.

`examples/storage.lean` is TON Storage (`list:tools/txoracle/contracts.txt#storage.code`, the code
of `storage-contract-code.boc`): the data is `Contracts.Storage.Data.encode d` within its widths (the
layout, TvmLean/Proofs/Contracts/StorageData.lean, and its reads, StorageRun/Read.lean, as hints),
its provider, Merkle root, file size, rate, longest span paid, client and torrent hash never change,
and an active contract stays active. Its runs take what TvmLean/Proofs/Check/Framed.lean adds to the
steps (`check_extra_step`): `CTOS` of a cell of the message and `DICTUGET` on a dictionary of the
body by the framed rules (any slice, any value, or an exception), `LDMSGADDR` of any slice, `CTOS` of
data the run wrote (ordinary by definition), an exception that ends the run closed at once (kept as
`VmState.raiseDead`), `c7` after `RAND` made a variable again (TvmLean/Proofs/Check/Forget.lean);
its Inv file tags with `check_close` (TvmLean/Proofs/Check/Attr.lean) what the ends of the paths
unfold (`Data.encode` written out, compared with the cell the code built); they are written out in
the goal, not in the hypotheses, so a bound of the invariant on such a definition is best written
out too (the jetton minter's `(natLenBits d.supply + 7) / 8 < 16`, not `coinsLen d.supply < 16`:
else a closer may not match the goal with the hypothesis). Its two runs of internal
messages take nearly all the time; `--split` checks the six runs at once, in processes of their own
(in one module Lean checks them one after another).

### The books of a contract: whose money the numbers are

Who may do what is seen in the bytecode; which number of the data is whose money is not. A file says it, a person's or an agent's, and the kernel proves that the
numbers add up (TvmLean/Proofs/Books/Spec.lean):

```lean
-- contract-check: rule Books.Kept token0
-- contract-check: rule Books.Owed shares
-- contract-check: rule Books.Share [[reserve0], [reserve1]] [supply] []
-- contract-check: rule Books.Fair 0x20000002 [([reserve0], token0.comes), ([reserve1], token1.comes)] [supply] shares.goes
import TvmLean.Proofs.Books.Close
```

An `Account` is where in the data an asset (or a debt) is counted, whose word it is that so much of it came and in which messages, and which messages of the contract
order it to be paid. The four statements are about one transaction, whatever the data (an ordinary cell) and the message:

| statement | it says | it lets through |
|---|---|---|
| `Kept` | what is counted after, with all that the messages sent order to pay, is no more than what was counted before with what came | debts that are forgotten |
| `Owed` | what is owed before, with all that is promised, is no more than what is owed after with what was given back | assets counted twice |
| `Share` | the product of the reserves over the supply (to the same power) does not fall | anything once the supply is zero; harm to who pays in |
| `Fair` | who pays in gets one share at least, and no less than the exact number less one | |

`Kept`, `Owed` and `Share` belong together: each alone lets a mistake through. That something put in and taken out at once gives no more than was put in follows from them
(`Books.same_supply`, `Books.share_trans`). What came counts only from those named: without a check of the sender `Kept` fails. **A message of an operation the
description does not name fails the statement**, it does not count as nothing. A tolerance there is none.

What they do not say: that a message can be sent at all; that whoever is believed tells the truth (the statements about a pool are not about the contract that keeps its tokens);
that a price or its decimals are right. A wrong description is not proved, or is beside the point: read which fields it names.

Run with `--engine`. At the end of a path the numbers written are followed to the reads they come from, a rounded division is an integer known by its product with the divisor,
and the inequality left is refuted by a certificate, a sum of products of the path's conditions (`books_arith`, TvmLean/Proofs/Books/Arith.lean): found by a linear
program, checked by the kernel. Bodies in a reference or in the message; not known: a message with a `StateInit`, sums over dictionaries, amounts in a cell the data refer to.
`BOOKS_LOG=FILE` writes what was tried.

```sh
python3 tools/contract-check/books.py CODE.boc BOOKS.lean --runs 3000
```

looks for a concrete run of the model that breaks a statement, among data and messages of small numbers, and shows the smallest: "not proved" says nothing of the contract, such a run does
(`TvmLean/Proofs/Books/Decide.lean`: it is proved that the program says no only where the statement is false). None found proves nothing.

`tools/contract-check/examples/books`: `pool.tolk`, a product pool, `PROVED` in four minutes (439 bytes), and eight twins with one mistake each (a rounding, an update left out, a missing check
of the sender, a unit mixed up), each refused by the statement it breaks and broken by a run.

## The behaviour map of a contract from its bytecode

```sh
tools/contract-map/contract-map code.boc --name MyContract --lang en,ru --out map/
tools/contract-map/contract-map list:tools/txoracle/contracts.txt#wallet3.code --name Wallet3 \
  --check 200 --state list:tools/txoracle/contracts.txt#wallet3.data \
  --message list:tools/txoracle/contracts.txt#wallet3.msg.ok
```

Every path of a run of the code, for each kind of transaction, with no invariant: the conditions of the
path, the exit code, the new data and the output actions as terms of the old data and the message. Writes

* `<name>.md`, the page for people (`--lang en|ru`, several: one page each): first the answers for a reader who is no
  programmer (who can change what, who can take money out, whether the code can be replaced, what happens with a wrong
  message); then in short what the contract stores, who can do what (one line per right and message, what its paths have in common first),
  what can leave the account, what can change the code, what to look at (flags), which messages it
  understands; then the exact table, a row per path; the runs that fail, by exit code; what is not covered;
* `<name>.json`, the same for tools: conditions and terms as small trees (described at the top of
  TvmLean/Proofs/Check/MapReport.lean), each with its Lean term;
* `<name>.lean`, the module it checks, kept as `<name>.olean`: `--again` reads the JSON, the page and `--check`
  out of it without a new run; `--report MAP.json` makes the page only.

The command `contract_map` (TvmLean/Proofs/Check/Map.lean) runs the code symbolically as contract-check does and
collects the ends of the paths into an inductive predicate `<kind>.Path`, a constructor per path, with the theorem
`<kind>.complete`: whatever a run commits, from any message, gas and libraries, is an instance of a
constructor. The map is stated over the environment of the run (`Tx.Env`, TvmLean/Proofs/Tx/Env.lean): the message with
its header, the sender, the value, the balance, the time are those of the transaction. `complete` says that every
committed run of the compute phase in an environment (`Tx.RanIn`) is on the map, `Complete.emulate` and
`Complete.tickTock` (TvmLean/Proofs/Check/MapTx.lean) that every transaction of the account is, in the environment computed
from its inputs (`msgEnv`). So a path cannot be missing: a path the exploration loses is a hole in the proof. In detail:

* the data is any ordinary cell unless `--data` gives what is known of it (a file as contract-check's
  `Inv.lean`; an account without data runs as one with the empty cell). The cells of the data and of the message get
  their layouts from the reads of the code (TvmLean/Proofs/Check/Layout.lean): a field is a variable of the path, and
  on the page `field0`, ..., `msg.arg1`, ..., or a name of a standard (TEP-62, TEP-74, ...) by the op code, marked
  as a hint, or of a Tolk ABI (`--abi`);
* a loop is a predicate of its own that refers to itself: one case per way around it ("again, from this
  state") and per way out, whatever the number of rounds; no loop invariant is needed. The theorem holds
  by induction on the steps left. A loop inside a loop, or a cut of a loop's body, has the predicate of the loop around it
  as a parameter, for its paths that come back there (a nested inductive);
* the header of an internal message is known as the transaction reads it (`IntHeader.layout`,
  TvmLean/Proofs/Layout/Header.lean), so a contract that parses `in_msg_full` reads the sender, the value, `fwd_fee` of the
  environment, as one that takes them from `c7` (`INMSG_SRC`) does; of `c7` it knows what the network puts there
  (`Env.Params`);
* an instruction on a dictionary the run does not know leaves any value its kind allows, and the path keeps what it was asked and
  what it gave (`Framed.Found`: "`cell1` is the value of the dictionary `field3` at the key ..."): an address found in a
  dictionary of the data is a right like a stored one. After a `COMMIT` its exceptions end the run with what was
  committed, whichever they are: one path "the state of the `COMMIT` stays, with any exit code", not one for each;
* a place the exploration does not go on from (an instruction without a specification, a step over
  `--step-heartbeats`, the steps of `--max-steps` or the time of `--seconds` used up) is a path too, `unmapped`: "the
  run commits what it commits from this state". The page and the last lines of the output say where. So a map cut short
  is still one, with its theorem; with `--timeout S` the exploration ends after 3/5 of the time and leaves the rest for
  the proof;
* conditions on the gas and on the limit of library loads are not kept (a run that commits had enough of it; a
  run that reads its gas says `GASCONSUMED`), nor facts true of every value;
* the runs that commit nothing are listed, each end once, those after `ACCEPT` apart (they cost the contract its gas), but
  the theorem is not about them; out of gas is not listed;
* the words are a reading of the terms; the flags are heuristics on them, not proofs: data changed or
  actions sent with no condition on the sender or a signature, `ACCEPT` before any such condition, send modes with 128 or
  32 or chosen by the message, `SETCODE` and library changes, failures after `ACCEPT`;
* `--check N`: N concrete runs of the model per kind of message against the map (from the data `--state`; messages at
  random, or `--message` for external ones and `--body` for internal ones, as they are and changed a little; senders at
  random, from the data and `--address`): each run that commits must be on exactly one path, with its exit code, data
  and actions. A path with a variable that its equations do not give (what came out of a dictionary) is counted apart.
* `--runs N`: N runs of the model for each path, built out of its conditions (tools/contract-map/cases.py: the equations
  solved, a signature made with a key drawn there): which paths were taken. One never taken may need more than the page says, or never
  happen.

`python3 tools/contract-map/tests/run.py` tests the words, with `--full` also the maps of `vault` and of `vaultbug`, the same
contract with a message that lets anyone set the owner: the page of the second must say so, that of the first must not.

## What symbolic execution covers: instructions, patterns, a contract's code

```sh
export LEAN_NUM_THREADS=1   # processes × threads within the cores: overloaded, probes hit their timeout
python3 tools/spec-coverage/spec_coverage.py patterns --jobs 12 --timeout 2700 --save   # --regen: probes.txt by fift
python3 tools/spec-coverage/spec_coverage.py inventory --deep --jobs 14 --save --raw inv.tsv
python3 tools/spec-coverage/spec_coverage.py precheck --save   # the codes of contracts.txt; after inventory (forms.json)
python3 tools/spec-coverage/spec_coverage.py inventory --from-raw inv.tsv --md docs/audit/spec-coverage.md
tools/contract-check/contract-check list:tools/txoracle/contracts.txt#wallet3.code --precheck
```

`inventory`: every one of the 919 instruction forms of the decoder (the opcode ranges of
`third_party/tvm-specification`), sampled over its arguments and decoded by the model, classified in
the environment of `tools/contract-check` (`tools/spec-coverage/SpecCoverage.lean`, run by
`lake env lean`): a `vm_spec` lemma that `vm_step` uses for it (its left side unifies with the
instruction; a lemma one of whose conditions is then closed and decides to `false`, as `mode ≠ .del`
of `Spec.dictSetGet*` on a `DELGET` form, never fires and does not count), or its handler, statically (the VM
programs it runs: computed by a `vm_run` lemma, unfolded, or blocking) and, with `--deep`, by running
it on a symbolic stack of its signature; the lemmas of `TvmLean/Proofs/Exec/` that contract-check does
not import are counted apart. Writes the table per family (`docs/audit/spec-coverage.md`) and the
result per form (`tools/spec-coverage/forms.json`). `patterns`: the control-flow patterns (calls with
closure data, loops, `TRY`, `CALLDICT`, `RUNVM`, actions, unknown dictionaries, configuration
reads, ...), each tried by small codes (`probes.fif`) run by `ran_case`; results in
`probe-results.json`. `precheck` (or `contract-check <code> --precheck`): the code reachable from a
contract's code (implicit `JMPREF`, `PUSHCONT`, `CALLREF`, `IF*REF`, the procedures of
`DICTPUSHCONST`) disassembled and classified, with the patterns it uses: the gaps before a proof
starts (`--save`: the summaries of the codes of `tools/txoracle/contracts.txt` for the document).
The Lean side needs the proof library's modules of `TvmLean/Proofs/Exec/` built (some 2 GB of
memory per process); `--deep` takes about an hour with 12 processes on a 16-core server.

## Oracle parity sweeps (Lean vs Fift runvmx)

Run per-instruction parity in parallel (all instructions by default):

```sh
tools/run_oracle_validate.sh --jobs 12 --variants 20 --code-variants 8 --cases 20
```

Notes:

- `--cases auto` resolves to `variants * code-variants` to saturate the generated code×stack matrix.
- Real-time per-instruction PASS/FAIL lines are printed to stdout.
- Progress is also appended to `oracle/runs/<ts>/progress.log`.

Run the extensive all-instruction multi-seed matrix:

```sh
tools/run_oracle_validate_extensive.sh
```

## Replay of mainnet transactions

`tools/replay` takes real transactions of the TON mainnet with everything their execution depends on (the
account before them, the message, the configuration, the libraries, the block's time, logical time and random
seed, the previous blocks) and runs them through the reference C++ and through the model:

```bash
python3 -m venv venv && venv/bin/pip install pynacl pycryptodomex
curl -o global.config.json https://ton.org/global.config.json
venv/bin/python tools/replay/collect.py --servers global.config.json --out DIR --plan plan.json
venv/bin/python tools/replay/cpp.py --data DIR          # C++ against the chain; TVMLEAN_EMULATOR_LIB
lake build tvm-lean-replay
.lake/build/bin/tvm-lean-replay --data DIR DIR/cases/*.jsonl > DIR/model.jsonl
venv/bin/python tools/replay/report.py --cases DIR/cases --model DIR/model.jsonl
```

`collect.py` asks public servers only: the liteservers of the global configuration that keep all blocks and
states (2019 to October 2026 and the last day) and, for what they do not hold, the liteserver queries of
tonapi.io. The hash of every block and account state is checked: the transaction names the hash of the state
before and after it. `sample.py` makes a small fixture; the one of the repository, one configuration for every
global version from 0 to 16, is checked against the hashes of the chain by

```bash
.lake/build/bin/tvm-lean-replay --check --data fixtures/replay fixtures/replay/cases.jsonl
```

## The contract codes the mainnet runs, and the tools on them

`tools/corpus/corpus.jsonl`: the 200 codes (mainnet, both workchains) that ran the TVM most often from 2025-01-01 to 2026-12-22, 96 % of the
1 839 562 446 such transactions; for each its BOC, the number of runs (by external, internal messages, tick-tock), gas and accounts,
the interfaces and names tonapi.io knows, up to three real accounts with their data cells, and the libraries it needs (`libs.jsonl`). Made by

```bash
P=venv/bin/python     # as for tools/replay, with pyarrow
$P tools/corpus/usage.py --out USE                                      # every transaction by code hash: 721 days, 25 minutes, goes on where it stopped
$P tools/corpus/usage.py --out USE --codes codes.json --top 200
$P tools/corpus/corpus.py --servers global.config.json --archive 14,15 --codes codes.json --out DIR --names
```

The counts come from a public index (AWS public blockchain data), codes and data from public liteservers; a code is checked by its hash, the data
is what the server answers. The tools on every code, as a queue over several servers (`scripts/server/dispatch.py`), and what stops them, by the
share of the real transactions behind it:

```bash
tools/corpus/run.py tasks --tag base1 --tree '~/ws/wt/T' --timeout 600 > q.jsonl     # T: a built tree on every server; tools/corpus and the corpus in ~/ws/corpus there
scripts/server/dispatch.py --servers servers.txt --tasks q.jsonl --out logs/base1
tools/corpus/run.py report logs/base1 --md docs/audit/corpus.md
tools/corpus/run.py tasks --tag base2 --after logs/base1 --only 'JMPX|time' > q2.jsonl    # again only what this cause stopped
tools/corpus/run.py report --tool standard logs/std1      # of runs of `tasks --tool standard`: the six questions by the share of the runs, and what stops the most used codes
```

## Path-complete check of C++ handlers (KLEE)

KLEE runs the C++ handler of one instruction form of the reference (ton @ 3d478cb) on a symbolic
input and finds the feasible C++ paths through it, with one concrete input per path; each input
is then run on the Lean model and on C++ (`fift runvmx`, as the oracle suites), and compared with
the paths the existing oracle and fuzz suites take. On a build server (no root needed), from the
repository root:

```sh
tools/klee/setup.sh                 # once per server, ~3 min: everything under ~/ws/klee
tools/klee/build.sh                 # ~3 min: ~/ws/klee/build/harness.bc (KLEE) and replay (native)
lake build tvm-lean-tests
tools/klee/run.sh ADD.G 600         # KLEE on one family and class, ~/ws/klee/runs/ADD.G
tools/klee/measure.sh               # every run: Lean vs C++ at versions 0..16, coverage, missed
PART=1/2 tools/klee/all.sh 120      # build, every run of half of the families, measure.sh
tools/klee/build.sh --native        # locally, no setup: replay only (system clang/LLVM 18)
```

- `setup.sh`: LLVM/clang 18, cmake, ninja, Z3 and sqlite from conda-forge (micromamba), libc++
  and libc++abi as bitcode (wllvm, single-threaded, as KLEE's own scripts build them),
  klee-uclibc, KLEE 3.3, the reference sources at the commit. Each stage is skipped when done.
- `build.sh`: the VM (dispatch, opcode tables, every op family), cells, slices, builders,
  dictionaries, BOC, the bigint and the parts of tdutils they use; with `TONOPS=1` (the default)
  also `tonops.cpp` with the TL-B code `tlbc` generates from `block.tlb` (tlbc is built from the
  reference too), `block-parse.cpp`, `mc-config.cpp`, `transaction.cpp` (fee computations), the
  HASHEXT hashers and keccak. Compiled to one bitcode module against KLEE's libc++. Replaced:
  digests (cell hashes, HASHEXT) by a counter (unique per computation, not per content), the
  signature and curve libraries of tonops by stand-ins that succeed when the first input byte is
  even (`harness/tonops-stubs.cpp`: KLEE takes both outcomes; the real C++ may take the other one
  on a KLEE case), the TL-generated network API by declarations (`harness/compat/auto`), crc32c by
  a software one, `std::mutex`/`std::thread` by single-threaded stand-ins (`harness/compat`). The
  one source change: hooks where `VmState::step()` starts and where the step ends (after its gas
  check, or where the VM catches what it threw). Every basic block of the TON code reports its id
  (`cov_instrument.py`): over a window of execution the ids give three path signatures: the block
  sequence (the exact path), the set of block-to-block edges (the path up to loop iteration
  counts), and the coarse one, the set of edges between the blocks outside the folded functions
  (everything outside namespace `vm`: BigInt, refint, bitstring, `Ref`, library templates; the
  bit-level methods of `CellSlice` and `CellBuilder`; destructors), the handler-level path. The
  same module is linked natively as `replay`.
- `gen_families.py` (run by `build.sh`): the family table from `docs/progress/tvm_spec_index.json`,
  one family per instruction form and one per opcode range no form has (`GAP_<opcode>`: the
  dispatch's and the handlers' invalid-opcode paths). A family lists its code cells (every opcode
  with its immediate arguments: arguments of up to 4 bits all, wider ones at their bounds; inline
  data and references; a variant short of a data bit or a reference; the opcode cut by its last
  bit), its stack slots from the stack signature (declared types and one wrong one; integers by
  role: arithmetic values, keys, small values, bit widths, indices and counts, reference counts,
  checked numbers, shift amounts) and its stack depths. `--list` prints it, `--runs` the runs.
- `harness/harness.cpp`: the input of a run `<family>.<class>`: the global version (0..16,
  symbolic), the stack entries of the slots (integers of the slot's role: symbolic int16, int64,
  +-2^k+d near the word and 257-bit bounds, any 257-bit value, or values around the bounds of
  widths, indices and counts; cells, slices and builders of boundary bit lengths with symbolic
  bits and 0/1/3/4 references, a library cell; tuples of boundary sizes and nested; three concrete
  dictionaries), the code cell, the stack depth. Opcodes, stack indices, widths and key lengths are concrete on each path
  (symbolic, they turn the dispatch's table lookup and every later stack or bit access into
  symbolic-pointer reads, and the solver into the bottleneck). Classes: `S` gas limit symbolic in
  0..4000; `G` 10^6; `N` 10^6 with a NaN on the stack; `C` (control-flow families) the registers
  c0..c2 and the continuations on the stack (ordinary ones, with code, with an argument count,
  with c0 saved) made by a code prelude, and a window that follows the control transfer through
  the VM's implicit RET/JMPREF steps and exception handling up to the next instruction; `T`
  (tonops that read c7) a symbolic c7 as a tuple token, installed by a prelude (`POPCTR c7`):
  parameters with symbolic times, balances and fees, the unpacked config with storage, gas and
  forwarding prices in their TL-B forms; `D` (families with a dictionary on the stack) a
  dictionary of every shape of 1-3 entries: any set of 4-bit keys, or 8-bit keys from boundary
  patterns, concrete on each path (symbolic key bytes made the labels' lengths symbolic offsets and
  the solver the bottleneck; its own class: the key sets multiply the paths). The instruction runs
  through `VmState::run`.
  `replay sample <run> <n>` builds n random inputs natively (a smoke test of a family).
- `run.sh <run> <seconds>`: KLEE (`--libc=uclibc --libcxx`, C++ exceptions included; depth-first:
  random-path and coverage-guided search crashed KLEE or kept tens of thousands of states without
  finishing one). `info.txt` says whether the exploration finished (`finished yes`: KLEE ended by
  itself with no state cut short) and the tests and paths; `cases.tsv` holds each test as a case
  (the three signatures, version, gas, code BOC, oracle stack tokens), made by `replay ktest`,
  which reruns each test natively and checks it takes the path KLEE recorded; once replayed, the
  tests are deleted and `cases.tsv` keeps each exact path's first case and at most `KEEP` (300)
  others. A run with a `done` file is skipped (all.sh resumes).
- `measure.sh [paths|all]`: the cases of all runs as case lines (`Tests/Harness/CaseFile.lean`),
  run back through `replay cases ALL` (each must take KLEE's path again); on the Lean model and C++
  (`tvm-lean-tests --cases-file`, `runOracleCase`: exit code, gas, stack, c4/c5 hashes): `paths`
  one case per edge path of each family at every version 0..16 and at most `OWNCAP` (100) cases
  of each run at the version KLEE found them at, `all` every kept case at every version; every
  suite's oracle and fuzz cases (`--dump-cases`, without those of `Tests.Gen.Klee`) through
  `replay cases ALL` at every version: the steps of every family in them; `coverage.tsv` per
  family: runs, finished, tests, KLEE's exact/edge/coarse paths, the suites' paths, how many of
  KLEE's the suites take, the missed ones; `missed.tsv`: one case per missed coarse path (`C`) and
  per missed edge path whose coarse path is taken (`E`).
- `klee_cases.py lean docs/progress/tvm_spec_index.json <measure>/missed.tsv...`: one case per
  missed coarse path as `Tests/Harness/Gen/Klee.lean`, each under the suite of its opcode (a
  `GAP_` opcode: the suite of the form just below it); `Tests.Gen.Klee` adds them to the suites'
  oracle cases (run at every version like the rest). Edge paths whose coarse path the suites take
  differ only inside the folded functions, which the Lean model has no counterpart of (`--edges`
  adds them anyway).

## Collect and promote diff fixtures

Build collector and sweep:

```sh
export TON_FIFT_BIN=/path/to/ton/build/crypto/fift
export TON_FIFT_LIB=/path/to/ton/crypto/fift/lib

cd diff-test/collector
npm ci
npm run build
npm run sweep -- --since 2026-02-06 --until 2026-02-07 --max-fixtures 500 --keep-fixtures --out-dir ../work
```

Test scratch fixtures:

```sh
lake exe tvm-lean-diff-test -- --dir diff-test/work --strict-exit
```

Promote one validated fixture:

```sh
python3 tools/promote_fixture.py diff-test/work/<fixture>.json
```

## Sync Linear backlog (bulk)

This repo tracks the full TVM instruction backlog in Linear (one issue per instruction + one issue per Fift alias).

The `tools/linear_sync.py` script syncs Linear against `docs/progress/tvm_spec_index.json` using the Linear GraphQL API.

Dry-run:

```sh
python3 tools/linear_sync.py
```

Apply (creates/updates issues):

```sh
cp .env.example .env  # then set LINEAR_API_KEY=... (or export LINEAR_API_KEY in your shell)
LINEAR_API_KEY="lin_api_..." python3 tools/linear_sync.py --apply
```

The sync script also reads `LINEAR_API_KEY` from `.env` at the repo root (if present).

Normalize/upgrade older issue descriptions to the canonical template:

```sh
python3 tools/linear_sync.py --apply --sync-descriptions
```

Verify completeness (expects 919 TVM + 116 Fift):

```sh
python3 tools/linear_sync.py --verify
```

## Create standard subissues (ws/*)

To keep “one PR per issue”, we work in subissues labeled `ws/*` (impl/tests/diff/spec-audit/proof) under each
instruction issue.

Dry-run:

```sh
python3 tools/linear_subissues.py
```

Apply (bulk create missing subissues):

```sh
python3 tools/linear_subissues.py --apply
```

## Auto-create PRs for completed Codex tasks

When issues are delegated to Codex via Linear, Codex will usually post a comment and create a cloud task, but **PR
creation still requires a `/pr` call**. This helper automates that step.

Setup:

```sh
cp .env.example .env
# set CODEX_TOKEN=... in .env (kept local; gitignored)
```

One-shot run (recommended for cron):

```sh
python3 tools/codex_autopr.py --once
```

Daemon mode:

```sh
python3 tools/codex_autopr.py --watch --interval-seconds 60
```

Notes:

- The script only targets tasks whose Codex `environment_label` contains `tvm-lean` (configurable via `--env-label-substr`).
- Local state is stored in `.autopr/state.sqlite3` to avoid duplicate PR creation attempts.

## Auto-merge PRs (local daemon)

GitHub Actions scheduling is too coarse for “merge within ~1 minute”, and Codex approvals are currently signaled via
GitHub reactions. This daemon enforces the rules locally and merges PRs automatically.

Setup:

```sh
cp .env.example .env
# GitHub auth: set GITHUB_TOKEN=... in .env, or rely on an existing GitHub CLI login (`gh auth login`).
```

One-shot run:

```sh
python3 tools/github_automerge.py --once --verbose
```

Daemon mode (recommended):

```sh
python3 tools/github_automerge.py --watch --interval-seconds 60 --verbose
```

Defaults (configurable via flags):

- Only considers PRs whose head branch starts with `codex/` (set `--head-branch-prefix ''` to disable).
- Requires `Lean` + `Collector (TypeScript)` checks to pass.
- Requires a `+1` reaction from `chatgpt-codex-connector[bot]`.
- If a PR is behind `main`, it triggers “Update branch” and re-checks on the next cycle.

## GitHub → Linear backflow (close PR as “not planned”)

If you close a PR as “not planned”, it usually means the corresponding Linear issue should go back to `Todo` and be
unassigned from Codex.

Setup:

```sh
cp .env.example .env
# set LINEAR_API_KEY=... in .env (kept local; gitignored)
# GitHub auth: set GITHUB_TOKEN=... in .env, or rely on an existing GitHub CLI login (`gh auth login`).
```

One-shot run:

```sh
python3 tools/github_linear_backflow.py --once --verbose
```

Daemon mode:

```sh
python3 tools/github_linear_backflow.py --watch --interval-seconds 60 --verbose
```

Notes:

- Only scans PRs whose head branch starts with `codex/` by default (set `--head-branch-prefix ''` to disable).
- Detects the Linear issue id from the PR title / branch (e.g. `TVM-5997`).
- Resets the Linear issue state to `Todo` and clears assignee/delegate if it looks like Codex.
