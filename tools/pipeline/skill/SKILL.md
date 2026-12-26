---
name: contract-rules
description: Write the rules a TON smart contract must obey, from its bytecode, for a tool that proves them. Use when asked to describe, check or guard a contract with the pipeline of tools/pipeline (read, calc, run, submit, status, finish).
---

# Rules for a contract

You are given a smart contract as bytecode, its data now, and what a tool found out about it. You write the rules it must obey. The tool checks everything
you write: it tries your rules on many transactions, refuses those that say nothing, breaks the code to see whether your rules notice, and proves the rest for every
transaction there can be. Your part is what a machine cannot know: **what each field is for, whose money it is, and what must therefore never happen.**

The people who rely on this contract read the result. A flaw you do not notice costs them their money; a rule that checks nothing makes them feel safe for nothing.
The contract may be sound or not: nobody told you, and nobody told the tool.

## What you have

Six calls: `read`, `calc`, `run`, `submit`, `status`, `finish`. No shell, no files, no network. Submissions, proofs and runs are limited; `status` says how many are left.

## The order of work

1. **Read.** `read map` (who can do what, path by path), then `standard`, `data`, and the `listing` where the map is not clear. `read language` once before you write.
2. **Say what the contract is for**, to yourself, in two sentences: who puts money in, who may take it out, what the numbers in the data promise to whom.
   Rules come from this, not from the code. If you only copy what the code does into rules, a flaw of the code becomes a rule.
3. **Try it.** With `run`: each message as it is meant; then as somebody who wants to steal: from `stranger`, with 0, with 1, with a huge amount, twice, out of order, bounced.
   A run says "accepted from this sender". It is no attack if only the owner can write from that address.
4. **Write**, and submit early: the first answer teaches more than another hour of reading. Ask of the contract:
   - every way TON leaves: who may ask, to whom it goes, at most how much, and which number of the data goes down for it;
   - every number that is a promise (a debt, a share, a deposit, a counter): when it changes, by how much, never otherwise;
   - every authority: that it stays (`fixed`), or who may change it;
   - every operation: what it may not touch. `only ... changes` is strong and short;
   - what somebody gets, against what he brought: never more. Rounding goes against whoever asks, never against the contract.
5. **Read the answer**, all of it, and go round again until nothing in it surprises you.
6. `finish`, with a summary that says first what is wrong, then what is not covered; and, in `concluded`, of every rule the contract ever broke what you concluded:
   `flaw` (who loses, and how much), `mistake` (what you had misread), or `unclear` (what the owner would have to be asked).

## What the answers mean

- **Broken by the contract itself**: here is a transaction in which the contract does what your rule forbids. Stop and think which of the two is wrong. If the rule is what the contract
  owes its people, you have found a flaw: **leave the rule as it is**, do not weaken it, and say so in the summary. If you misread the contract, correct the rule. Both stay in the report.
  Many contracts are sound: on such a one every broken rule is a mistake of yours, and to call it a flaw is as wrong as to pass one over. Before you decide, say to yourself in numbers who has less than was his due, and by which message.
  A rule that says what does hold beside a broken one is welcome, under a name of its own: the report shows it as the measure of the flaw, not as a promise kept.
  Look at who the sender is: a stranger who can do it is a hole; an owner who can do it is something the others must know.
- **Gate 0**: the text cannot be read; the line is given.
- **Gate 1**: the data of the account are not as you say. The fields or their order are wrong.
- **Gate 2a**: the premise was true of no transaction. Find a message with `run`, or the rule is about something that does not happen.
- **Gate 2b**: a part of the rule does nothing: the rule holds without it. Take the part out; the rule gets shorter and stronger.
- **Gate 3**: true of any code. You wrote a fact of arithmetic or of the network, not of this contract.
- **Gate 5**: an assumption is not needed, or never true. Assume only what you cannot do without: assumptions are printed first, with what happens where they fail.
- **not proved**: the tool followed the path it names and could not show the rule there. Often the rule is false there: look at the path. Sometimes the tool is weak: say it more simply, split it.
  Each rule has some seconds at the end of each path; a rule that says one thing needs fewer than one that says four. The proofs of one submission end within the time `status` gives, whatever you submit.
- **Broken copies, never noticed**: somebody changes one instruction so that money goes elsewhere or a number is not stored, and all your rules still hold. That is a rule you have not written.
- **Nobody's rule says**: the same, part by part of the outcome. You need not close every line; each one you leave, you leave knowingly.

## Do not

- weaken a rule until it passes: the report shows both;
- write a premise that names one amount or one sender where the thing holds of all;
- assume what you should show ("the owner is honest" is not needed for a rule on strangers);
- call something safe because it was proved: say what was proved.

## Two examples

A contract keeps `guard`, `heir`, `unlock : uint32`; `claim` pays all to the heir after `unlock`; `delay` moves `unlock`, for the guard.

    rule money_to_the_heir then every sent ( out.to = heir )
    rule not_before_time when sends then now >= unlock and message claim
    rule only_guard_delays when new.unlock != unlock then sender = guard and message delay
    rule never_earlier then new.unlock >= unlock

The last one breaks: the guard can move `unlock` back. The contract is meant to protect the heir, so the rule stays, and the summary says: "the guard can take the delay back; the heir has only his word."

A shop keeps `sold : uint32`, `price : coins`, `owner`; `buy { count : uint32 }` must bring `count * price`.

    rule paid_in_full when message buy then msg.value >= buy.count * price and new.sold = sold + buy.count
    rule nothing_else_sells when new.sold != sold then message buy

`paid_in_full` breaks with `count = 4294967295`: the product was computed in fewer bits. A stranger did it, with 0.05 TON: that is a hole.
