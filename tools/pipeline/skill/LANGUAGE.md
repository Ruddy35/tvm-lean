# The language of rules

A file has the fields of the data, the messages, then what is always true, assumptions and rules. `#` starts a comment. There is nothing else: what
cannot be said here goes into `gap "..."`.

    data
      guard   : address fixed authority      # who commands; proved never to change (`fixed`)
      heir    : address?                     # an address or none
      limit   : coins
      stats   : cell { opened : uint32  total : coins }     # a cell of its own: stats.total
      notes   : cell                         # a cell not looked into
      visits  : dict account { count : uint32  last : uint32 }   # by the hash of an address; or `dict address`, `dict 32`
    end                                      # nothing after these fields; or `rest`: something, not described

    messages
      visit = 0x00000010 { query : uint64 }                 # the first 32 bits of the body, then its fields in order
      pay   = 0x00000011 { query : uint64  amount : coins  to : address }
      order = external { signature : bits512  seqno : uint32 }

    always small_limit : limit <= 1000000000000             # of the fields of the data only; proved after every transaction

    assume calm : now < 4000000000 because "a date is 32 bits"      # of the message and the data before it only

    rule only_guard_pays when sends then sender = guard
      note "your words for the reader, quoted in the report"
    rule pay_within under calm when message pay then every sent ( out.to = pay.to and out.value <= pay.amount ) and sends once

**Types**: `uint8` ... `uint256`, `int8`, `bits256`, `bool`, `coins`, `address`, `address?`, `cell`, `cell?` (a maybe reference), `cell { ... }`, `dict K { ... }`.
A key is `uint256`. Give the fields in the order the code reads them (`LDSTDADDR` address, `LDU n` uint n, `LDGRAMS` coins, `LDREF` cell,
`LDDICT` dict or `cell?`, `LDOPTSTDADDR` address?). `ENDS` after the last one means `end`.

**Words after a field**: `fixed`: it never changes, whatever message comes: this is proved, not taken for granted. `authority`: the contract asks for this
address or key; the tool looks whether it does.

**Conditions**: `and`, `or`, `not`, parentheses, and

| written | true when |
|---|---|
| `a = b`, `!=`, `<`, `<=`, `>`, `>=` | of numbers; `+` and `*` only: for `a - b = c` write `a = b + c`, for `a / b >= c` write `a >= b * c` |
| `x = y`, `x != y` | of addresses |
| `sender = x` | an internal message from this address |
| `message pay` | an internal message, not bounced, that starts with this operation |
| `external`, `internal`, `ticktock`, `bounced` | the kind of the transaction |
| `signed by key`, `... at end`, `... at 32` | the body has a signature with this key at its start (its end, bit 32) of all the rest |
| `unchanged f, g`, `unchanged data`, `only f, g changes` | between the data before and after; `only` needs `end` |
| `present d[k]`, `absent d[k]`, `others of d unchanged but [k]` | records of a dictionary (`new.d[k]`: after) |
| `installs code` | there is a new code among the actions |
| `sends` | something is sent; only in `when` |
| `sends nothing`, `sends once` | nothing; one message at most; only in `then` |
| `every sent ( ... )` | of every message sent; inside: `out.to`, `out.value`, `out.bounce`, `out.external`, `out.op = 0x...`; only in `then` |

**Numbers**: a field `limit` (before the transaction), `new.limit` (after it), `stats.total`, `visits[sender].count` (0 if there is no such record), a field of a message
`pay.amount`, `msg.value` (what the message brought), `my.balance` (with it), `now`, integers in nanoTON (1 TON is 1000000000). **Addresses**: a field, `sender`,
`me`, `none`, `pay.to`, `out.to`, `0:<64 hexadecimal digits>`.

What speaks of a field of a message is true of that message only: `out.value <= pay.amount` says too that the message is `pay`. A rule is about a transaction that takes effect: of
one the contract refuses it says nothing. `when A then B`: whenever A, then B; without `when`, always.

`every sent` bounds each message, not how many there are nor their sum: two messages within a bound carry twice as much. Say `sends once` too.

`out.value` is what the receiver gets. The network takes its fees from it as a rule, and how much is not known to a proof: write `out.value <= x`; a rule with `out.value >= x` or
`out.value = x` is looked at on transactions only, and may be broken by the fees alone.

A signature, a dictionary's records and `out.op` are looked at on concrete transactions; there is no proof of a rule with them yet, and the answer says `no text`.
