-- A small Tolk contract (tariffs.tolk, compiled by tolk v1.4.2 to tariffs.boc) whose data is an owner and a
-- dictionary of tariffs, each a fee and a counter. The owner sets and drops tariffs; anyone may use one,
-- which writes it back with its counter increased. Invariant: the owner never changes, and no tariff ever has a
-- fee above 1000 basis points: a predicate on every value of the dictionary.
-- contract-check: invariant Inv owner
-- contract-check: params (owner : Layout.Addr)

/-- A tariff: a fee of at most 1000, then the counter, and nothing more. -/
def Tariff (v : Cell) : Prop := ∃ fee uses, Layout.Exactly v [.uint 16 fee, .uint 32 uses] ∧ fee ≤ 1000

/-- The data is the owner and the tariffs, a well-formed dictionary of 32-bit keys whose values are tariffs. -/
def Inv (owner : Layout.Addr) (data : Option Cell) : Prop :=
  ∃ tariffs, Layout.Is data [.stdAddr owner, .dict tariffs] ∧ Dict.WF tariffs 32 ∧ Dict.Vals Tariff tariffs 32
