-- Highload wallet v2r2 (the code 203dd4f3..., 0.6 % of the runs of 2025-2026): the key and the subwallet never change, the
-- old queries stay a well-formed dictionary whose every value is empty.
-- contract-check: invariant Inv key sub
-- contract-check: params (key sub : Nat)

/-- The data is the subwallet, the last query cleaned, the key and the old queries, and nothing more. -/
def Inv (key sub : Nat) (data : Option Cell) : Prop :=
  ∃ cleaned queries, Layout.Is data [.uint 32 sub, .uint 64 cleaned, .uint 256 key, .dict queries] ∧
    Dict.WF queries 64 ∧ Dict.Vals (· = Cell.mkOrdinary #[] #[]) queries 64
