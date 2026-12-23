-- Highload wallet v2 (crypto/smartcont/highload-wallet-v2-code.fc): "the key and the subwallet never change, the
-- old queries stay a well-formed dictionary of 64-bit query ids whose every value is empty", the invariant of
-- ../highload-wallet-v2.lean in the vocabulary of layouts (TvmLean/Proofs/Layout/Field.lean): no definition of the
-- data, no hint, no lemma. The loop over the messages of the query and the cleanup loop, which changes the time
-- cleaned and the old queries, have their invariants found by the run (TvmLean/Proofs/Check/AutoLoop.lean).
-- Not proved in this form yet.
-- contract-check: invariant Inv key sub
-- contract-check: params (key sub : Nat)

/-- The old queries: well-formed, every value the empty cell `udict_set_builder` stores of `begin_cell()`. -/
def Queries (q : Option Cell) : Prop := Dict.WF q 64 ∧ Dict.Vals (· = Cell.mkOrdinary #[] #[]) q 64

/-- The data is the subwallet, the last query cleaned, the key and the old queries, and nothing more. -/
def Inv (key sub : Nat) (data : Option Cell) : Prop :=
  ∃ cleaned queries, Layout.Is data [.uint 32 sub, .uint 64 cleaned, .uint 256 key, .dict queries] ∧ Queries queries
