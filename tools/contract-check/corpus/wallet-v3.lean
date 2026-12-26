-- Wallet v3r2 and v3r1 (the codes 84dafa44... and b61041a5..., 4.0 % and 1.6 % of the runs of 2025-2026): the key and the
-- subwallet never change, the seqno never decreases.
-- contract-check: invariant Inv key sub n
-- contract-check: params (key sub n : Nat)

/-- The data is a seqno of at least `n`, the subwallet and the key, and nothing more. -/
def Inv (key sub n : Nat) (data : Option Cell) : Prop :=
  ∃ seqno, Layout.Is data [.uint 32 seqno, .uint 32 sub, .uint 256 key] ∧ n ≤ seqno
