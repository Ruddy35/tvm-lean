-- Wallet v4r2 (ton-blockchain/wallet-contract): "the key and the subwallet never change, the seqno never
-- decreases, the plugins stay a well-formed dictionary of 264-bit keys", the invariant of ../wallet4.lean in the
-- vocabulary of layouts (TvmLean/Proofs/Layout/Field.lean): no definition of the data, no hint, no lemma.
-- Not proved in this form yet.
-- contract-check: invariant Inv key sub n
-- contract-check: params (key sub n : Nat)

/-- The data is a seqno of at least `n`, the subwallet, the key and the plugins, and nothing more. -/
def Inv (key sub n : Nat) (data : Option Cell) : Prop :=
  ∃ seqno plugins, Layout.Is data [.uint 32 seqno, .uint 32 sub, .uint 256 key, .dict plugins] ∧ n ≤ seqno ∧
    Dict.WF plugins 264
