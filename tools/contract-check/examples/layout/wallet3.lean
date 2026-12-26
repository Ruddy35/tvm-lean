-- Wallet v3 (crypto/smartcont/wallet3-code.fc): "the public key and the subwallet never change", in the
-- vocabulary of layouts (TvmLean/Proofs/Layout/Field.lean): no definition of the data, no hint, no
-- lemma. The invariant of ../wallet3.lean is that of the hand proof.
-- contract-check: invariant Inv key sub
-- contract-check: params (key sub : Nat)

/-- The data starts with a 32-bit seqno, the subwallet `sub` and the public key `key`. -/
def Inv (key sub : Nat) (data : Option Cell) : Prop :=
  ∃ seqno, Layout.Starts data [.uint 32 seqno, .uint 32 sub, .uint 256 key]
