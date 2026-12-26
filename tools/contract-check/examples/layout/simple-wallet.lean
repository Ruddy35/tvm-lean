-- The simple wallet (crypto/smartcont/simple-wallet-code.fc): the invariant of ../simple-wallet.lean,
-- "the public key never changes", in the vocabulary of layouts (TvmLean/Proofs/Layout/Field.lean): no
-- definition of the data, no hint, no lemma.
-- contract-check: invariant Inv key
-- contract-check: params (key : Nat)

/-- The data starts with a 32-bit seqno and the public key `key`. -/
def Inv (key : Nat) (data : Option Cell) : Prop :=
  ∃ seqno, Layout.Starts data [.uint 32 seqno, .uint 256 key]
