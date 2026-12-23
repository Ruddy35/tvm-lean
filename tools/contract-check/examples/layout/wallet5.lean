-- Wallet v5r1 (ton-blockchain/wallet-contract-v5): "the key and the wallet id never change, the seqno never
-- decreases, the extensions stay a well-formed dictionary of 256-bit keys, and signatures are allowed when there
-- is none", the invariant of ../wallet5.lean in the vocabulary of layouts (TvmLean/Proofs/Layout/Field.lean): no
-- definition of the data, no hint, no lemma. The loop over the actions of a request, which may set the data at
-- each, and the walk over the action list the request carries have their invariants found by the run
-- (TvmLean/Proofs/Check/AutoLoop.lean).
-- Not proved in this form yet.
-- contract-check: invariant Inv key wid n
-- contract-check: params (key wid n : Nat)

/-- The data is the flag of signatures (`-1`: allowed), a seqno of at least `n`, the wallet id, the key and the
extensions, and nothing more; signatures are allowed when there is no extension. -/
def Inv (key wid n : Nat) (data : Option Cell) : Prop :=
  ∃ flag seqno extensions, Layout.Is data [.int 1 flag, .uint 32 seqno, .uint 32 wid, .uint 256 key, .dict extensions] ∧
    n ≤ seqno ∧ Dict.WF extensions 256 ∧ (extensions = none → flag = -1)
