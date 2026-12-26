-- ext-wallet.tolk: the data is `seqno:uint32 walletId:uint32 publicKey:uint256`. Invariant: the key and
-- the id never change.
-- contract-check: invariant Inv id key
-- contract-check: params (id key : Nat)

def Inv (id key : Nat) (data : Option Cell) : Prop :=
  ∃ seqno, Layout.Is data [.uint 32 seqno, .uint 32 id, .uint 256 key]
