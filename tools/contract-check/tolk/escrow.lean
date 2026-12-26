-- escrow.tolk: the data is `buyer:address seller:address amount:coins deadline:uint32 closed:bool`.
-- Invariant: everything but `closed` never changes.
-- contract-check: invariant Inv buyer seller amount deadline
-- contract-check: params (buyer seller : Layout.Addr) (amount deadline : Nat)

def Inv (buyer seller : Layout.Addr) (amount deadline : Nat) (data : Option Cell) : Prop :=
  ∃ closed, Layout.Is data [.stdAddr buyer, .stdAddr seller, .coins amount, .uint 32 deadline, .int 1 closed]
