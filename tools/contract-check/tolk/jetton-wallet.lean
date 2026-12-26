-- jetton-wallet.tolk: the data is `balance:coins owner:address minter:address`. Invariant: the owner and
-- the minter never change, the balance stays an amount.
-- contract-check: invariant Inv owner minter
-- contract-check: params (owner minter : Layout.Addr)

def Inv (owner minter : Layout.Addr) (data : Option Cell) : Prop :=
  ∃ balance, Layout.Is data [.coins balance, .stdAddr owner, .stdAddr minter]
