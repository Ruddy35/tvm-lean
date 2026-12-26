-- bank.tolk: the data is `feeTo:address balances:(HashmapE 267 coins)`. Invariant: the fee address never
-- changes; the balances are any.
-- contract-check: invariant Inv feeTo
-- contract-check: params (feeTo : Layout.Addr)

def Inv (feeTo : Layout.Addr) (data : Option Cell) : Prop :=
  ∃ balances, Layout.Is data [.stdAddr feeTo, .dict balances]
