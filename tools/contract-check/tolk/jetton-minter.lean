-- jetton-minter.tolk: the data is `supply:coins admin:address? content:^Cell walletCode:^Cell`.
-- Invariant: the code of the wallets never changes, the supply stays an amount.
-- contract-check: invariant Inv wcode
-- contract-check: params (wcode : Cell)

def Inv (wcode : Cell) (data : Option Cell) : Prop :=
  ∃ supply admin content, Layout.Is data [.coins supply, .optStdAddr admin, .ref content, .ref wcode]
