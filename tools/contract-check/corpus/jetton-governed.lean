-- The governed jetton wallet (ton-blockchain/stablecoin-contract, a library: the code 89468f02... is the reference to the
-- cell 8f452d7a..., 7 % of the runs of 2025-2026): the owner and the master never change. With --as-library: the code of
-- the account is the reference.
-- contract-check: invariant Inv owner master
-- contract-check: params (owner master : Layout.Addr)

/-- The data is the status, the balance, the owner and the master. -/
def Inv (owner master : Layout.Addr) (data : Option Cell) : Prop :=
  ∃ status balance, Layout.Is data [.uint 4 status, .coins balance, .stdAddr owner, .stdAddr master]
