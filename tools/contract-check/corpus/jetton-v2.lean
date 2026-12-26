-- The jetton wallet v2 of `tonapi.io` (a library: the code 8d28ea42... is the reference to the cell ba2918c8..., 1.8 % of the
-- runs of 2025-2026): the owner and the master never change. With --as-library: the code of the account is the reference.
-- contract-check: invariant Inv owner master
-- contract-check: params (owner master : Layout.Addr)

/-- The data is the status, the balance, the owner and the master. -/
def Inv (owner master : Layout.Addr) (data : Option Cell) : Prop :=
  ∃ status balance, Layout.Is data [.uint 4 status, .coins balance, .stdAddr owner, .stdAddr master]
