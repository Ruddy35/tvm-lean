-- The jetton wallet of a STON.fi v2 pool's tokens (a library: the code ed91066a... is the reference to the cell
-- cd88e6f3..., 1.2 % of the runs of 2025-2026): the owner and the master never change. With --as-library.
-- contract-check: invariant Inv owner master
-- contract-check: params (owner master : Layout.Addr)

/-- The data is the balance, the owner and the master. -/
def Inv (owner master : Layout.Addr) (data : Option Cell) : Prop :=
  ∃ balance, Layout.Is data [.coins balance, .stdAddr owner, .stdAddr master]
