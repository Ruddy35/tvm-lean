-- A jetton wallet of TEP-74 (`jetton_wallet_v1` of tonapi, the code beb0683e..., 2.1 % of the runs of 2025-2026): the
-- owner, the master and the code of the wallets never change.
-- contract-check: invariant Inv owner master wcode
-- contract-check: params (owner master : Layout.Addr) (wcode : Cell)

/-- The data is the balance, the owner, the master and the code of the wallets, and nothing more. -/
def Inv (owner master : Layout.Addr) (wcode : Cell) (data : Option Cell) : Prop :=
  ∃ balance, Layout.Is data [.coins balance, .stdAddr owner, .stdAddr master, .ref wcode]
