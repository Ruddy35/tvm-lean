-- A small Tolk contract (ledger.tolk, compiled by tolk v1.4.2 to ledger.boc) whose data is spread over
-- cells: `config` and `totals` are references of the data, and `config` holds one of its own. The owner
-- sets the fee and the limit of a deposit; a deposit adds to the totals. Invariant: the owner never
-- changes, and the fee, a field of the cell `config`, is never above 1000 basis points.
-- contract-check: invariant Inv owner
-- contract-check: params (owner : Layout.Addr)

/-- The data starts with the owner and a reference to an ordinary cell that starts with a fee of at most
1000. -/
def Inv (owner : Layout.Addr) (data : Option Cell) : Prop :=
  ∃ config fee, Layout.Starts data [.stdAddr owner, .ref config] ∧ Layout.At config [.uint 16 fee] ∧ fee ≤ 1000
