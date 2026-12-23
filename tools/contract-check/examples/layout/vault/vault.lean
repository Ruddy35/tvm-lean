-- A small Tolk contract (vault.tolk, compiled by tolk v1.4.2 to vault.boc): it keeps an owner and a
-- counter, anyone may increase the counter, the owner withdraws. Invariant: the owner never changes,
-- whatever messages arrive. Nothing is said of the rest of the data; the layout is found by the run.
-- vaultbug.boc is the same contract with a message that sets the owner without a check: NOT PROVED,
-- the path of that message.
-- contract-check: invariant Inv owner
-- contract-check: params (owner : Layout.Addr)

/-- The data starts with the address `owner`. -/
def Inv (owner : Layout.Addr) (data : Option Cell) : Prop := Layout.Starts data [.stdAddr owner]
