-- vault.tolk with rules on its transactions, in the vocabulary of layouts (no lemma, no hint): the owner never
-- changes, only a message of the owner makes the contract send anything, and nothing of the data but the counter
-- after the owner changes.
-- contract-check: invariant Inv owner
-- contract-check: rule OnlyOwnerSends owner
-- contract-check: rule OnlyCounterChanges
-- contract-check: params (owner : Layout.Addr)

/-- The data starts with the address `owner`. -/
def Inv (owner : Layout.Addr) (data : Option Cell) : Prop := Layout.Starts data [.stdAddr owner]

/-- Money leaves only by a message of the owner: a transaction with an action is an internal message from it. -/
def OnlyOwnerSends (owner : Layout.Addr) (e : Tx.Env) (_old _new actions : Cell) : Prop :=
  actions ≠ Cell.empty → e.kind = .internal ∧ e.sender = owner.bits

/-- The data stays as it is, or the 64 bits after the owner change and nothing else. -/
def OnlyCounterChanges (_e : Tx.Env) (old new _actions : Cell) : Prop :=
  new = old ∨ ∃ owner n m, Layout.Changes old new [.stdAddr owner, .uint 64 n] [.stdAddr owner, .uint 64 m]
