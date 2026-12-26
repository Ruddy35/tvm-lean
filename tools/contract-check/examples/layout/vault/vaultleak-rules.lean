-- vaultleak.tolk: the owner asks for an amount and an address, and the contract pays to that address, not to the owner.
-- The rule "every message the contract sends goes to the owner" (that of vault-rules.lean) must fail: NOT PROVED, on the
-- path of that message, with the rule's name; "only a message of the owner makes it send" holds.
-- contract-check: invariant Inv owner
-- contract-check: rule OnlyOwnerSends owner
-- contract-check: rule SentToOwner owner
-- contract-check: params (owner : Layout.Addr)

/-- The data starts with the standard address `owner`. -/
def Inv (owner : Layout.Addr) (data : Option Cell) : Prop := Layout.Starts data [.stdAddr owner]

/-- Only an internal message of the owner makes the contract send anything. -/
def OnlyOwnerSends (owner : Layout.Addr) (e : Tx.Env) (_old _new actions : Cell) : Prop :=
  actions ≠ Cell.empty → e.kind = .internal ∧ e.sender = owner.bits

/-- Every message the contract sends goes to the owner. -/
def SentToOwner (owner : Layout.Addr) (e : Tx.Env) (_old _new actions : Cell) : Prop :=
  ∀ o, Tx.Sent e actions o → o.dest = owner.bits
