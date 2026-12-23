-- vaultbug.tolk: a message sets the owner without a check. The owner is any standard address here, and the rule
-- "the owner changes only by a message of the owner" must fail: NOT PROVED, on the path of that message.
-- contract-check: invariant Inv
-- contract-check: rule OwnerByOwner

/-- The data starts with a standard address. -/
def Inv (data : Option Cell) : Prop := ∃ owner, Layout.Starts data [.stdAddr owner]

/-- The owner changes only by an internal message of the owner. -/
def OwnerByOwner (e : Tx.Env) (old new _actions : Cell) : Prop :=
  ∃ a b, Layout.At old [.stdAddr a] ∧ Layout.At new [.stdAddr b] ∧
    (b ≠ a → e.kind = .internal ∧ e.sender = a.bits)
