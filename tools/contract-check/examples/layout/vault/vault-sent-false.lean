-- vault.tolk with rules on the messages it sends that are false of it: each must be named as not shown (NOT PROVED).
-- contract-check: invariant Inv owner
-- contract-check: rule SentBounces
-- contract-check: rule SentLess
-- contract-check: rule SentExternal
-- contract-check: params (owner : Layout.Addr)

/-- The data starts with the standard address `owner`. -/
def Inv (owner : Layout.Addr) (data : Option Cell) : Prop := Layout.Starts data [.stdAddr owner]

/-- False: the message sent does not bounce. -/
def SentBounces (e : Tx.Env) (_old _new actions : Cell) : Prop := ∀ o, Tx.Sent e actions o → o.bounce = true

/-- False: the message may carry the whole amount asked for. -/
def SentLess (e : Tx.Env) (_old _new actions : Cell) : Prop :=
  ∀ o, Tx.Sent e actions o → o.value.grams < Layout.coins (e.body.advanceBits 32)

/-- False: the message is an internal one. -/
def SentExternal (e : Tx.Env) (_old _new actions : Cell) : Prop := ∀ o, Tx.Sent e actions o → o.external = true
