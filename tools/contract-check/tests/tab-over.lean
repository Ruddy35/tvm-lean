-- The teaching contract tools/pipeline/examples/tab (tab-over.boc). `takeback` stores the amount 0 as four constant bits. R_overdraw is out of reach: nothing here says that
-- the owner and the spender are two people, and of one who is both it is false; with it on a path, the closers take minutes to give up.
-- contract-check: invariant Inv f_owner f_spender
-- contract-check: rule R_known_senders f_owner f_spender
-- contract-check: rule R_overdraw f_owner f_spender
-- contract-check: params (f_owner : Layout.Addr) (f_spender : Layout.Addr)

/-- The data have their fields, and what is always true of them. -/
def Inv (f_owner : Layout.Addr) (f_spender : Layout.Addr) (data : Option Cell) : Prop :=
  ∃ (f_pot : Nat) (f_drawn : Nat), Layout.Is data [.stdAddr f_owner, .stdAddr f_spender, .coins f_pot, .coins f_drawn]

/-- The rule `known_senders`. -/
def R_known_senders (f_owner : Layout.Addr) (f_spender : Layout.Addr) (e : Tx.Env) (old new actions : Cell) : Prop :=
  ∃ (f_pot : Nat) (f_drawn : Nat) (f_pot' : Nat) (f_drawn' : Nat), Layout.Exactly old [.stdAddr f_owner, .stdAddr f_spender, .coins f_pot, .coins f_drawn] ∧
    Layout.Exactly new [.stdAddr f_owner, .stdAddr f_spender, .coins f_pot', .coins f_drawn'] ∧
    (True → ∀ o, Tx.Sent e actions o → True → ((e.kind = .internal ∧ e.sender = f_owner.bits) ∨ (e.kind = .internal ∧ e.sender = f_spender.bits)))

/-- The rule `overdraw`. -/
def R_overdraw (f_owner : Layout.Addr) (f_spender : Layout.Addr) (e : Tx.Env) (old new actions : Cell) : Prop :=
  ∃ (f_pot : Nat) (f_drawn : Nat) (f_pot' : Nat) (f_drawn' : Nat), Layout.Exactly old [.stdAddr f_owner, .stdAddr f_spender, .coins f_pot, .coins f_drawn] ∧
    Layout.Exactly new [.stdAddr f_owner, .stdAddr f_spender, .coins f_pot', .coins f_drawn'] ∧
    (True → ∀ o, Tx.Sent e actions o → (e.kind = .internal ∧ e.sender = f_spender.bits) → ((e.kind = .internal ∧ e.bounced = false ∧ e.body.bitPos + 32 ≤ e.body.cell.bits.size ∧ e.body.readBits 32 = #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false]) ∧ Layout.coins ((e.body.advanceBits 32).advanceBits 64) ≤ (f_pot + 50000000)))
