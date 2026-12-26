-- The teaching contract tools/pipeline/examples/tab (tab.boc): only the form of its data. `takeback` stores the amount 0 as four constant bits, as Tolk writes it.
-- contract-check: invariant Inv f_owner f_spender
-- contract-check: params (f_owner : Layout.Addr) (f_spender : Layout.Addr)

/-- The data have their fields, and what is always true of them. -/
def Inv (f_owner : Layout.Addr) (f_spender : Layout.Addr) (data : Option Cell) : Prop :=
  ∃ (f_pot : Nat) (f_drawn : Nat), Layout.Is data [.stdAddr f_owner, .stdAddr f_spender, .coins f_pot, .coins f_drawn]
