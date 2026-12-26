-- cap.tolk: the data is `admin:address? raised:coins cap:coins`. Invariant: the cap never changes and
-- what is raised never exceeds it.
-- contract-check: invariant Inv cap
-- contract-check: params (cap : Nat)

def Inv (cap : Nat) (data : Option Cell) : Prop :=
  ∃ admin raised, Layout.Is data [.optStdAddr admin, .coins raised, .coins cap] ∧ raised ≤ cap
