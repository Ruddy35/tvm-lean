-- settings.tolk: the data is `admin:address paused:bool feeBps:uint16`. Invariant: the fee is at most
-- 1000 (10%), whoever the admin is.
-- contract-check: invariant Inv

def Inv (data : Option Cell) : Prop :=
  ∃ admin paused fee, Layout.Is data [.stdAddr admin, .int 1 paused, .uint 16 fee] ∧ fee ≤ 1000
