-- Any data, any code installed: every path is followed to its end.
-- contract-check: invariant Inv
-- contract-check: code AnyCode
-- contract-check: hints True

/-- Any data. -/
def Inv (_ : Option Cell) : Prop := True

/-- Any code. -/
def AnyCode (_ : Option Slice) (_ : Cell) : Prop := True
