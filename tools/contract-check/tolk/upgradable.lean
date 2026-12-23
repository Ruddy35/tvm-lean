-- upgradable.tolk: the data is `admin:address version:uint32`. Invariant while the code is this one: the
-- admin never changes; a new code is the first reference of the body of a message.
-- contract-check: invariant Inv admin
-- contract-check: params (admin : Layout.Addr)
-- contract-check: code FromBody

def Inv (admin : Layout.Addr) (data : Option Cell) : Prop :=
  Layout.Starts data [.stdAddr admin]

def FromBody (body : Option Slice) (c : Cell) : Prop :=
  ∃ b, body = some b ∧ c = b.cell.refs[b.refPos]!
