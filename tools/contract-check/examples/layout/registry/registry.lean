-- A small Tolk contract (registry.tolk, compiled by tolk v1.4.2 to registry.boc) whose data has a field of
-- each kind: the admin, an optional address, a fee, a dictionary, a cell. The admin sets the fee and the
-- pending admin, anyone who pays the fee sets an entry. Invariant: the admin and the cell `info` never
-- change, and the data keeps its layout.
-- contract-check: invariant Inv admin info
-- contract-check: params (admin : Layout.Addr) (info : Cell)

/-- The data is the admin, some pending admin, fee and entries, and `info`. -/
def Inv (admin : Layout.Addr) (info : Cell) (data : Option Cell) : Prop :=
  ∃ pending fee entries,
    Layout.Is data [.stdAddr admin, .optStdAddr pending, .coins fee, .dict entries, .ref info]
