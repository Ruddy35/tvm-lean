-- counter.tolk: the data is `owner:address counter:uint64`. Invariant: the owner never changes.
-- contract-check: invariant Inv owner
-- contract-check: params (owner : Layout.Addr)

def Inv (owner : Layout.Addr) (data : Option Cell) : Prop :=
  Layout.Starts data [.stdAddr owner]
