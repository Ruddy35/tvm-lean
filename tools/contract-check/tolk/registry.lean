-- registry.tolk: the data is `owner:address entries:(HashmapE 32 Entry)`. Invariant: the owner never
-- changes; the entries are any.
-- contract-check: invariant Inv owner
-- contract-check: params (owner : Layout.Addr)

def Inv (owner : Layout.Addr) (data : Option Cell) : Prop :=
  ∃ entries, Layout.Is data [.stdAddr owner, .dict entries]
