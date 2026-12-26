-- nft-item.tolk: the data is `index:uint64 collection:address`, after the deployment by the collection
-- also `owner:address content:^Cell`. Invariant: the index and the collection never change.
-- contract-check: invariant Inv index collection
-- contract-check: params (index : Nat) (collection : Layout.Addr)

def Inv (index : Nat) (collection : Layout.Addr) (data : Option Cell) : Prop :=
  Layout.Starts data [.uint 64 index, .stdAddr collection]
