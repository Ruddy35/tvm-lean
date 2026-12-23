-- The NFT item (TEP-62) of ton-blockchain/token-contract (nft/nft-item.fc;
-- tools/txoracle/contracts.txt#nft.item.code, the one most used on the mainnet; nft2.item.code is the
-- repository's head): "the index and the collection never change" (and the code never changes). The layout is
-- found by the run (TvmLean/Proofs/Layout/Field.lean): no definition of the data, no hint, no lemma. After the
-- collection, in any workchain, the data is whatever the code keeps there: nothing before the collection
-- initialized the item, then the owner and the content.
-- contract-check: invariant Inv index collection
-- contract-check: params (index : Nat) (collection : Layout.Addr)

/-- The data starts with the index and the collection, whatever follows (nothing before the collection
initialized the item, then the owner and the content). -/
def Inv (index : Nat) (collection : Layout.Addr) (data : Option Cell) : Prop :=
  Layout.Starts data [.uint 64 index, .stdAddr collection]
