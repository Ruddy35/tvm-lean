-- The NFT item (TEP-62) of ton-blockchain/token-contract: "the index and the collection never change",
-- the invariant of ../nft-item.lean in the vocabulary of layouts (TvmLean/Proofs/Layout/Field.lean): no
-- definition of the data, no hint, no lemma; the collection is in any workchain.
-- contract-check: invariant Inv index collection
-- contract-check: params (index : Nat) (collection : Layout.Addr)

/-- The data starts with the index and the collection, whatever follows (nothing before the collection
initialized the item, then the owner and the content). -/
def Inv (index : Nat) (collection : Layout.Addr) (data : Option Cell) : Prop :=
  Layout.Starts data [.uint 64 index, .stdAddr collection]
