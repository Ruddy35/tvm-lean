-- The NFT collection (TEP-62, TEP-66) of ton-blockchain/token-contract (nft/nft-collection.fc;
-- tools/txoracle/contracts.txt#nft.collection.code): whatever messages arrive, the content, the code of the
-- items the collection deploys and computes the addresses of, and the royalty parameters never change, nor does
-- the code of the account. The owner is any address the code read (`change_owner`), of any length; the index
-- any 64 bits. The layout is found by the run (TvmLean/Proofs/Layout/Field.lean), and so is the invariant of the
-- loop of the batch deploy (`op = 2`, a `do ... until` over the entries of a dictionary of the message,
-- which changes its counter, the index and the dictionary: TvmLean/Proofs/Check/AutoLoop.lean): no definition
-- of the data, no hint, no lemma, no loop invariant.
-- contract-check: invariant Inv content icode royalty
-- contract-check: params (content icode royalty : Cell)

/-- The data is an owner (its bits), the next index, and the three cells, and nothing more. -/
def Inv (content icode royalty : Cell) (data : Option Cell) : Prop :=
  ∃ owner index, Layout.Is data [.raw owner, .uint 64 index, .ref content, .ref icode, .ref royalty]
