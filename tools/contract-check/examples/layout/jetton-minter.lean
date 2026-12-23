-- The jetton minter (TEP-74, TEP-89) of ton-blockchain/token-contract: "the code of the wallets never
-- changes and the supply stays an amount `store_coins` stores", the invariant of ../jetton-minter.lean in
-- the vocabulary of layouts (TvmLean/Proofs/Layout/Field.lean): no definition of the data, no hint, no
-- lemma.
-- contract-check: invariant Inv wcode
-- contract-check: params (wcode : Cell)

/-- The data starts with a supply, and its references are a content and the code of the wallets (the
admin, any bits, is what follows the supply). -/
def Inv (wcode : Cell) (data : Option Cell) : Prop :=
  ∃ supply content, Layout.Starts data [.coins supply, .ref content, .ref wcode]
