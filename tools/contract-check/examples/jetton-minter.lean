-- The jetton minter (TEP-74, TEP-89) of ton-blockchain/token-contract (ft/jetton-minter-discoverable.fc;
-- tools/txoracle/contracts.txt#jetton.minter.code): whatever messages arrive, the code of the jetton wallets the
-- minter mints for and computes the addresses of never changes, nor does the code of the account; the supply
-- stays a `Coins` amount (a natural number below 2^120) stored as `store_coins` stores it. The layout is found
-- by the run (TvmLean/Proofs/Layout/Field.lean): no definition of the data, no hint, no lemma.
-- contract-check: invariant Inv wcode
-- contract-check: params (wcode : Cell)

/-- The data is a supply, an admin (any bits: an address the code read, of whatever length), a content and
the code of the wallets, and nothing more. -/
def Inv (wcode : Cell) (data : Option Cell) : Prop :=
  ∃ supply admin content, Layout.Is data [.coins supply, .raw admin, .ref content, .ref wcode]
