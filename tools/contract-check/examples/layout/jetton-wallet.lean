-- The jetton wallet (TEP-74) of ton-blockchain/token-contract: "the owner, the master and the wallet
-- code never change, and the balance stays an amount `store_coins` stores", the invariant of
-- ../jetton-wallet.lean in the vocabulary of layouts (TvmLean/Proofs/Layout/Field.lean): no definition of the
-- data, no hint, no lemma; the addresses are in any workchain.
-- contract-check: invariant Inv owner master wcode
-- contract-check: params (owner master : Layout.Addr) (wcode : Cell)

/-- The data starts with a balance, the owner, the master and the code of the wallets. -/
def Inv (owner master : Layout.Addr) (wcode : Cell) (data : Option Cell) : Prop :=
  ∃ balance, Layout.Starts data [.coins balance, .stdAddr owner, .stdAddr master, .ref wcode]
