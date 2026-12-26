-- The jetton wallet (TEP-74) of ton-blockchain/token-contract (ft/jetton-wallet.fc;
-- tools/txoracle/contracts.txt#jetton.wallet.code; the one minter.ton.org deploys is jetton1.wallet.code):
-- whatever messages arrive, the owner, the master and the wallet code in the data never change, the balance stays
-- a `Coins` amount (a natural number below 2^120) stored as `store_coins` stores it, and the code of the account
-- never changes. The layout is found by the run (TvmLean/Proofs/Layout/Field.lean): no definition of the data, no
-- hint, no lemma; the addresses are in any workchain.
-- contract-check: invariant Inv owner master wcode
-- contract-check: params (owner master : Layout.Addr) (wcode : Cell)

/-- The data is a balance, the owner, the master and the code of the wallets, and nothing more. -/
def Inv (owner master : Layout.Addr) (wcode : Cell) (data : Option Cell) : Prop :=
  ∃ balance, Layout.Is data [.coins balance, .stdAddr owner, .stdAddr master, .ref wcode]
