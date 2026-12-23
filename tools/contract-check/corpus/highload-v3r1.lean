-- Highload wallet v3r1 (ton-blockchain/highload-wallet-contract-v3; the code 11acad79..., 10 % of the runs of 2025-2026):
-- the key, the subwallet and the timeout never change, whatever the queries kept are.
-- contract-check: invariant Inv key sub timeout
-- contract-check: params (key sub timeout : Nat)

/-- The data is the key, the subwallet, the old and the new queries, the time of the last cleanup and the timeout. -/
def Inv (key sub timeout : Nat) (data : Option Cell) : Prop :=
  ∃ old queries cleaned, Layout.Is data [.uint 256 key, .uint 32 sub, .dict old, .dict queries, .uint 64 cleaned,
    .uint 22 timeout]
