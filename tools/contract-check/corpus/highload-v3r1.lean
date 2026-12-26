-- Highload wallet v3r1 (ton-blockchain/highload-wallet-contract-v3; the code 11acad79..., 10 % of the runs of 2025-2026):
-- the key, the subwallet and the timeout never change, whatever the queries kept are.
-- contract-check: invariant Inv key sub timeout
-- contract-check: params (key sub timeout : Nat)
-- contract-check: code self
-- contract-check: rule Any

-- `code self`: an internal message of the wallet to itself holds the action list to run; the wallet takes it as it is and
-- appends `SETCODE(MYCODE)`: whatever the list has, the last `SETCODE` decides, and it installs the code itself. That
-- `MYCODE` is the code of the account is known in the environment of the transaction, which the runs have with a rule.

/-- No rule beside the invariant. -/
def Any (_ : Tx.Env) (_ _ _ : Cell) : Prop := True

/-- The data is the key, the subwallet, the old and the new queries, the time of the last cleanup and the timeout. -/
def Inv (key sub timeout : Nat) (data : Option Cell) : Prop :=
  ∃ old queries cleaned, Layout.Is data [.uint 256 key, .uint 32 sub, .dict old, .dict queries, .uint 64 cleaned,
    .uint 22 timeout]
