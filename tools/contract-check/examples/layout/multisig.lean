-- The multisignature wallet of the reference (crypto/smartcont/multisig-code.fc,
-- list:tools/txoracle/contracts.txt#multisig.code): the data is `wallet_id:uint32 n:uint8 k:uint8
-- last_cleaned:uint64 owner_infos:(HashmapE 8 ..) pending_queries:(HashmapE 64 ..)`. Invariant, a modest one:
-- the id and the numbers `n` of owners and `k` of signatures never change.
-- contract-check: invariant Inv id n k
-- contract-check: params (id n k : Nat)

def Inv (id n k : Nat) (data : Option Cell) : Prop :=
  ∃ cleaned owners pending,
    Layout.Is data [.uint 32 id, .uint 8 n, .uint 8 k, .uint 64 cleaned, .dict owners, .dict pending]
