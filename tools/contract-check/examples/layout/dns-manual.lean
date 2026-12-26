-- The manual DNS contract of the reference (crypto/smartcont/dns-manual-code.fc,
-- list:tools/txoracle/contracts.txt#dns.code): the data is `contract_id:uint32 last_cleaned:uint64
-- public_key:uint256 root:dict old_queries:dict`. Invariant: the id and the key never change.
-- contract-check: invariant Inv id key
-- contract-check: params (id key : Nat)

def Inv (id key : Nat) (data : Option Cell) : Prop :=
  ∃ cleaned root old, Layout.Is data [.uint 32 id, .uint 64 cleaned, .uint 256 key, .dict root, .dict old]
