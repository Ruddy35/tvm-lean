-- A false invariant of wallet v3: "the seqno is always 0". An external message with the seqno 0, the
-- subwallet and a valid signature commits the seqno 1: NOT PROVED, with that path.
-- contract-check: invariant Inv key sub
-- contract-check: params (key sub : Nat)

/-- The data starts with the seqno 0, the subwallet `sub` and the public key `key`. -/
def Inv (key sub : Nat) (data : Option Cell) : Prop :=
  Layout.Starts data [.uint 32 0, .uint 32 sub, .uint 256 key]
