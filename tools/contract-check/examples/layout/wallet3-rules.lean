-- Wallet v3 (crypto/smartcont/wallet3-code.fc) with rules on its transactions, in the vocabulary of layouts (no
-- lemma, no hint). Invariant: the public key and the subwallet never change.
-- contract-check: invariant Inv key sub
-- contract-check: rule Signed key sub
-- contract-check: rule QuietElse
-- contract-check: params (key sub : Nat)

/-- The data starts with a 32-bit seqno, the subwallet `sub` and the public key `key`. -/
def Inv (key sub : Nat) (data : Option Cell) : Prop :=
  ∃ seqno, Layout.Starts data [.uint 32 seqno, .uint 32 sub, .uint 256 key]

/-- An external message takes effect only if its body carries a signature by the stored key (its first 512 bits,
of the hash of the rest, `CHKSIGNU`), the stored subwallet and the stored seqno, and is not expired; the seqno then
grows by exactly one and nothing else of the data changes. -/
def Signed (key sub : Nat) (e : Tx.Env) (old new _actions : Cell) : Prop :=
  e.kind = .external → ∃ seqno, Layout.Changes old new [.uint 32 seqno] [.uint 32 (seqno + 1)] ∧
    ∃ sig signed, sig = e.body.readBits 512 ∧ signed = e.body.advanceBits 512 ∧
      chkSignU e.gv (cellHash signed.toCellRemaining) key sig = true ∧
      bitsToNat (signed.readBits 32) = sub ∧ e.now < bitsToNat ((signed.advanceBits 32).readBits 32) ∧
      bitsToNat ((signed.advanceBits 64).readBits 32) = seqno

/-- Any other transaction changes nothing and sends nothing. -/
def QuietElse (e : Tx.Env) (old new actions : Cell) : Prop :=
  e.kind ≠ .external → new = old ∧ actions = Cell.empty
