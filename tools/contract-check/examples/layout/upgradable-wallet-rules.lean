-- The upgradable wallet (../upgradable-wallet.fif, .boc) with a rule beside the condition on new code, in the vocabulary
-- of layouts (no lemma, no hint): the data is `seqno:uint32 public_key:uint256`; an external message signed with the key
-- may install a new code (SETCODE). While the code is this one, the public key never changes, only a message signed with it
-- installs a code, and an external message takes effect only if it is signed and carries the seqno, which grows by one.
-- contract-check: invariant Inv key
-- contract-check: params (key : Nat)
-- contract-check: code Signed key
-- contract-check: rule SeqnoGrows key

/-- The data starts with a 32-bit seqno and the public key `key`. -/
def Inv (key : Nat) (data : Option Cell) : Prop := ∃ seqno, Layout.Starts data [.uint 32 seqno, .uint 256 key]

/-- The code `c` is installed by a message whose body is signed with the key `key` (its first 512 bits, of the hash of the
rest, at some global version), and is the first reference of the body. -/
def Signed (key : Nat) (body : Option Slice) (c : Cell) : Prop :=
  ∃ b, body = some b ∧ c = b.cell.refs[b.refPos]! ∧
    ∃ gv, chkSignU gv (cellHash (b.advanceBits 512).toCellRemaining) key (b.readBits 512) = true

/-- An external message takes effect only if it is signed with `key` and carries the seqno of the data; the seqno grows by
exactly one and nothing else of the data changes. -/
def SeqnoGrows (key : Nat) (e : Tx.Env) (old new _actions : Cell) : Prop :=
  e.kind = .external → ∃ seqno, Layout.Changes old new [.uint 32 seqno] [.uint 32 (seqno + 1)] ∧
    chkSignU e.gv (cellHash (e.body.advanceBits 512).toCellRemaining) key (e.body.readBits 512) = true ∧
    bitsToNat ((e.body.advanceBits 512).readBits 32) = seqno
