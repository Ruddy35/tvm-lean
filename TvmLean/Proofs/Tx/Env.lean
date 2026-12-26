import TvmLean.Proofs.Tx.Effect
import TvmLean.Proofs.Tx.Shape

/-!
# What a contract sees of the transaction it runs in

`Ran` (TvmLean/Proofs/Tx/Effect.lean) speaks of a committed run by its code and data only: who sent the
message, its value, the time are lost, so a rule on what a transaction may do ("only the owner withdraws")
cannot be stated of it. This module names what the compute phase gives the contract (`Env`) and ties
the VM's start state to it:

* `Env`: the kind of the transaction (`MsgKind`), the message cell, its header as the transaction reads
  it (`Env.info`: the sender `Env.sender`, `bounced`, ...), its `StateInit` and body, the value the
  account got with it, the balance, the times, the account's address, the configuration, the global version;
* `Env.WF`: the header, the `StateInit` and the body are what the message cell holds (`readInMsg`, as
  `Tx.unpackInputMsg` reads it; `IntHeader`, `ExtHeader`), and the message cell is ordinary;
* `Env.Starts e code st`: the state `st` the VM starts the code `code` from is that of `e`: the stack
  (`Env.stack`) and `c7` (`Env.Params`: the entries of `SmartContractInfo`, `Tx.c7`);
* `Tx.env u`: the environment of the compute phase of the transaction `u`, and `VmStart.Facts.starts`:
  the VM of a successful compute phase starts in it (from `computePhaseRun_facts`);
* `RanIn e code data c4 c5`: `Ran` in the environment `e`.

A contract reads the sender in two ways, and both give `Env.sender`: FunC reads it from the message
cell (`CTOS` of `in_msg_full`, the 4 bits of flags, `LDMSGADDR`: `IntHeader.skip_src`,
`IntHeader.prefix_src`), Tolk from `c7` (`INMSG_SRC`, `c7[0][17][2]`: `Env.Params.inMsg`). The slices are
the same: the bits of the address, no reference.
-/

namespace TvmLean.Tx

open TvmLean.Proofs.TxTac

/-! ## The environment -/

/-- The kinds of transaction a contract runs in: an external or an internal message (the selector of its
stack -1 or 0), tick or tock (-2). -/
inductive MsgKind where
  | external
  | internal
  | tick
  | tock
  deriving DecidableEq, Repr, Inhabited

/-- What a contract can see of the transaction it runs in: see the module docstring. -/
structure Env where
  kind : MsgKind
  /-- the message cell (`in_msg_full`); the empty cell for tick-tock -/
  msg : Cell
  /-- the header of the message as the transaction reads it: `info.src` the sender (`MsgAddressInt` as
  the bits it occupies; the `MsgAddressExt` of an external message), `info.bounced`, `info.value`, ... -/
  info : IntMsgInfo
  /-- the `StateInit` of the message -/
  init : Option Cell := none
  /-- the body of the message (`in_msg_body`) -/
  body : Slice
  /-- the grams the account got with the message (`msg_value`) -/
  value : Nat
  valueExtra : Option Cell := none
  /-- the balance (`my_balance`), the value of the message in it -/
  balance : Nat
  balanceExtra : Option Cell := none
  /-- `now()` -/
  now : Nat
  /-- the logical times of the block and of the transaction -/
  blockLt : Nat := 0
  lt : Nat := 0
  /-- the 256 bits of the account's address, and `my_address()` as stored -/
  addr : BitString
  myAddr : Cell
  /-- the address without anycast (that of `my_address()` from version 10): not seen by the contract, but a message
  it sends may name it as its source -/
  myAddrExact : Cell
  configRoot : Cell
  /-- the previous blocks (`PREVBLOCKSINFOTUPLE`): a tuple, or null -/
  prevBlocks : Value := .null
  storageFees : Nat := 0
  duePayment : Nat := 0
  /-- the global version -/
  gv : Nat

instance : Inhabited Env where
  default := .mk .tick Cell.empty { src := #[], dest := #[] } none (Slice.ofCell Cell.empty) 0 none 0 none 0 0 0 #[]
    Cell.empty Cell.empty Cell.empty .null 0 0 0

namespace Env

/-- The sender of the message: the bits of its address (`MsgAddressInt`; from version 10 the VM reads
`addr_std$10` without anycast only). -/
@[reducible] def sender (e : Env) : BitString := e.info.src

/-- The message is a bounced one. -/
@[reducible] def bounced (e : Env) : Bool := e.info.bounced

/-- The stack the compute phase starts the contract with (`Tx.vmStack`). -/
def stack (e : Env) : Stack :=
  match e.kind with
  | .external => computePhaseStack (Int.ofNat e.balance) (Int.ofNat e.value) e.msg e.body true
  | .internal => computePhaseStack (Int.ofNat e.balance) (Int.ofNat e.value) e.msg e.body false
  | .tick => #[.int (.num (Int.ofNat e.balance)), .int (.num (bitsToIntSignedTwos e.addr)), .int (.num 0),
      .int (.num (-2))]
  | .tock => #[.int (.num (Int.ofNat e.balance)), .int (.num (bitsToIntSignedTwos e.addr)), .int (.num (-1)),
      .int (.num (-2))]

/-- The parameters of the inbound message, `c7[0][17]` (`INMSGPARAMS`, `INMSG_*`: `Tx.inMsgParams`). -/
def inMsgParams (e : Env) : Array Value :=
  let b (x : Bool) : Value := .int (.num (if x then -1 else 0))
  let n (x : Nat) : Value := .int (.num (Int.ofNat x))
  let msg : Array Value :=
    #[b e.info.bounce, b e.info.bounced, .slice (Slice.ofCell (Cell.mkOrdinary e.info.src)), n e.info.fwdFee,
      n e.info.createdLt, n e.info.createdAt, n e.info.value.grams, n e.value,
      match e.valueExtra with | some c => .cell c | none => .null,
      match e.init with | some c => .cell c | none => .null]
  let none : Array Value :=
    #[n 0, n 0, .slice (Slice.ofCell (Cell.mkOrdinary #[false, false])), n 0, n 0, n 0, n 0, n 0, .null, .null]
  match e.kind with
  | .external | .internal => msg
  | .tick | .tock => none

/-- What the tuple of parameters `c7[0]` (`SmartContractInfo`, `Tx.c7`) of a run of `code` in `e` is:
its size and the entries a contract reads (the seed any integer: a contract may set it). -/
structure Params (e : Env) (code : Cell) (params : Array Value) : Prop where
  size_ge : 10 ≤ params.size
  size_le : params.size ≤ 18
  now : params[3]! = .int (.num (Int.ofNat e.now))
  blockLt : params[4]! = .int (.num (Int.ofNat e.blockLt))
  lt : params[5]! = .int (.num (Int.ofNat e.lt))
  seed : ∃ n : Int, params[6]! = .int (.num n)
  balance : params[7]! = balanceTuple e.balance e.balanceExtra
  myAddr : params[8]! = .slice (Slice.ofCell e.myAddr)
  config : params[9]! = .cell e.configRoot
  v4 : 4 ≤ e.gv → 14 ≤ params.size ∧ params[10]! = .cell code ∧ params[11]! = balanceTuple e.value e.valueExtra ∧
    params[12]! = .int (.num (Int.ofNat e.storageFees)) ∧ params[13]! = e.prevBlocks
  v6 : 6 ≤ e.gv → 17 ≤ params.size ∧ params[15]! = .int (.num (Int.ofNat e.duePayment))
  v11 : 11 ≤ e.gv → params.size = 18 ∧ params[17]! = .tuple e.inMsgParams
  below : (e.gv < 4 → params.size = 10) ∧ (e.gv < 6 → params.size ≤ 14) ∧ (e.gv < 11 → params.size ≤ 17)

/-- The state `st` is one the VM starts the code `code` from in the environment `e`: its stack, `c7` and
global version are those of `e`. -/
structure Starts (e : Env) (code : Cell) (st : VmState) : Prop where
  stack : st.stack = e.stack
  c7 : ∃ params, st.regs.c7 = #[.tuple params] ∧ e.Params code params
  gv : st.globalVersion = e.gv

end Env

/-! ## The header of the message -/

/-- The message cell `msg` begins with the internal header `info` (`int_msg_info$0`). -/
def IntHeader (msg : Cell) (info : IntMsgInfo) : Prop :=
  ∃ rest, Reader.intMsgInfo (Slice.ofCell msg) = some (info, rest)

/-- The message cell `msg` begins with an external header (`ext_in_msg_info$10`) with the source and the
destination of `info`, whose other fields are zeros. -/
def ExtHeader (msg : Cell) (info : IntMsgInfo) : Prop :=
  ∃ fee rest, Reader.extInMsgInfo (Slice.ofCell msg) = some ((info.src, info.dest, fee), rest) ∧
    info = { src := info.src, dest := info.dest }

/-! ## The message -/

/-- The parts of an inbound message. -/
structure InMsg where
  /-- an external message (`ext_in_msg_info$10`), not an internal one (`int_msg_info$0`) -/
  external : Bool
  /-- the header; of an external message the source and the destination, the other fields zeros -/
  info : IntMsgInfo
  /-- the `StateInit`: a cell of its own, or the bits and references of the one stored inline -/
  init : Option Cell
  /-- the body: the rest of the message, or the cell referenced -/
  body : Slice
  /-- the message after its header -/
  rest : Slice

/-- The header of the message `msg`: whether it is external, the header, and the message after it. -/
def readHeader (msg : Cell) : Option (Bool × IntMsgInfo × Slice) :=
  let s := Slice.ofCell msg
  if !s.haveBits 1 then none
  else if !(s.readBits 1)[0]! then (Reader.intMsgInfo s).map fun (info, s) => (false, info, s)
  else (Reader.extInMsgInfo s).map fun ((src, dest, _), s) => (true, { src, dest }, s)

/-- `init:(Maybe (Either StateInit ^StateInit))`: the `StateInit`, and the message after it. -/
def readInit (s : Slice) : Option (Option Cell × Slice) :=
  if s.haveBits 2 && bitsToNat (s.readBits 2) == 2 then
    (Reader.stateInitCell (s.advanceBits 2)).map fun (c, s) => (some c, s)
  else if s.haveBits 2 && bitsToNat (s.readBits 2) == 3 then
    let s := s.advanceBits 2
    if !s.haveRefs 1 then none else some (some s.cell.refs[s.refPos]!, { s with refPos := s.refPos + 1 })
  else if !s.haveBits 1 then none else some (none, s.advanceBits 1)

/-- `body:(Either X ^X)`. -/
def readBody (s : Slice) : Option Slice :=
  if !s.haveBits 1 then none
  else if !(s.readBits 1)[0]! then some (s.advanceBits 1)
  else
    let s := s.advanceBits 1
    if s.bitsRemaining != 0 || s.refsRemaining != 1 then none else some (Slice.ofCell s.cell.refs[s.refPos]!)

/-- The parts of the message `msg` (`Transaction::unpack_input_msg`, transaction.cpp:887-1030). -/
def readInMsg (msg : Cell) : Option InMsg := do
  let (external, info, rest) ← readHeader msg
  let (init, s) ← readInit rest
  let body ← readBody s
  return { external, info, init, body, rest }

/-- **The environment is one of a message or of tick-tock**: the message cell is ordinary, and the header, the
`StateInit` and the body are those the transaction reads from it (`readInMsg`). -/
structure Env.WF (e : Env) : Prop where
  message : e.kind = .external ∨ e.kind = .internal → e.msg.special = false ∧ ∃ m, readInMsg e.msg = some m ∧
    (if m.external then .external else .internal) = e.kind ∧ e.info = m.info ∧ e.init = m.init ∧ e.body = m.body

/-- The header of a message read. -/
theorem readHeader_header {msg : Cell} {ext : Bool} {info : IntMsgInfo} {rest : Slice}
    (h : readHeader msg = some (ext, info, rest)) :
    if ext then ExtHeader msg info else IntHeader msg info := by
  unfold readHeader at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases hi : Reader.intMsgInfo (Slice.ofCell msg) with
    | none => rw [hi] at h; cases h
    | some p => rw [hi] at h; cases h; exact ⟨_, hi⟩
  · cases hi : Reader.extInMsgInfo (Slice.ofCell msg) with
    | none => rw [hi] at h; cases h
    | some p => rw [hi] at h; cases h; exact ⟨_, _, hi, rfl⟩

theorem readInMsg_header {msg : Cell} {m : InMsg} (h : readInMsg msg = some m) :
    if m.external then ExtHeader msg m.info else IntHeader msg m.info := by
  simp only [readInMsg, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨ext, info, rest⟩, h1, ⟨init, s⟩, _, body, _, he⟩ := h
  cases he
  exact readHeader_header h1

theorem Env.WF.internal {e : Env} (h : e.WF) (hk : e.kind = .internal) :
    e.msg.special = false ∧ IntHeader e.msg e.info := by
  obtain ⟨hs, m, hm, hx, hi, _, _⟩ := h.message (Or.inr hk)
  have := readInMsg_header hm
  rw [hk] at hx
  cases hx' : m.external <;> rw [hx'] at hx this
  · exact ⟨hs, hi ▸ this⟩
  · cases hx

theorem Env.WF.external {e : Env} (h : e.WF) (hk : e.kind = .external) :
    e.msg.special = false ∧ ExtHeader e.msg e.info := by
  obtain ⟨hs, m, hm, hx, hi, _, _⟩ := h.message (Or.inl hk)
  have := readInMsg_header hm
  rw [hk] at hx
  cases hx' : m.external <;> rw [hx'] at hx this
  · cases hx
  · exact ⟨hs, hi ▸ this⟩

/-! ### Readers, step by step -/

/-- A read after another one. -/
theorem Reader.bind_eq_some {α β : Type} {r : Reader α} {f : α → Reader β} {s : Slice} {x : β × Slice} :
    (r >>= f) s = some x ↔ ∃ a s1, r s = some (a, s1) ∧ f a s1 = some x := by
  show (StateT.bind r f) s = some x ↔ _
  unfold StateT.bind
  cases h : r s with
  | none => simp [bind]
  | some p =>
    obtain ⟨a, s1⟩ := p
    constructor
    · intro hf; exact ⟨a, s1, rfl, hf⟩
    · rintro ⟨_, _, h', hf⟩; cases h'; exact hf

theorem Reader.pure_eq_some {α : Type} {a : α} {s : Slice} {x : α × Slice} :
    (pure a : Reader α) s = some x ↔ x = (a, s) := by
  show some (a, s) = some x ↔ _
  simp [eq_comm]

/-- A read of `n` bits: the bits and the slice moved past them. -/
theorem Reader.bits_eq_some {n : Nat} {s : Slice} {x : BitString × Slice} :
    Reader.bits n s = some x ↔ s.haveBits n = true ∧ x = (s.readBits n, s.advanceBits n) := by
  unfold Reader.bits
  split
  · rename_i h
    constructor
    · intro hx; cases hx; exact ⟨h, rfl⟩
    · rintro ⟨_, rfl⟩; rfl
  · rename_i h
    constructor
    · intro hx; cases hx
    · rintro ⟨h', _⟩; exact absurd h' h

theorem Reader.peek_eq_some {s : Slice} {x : Slice × Slice} : Reader.peek s = some x ↔ x = (s, s) := by
  simp [Reader.peek, eq_comm]

theorem Reader.fail_eq_some {α : Type} {s : Slice} {x : α × Slice} : (Reader.fail : Reader α) s = some x ↔ False := by
  simp [Reader.fail]

theorem Reader.uint_eq_some {n : Nat} {s : Slice} {x : Nat × Slice} :
    Reader.uint n s = some x ↔ s.haveBits n = true ∧ x = (bitsToNat (s.readBits n), s.advanceBits n) := by
  simp only [Reader.uint, Reader.bind_eq_some, Reader.bits_eq_some, Reader.pure_eq_some]
  constructor
  · rintro ⟨a, s1, ⟨h1, h2⟩, rfl⟩; cases h2; exact ⟨h1, rfl⟩
  · rintro ⟨h1, rfl⟩; exact ⟨_, _, ⟨h1, rfl⟩, rfl⟩

theorem Reader.bool_eq_some {s : Slice} {x : Bool × Slice} :
    Reader.bool s = some x ↔ s.haveBits 1 = true ∧ x = ((s.readBits 1)[0]!, s.advanceBits 1) := by
  simp only [Reader.bool, Reader.bind_eq_some, Reader.bits_eq_some, Reader.pure_eq_some]
  constructor
  · rintro ⟨a, s1, ⟨h1, h2⟩, rfl⟩; cases h2; exact ⟨h1, rfl⟩
  · rintro ⟨h1, rfl⟩; exact ⟨_, _, ⟨h1, rfl⟩, rfl⟩

theorem advanceBits_advanceBits (s : Slice) (a b : Nat) : (s.advanceBits a).advanceBits b = s.advanceBits (a + b) := by
  simp [Slice.advanceBits, Nat.add_assoc]

theorem haveBits_iff (s : Slice) (n : Nat) : s.haveBits n = true ↔ s.bitPos + n ≤ s.cell.bits.size := by
  simp [Slice.haveBits]

theorem readBits_size {s : Slice} {n : Nat} (h : s.haveBits n = true) : (s.readBits n).size = n := by
  rw [haveBits_iff] at h
  simp [Slice.readBits]; omega

theorem haveBits_advance (s : Slice) (a n : Nat) : (s.advanceBits a).haveBits n = s.haveBits (a + n) := by
  simp [Slice.haveBits, Slice.advanceBits, Nat.add_assoc]

theorem take_ok {s : Slice} {n : Nat} (h : s.haveBits n = true) :
    s.takeBitsAsNatCellUnd n = .ok (bitsToNat (s.readBits n), s.advanceBits n) := by
  unfold Slice.takeBitsAsNatCellUnd; rw [if_pos h]; rfl

theorem bitsToNat_one {bs : BitString} (h : bs.size = 1) : bitsToNat bs = if bs[0]! then 1 else 0 := by
  obtain ⟨l⟩ := bs
  match l, h with
  | [a], _ => cases a <;> rfl

/-! ### An address at the head of a slice

The transaction reads the addresses of a header with `Reader.msgAddressInt`, the VM with
`Slice.skipMessageAddr` (`LDMSGADDR`): where both read one, it is the same. -/

/-- The bits an address occupies: what `Reader.msgAddressInt` returns is the slice's next bits, the rest is
the slice moved past them, and the VM (`LDMSGADDR`) reads the same bits or (an anycast or `addr_var` from
version 10) none. -/
theorem Reader.msgAddressInt_eq' {s s' : Slice} {b : BitString} (h : Reader.msgAddressInt s = some (b, s')) :
    s' = s.advanceBits b.size ∧ b = s.readBits b.size ∧ s.haveBits b.size = true ∧
      ∀ gv, s.skipMessageAddr gv = .ok s' ∨ gv ≥ 10 ∧ s.skipMessageAddr gv = .error .cellUnd := by
  simp only [Reader.msgAddressInt, Reader.bind_eq_some, Reader.peek_eq_some, Reader.uint_eq_some] at h
  obtain ⟨_, _, hp, _, _, ⟨h2, ht⟩, h⟩ := h
  cases hp; cases ht
  have hlt : bitsToNat (s.readBits 2) < 4 := by
    have := bitsToNat_lt_pow (s.readBits 2)
    rwa [readBits_size h2] at this
  generalize htag : bitsToNat (s.readBits 2) = tag at h hlt
  by_cases ht2 : tag < 2
  · rw [if_pos ht2] at h
    simp only [Reader.bind_eq_some, Reader.fail_eq_some] at h
    simp at h
  rw [if_neg ht2] at h
  simp only [Reader.bind_eq_some, Reader.pure_eq_some] at h
  obtain ⟨_, _, hu, pfx, s3, hm, h⟩ := h
  cases hu
  -- the optional anycast
  have hany : ∃ k, 1 ≤ k ∧ (pfx.map (fun p : BitString => 5 + p.size)).getD 0 + 1 = k ∧ s3 = s.advanceBits (2 + k) ∧ s.haveBits (2 + k) = true ∧
      ∀ gv, (s.advanceBits 2).skipMaybeAnycast gv = .ok s3 ∨ gv ≥ 10 ∧ (s.advanceBits 2).skipMaybeAnycast gv = .error .cellUnd := by
    simp only [Reader.maybe, Reader.bind_eq_some, Reader.bool_eq_some] at hm
    obtain ⟨_, _, ⟨h1, hb⟩, hm⟩ := hm
    cases hb
    have hbn := bitsToNat_one (readBits_size h1)
    rw [haveBits_advance] at h1
    split at hm
    · rename_i hb
      simp only [Reader.bind_eq_some, Reader.uint_eq_some, Reader.pure_eq_some] at hm
      obtain ⟨p, _, ⟨d, _, ⟨h5, hd⟩, hm⟩, hx⟩ := hm
      cases hd; cases hx
      split at hm
      · simp only [Reader.bind_eq_some, Reader.fail_eq_some] at hm
        simp at hm
      rename_i hd
      simp only [Reader.bind_eq_some, Reader.pure_eq_some, Reader.bits_eq_some] at hm
      obtain ⟨_, _, hu, hb', hx⟩ := hm
      cases hu; cases hx
      have hs := readBits_size hb'
      simp only [haveBits_advance, advanceBits_advanceBits] at h5 hb' hs hd ⊢
      refine ⟨_, ?_, rfl, ?_, ?_, ?_⟩
      · omega
      · simp only [Option.map_some, Option.getD_some, hs]; congr 1; omega
      · simp only [Option.map_some, Option.getD_some, hs]
        rw [← hb']; congr 1; omega
      · intro gv
        rw [if_pos hb] at hbn
        unfold Slice.skipMaybeAnycast
        rw [take_ok (by rw [haveBits_advance]; exact h1)]
        simp only [bind, Except.bind, hbn]
        by_cases hg : gv ≥ 10
        · refine Or.inr ⟨hg, ?_⟩
          rw [if_neg (by decide), if_pos hg]
          rfl
        · left
          rw [if_neg (by decide), if_neg hg]
          unfold Slice.takeAnycastDepth
          rw [take_ok (by simp only [haveBits_advance, advanceBits_advanceBits]; exact h5)]
          have hd' : ¬ (bitsToNat ((s.advanceBits (2 + 1)).readBits 5) < 1 ∨ bitsToNat ((s.advanceBits (2 + 1)).readBits 5) > 30) := by omega
          simp only [bind, Except.bind, pure, Except.pure, advanceBits_advanceBits]
          rw [if_neg hd']
          simp only [haveBits_advance, hb', advanceBits_advanceBits]
          rfl
    · rename_i hb
      rw [Reader.pure_eq_some] at hm
      cases hm
      refine ⟨1, Nat.le_refl _, rfl, advanceBits_advanceBits _ _ _, h1, ?_⟩
      intro gv
      left
      rw [if_neg hb] at hbn
      unfold Slice.skipMaybeAnycast
      rw [take_ok (by rw [haveBits_advance]; exact h1)]
      simp [bind, Except.bind, hbn, pure, Except.pure]
  obtain ⟨k, hk, hpfx, rfl, hk2, hskip⟩ := hany
  have hlen : (pfx.map (fun p : BitString => 5 + p.size)).getD 0 = k - 1 := by omega
  simp only [hlen] at h
  split at h
  · rename_i ht
    simp only [Reader.bind_eq_some, Reader.bits_eq_some, Reader.pure_eq_some] at h
    obtain ⟨_, _, ⟨h8, hx⟩, hb⟩ := h
    cases hx; cases hb
    rw [haveBits_advance] at h8
    have e : 2 + (1 + (k - 1)) + 8 + 256 = 2 + k + (8 + 256) := by omega
    rw [e, readBits_size h8, advanceBits_advanceBits]
    refine ⟨rfl, rfl, h8, fun gv => ?_⟩
    have ht' : tag = 2 := by simpa using ht
    unfold Slice.skipMessageAddr
    rw [take_ok h2, htag, ht']
    simp only [bind, Except.bind]
    rcases hskip gv with hs | hs
    · left
      simp only [hs, haveBits_advance, h8, if_true, advanceBits_advanceBits]
      rfl
    · refine Or.inr ⟨hs.1, ?_⟩
      simp only [hs.2]
  · rename_i ht
    simp only [Reader.bind_eq_some, Reader.uint_eq_some, Reader.bits_eq_some, Reader.pure_eq_some] at h
    obtain ⟨_, _, ⟨h9, hx⟩, _, _, ⟨h10, hy⟩, hb⟩ := h
    cases hx; cases hy; cases hb
    simp only [haveBits_advance, advanceBits_advanceBits] at h9 h10 ⊢
    generalize hl : bitsToNat ((s.advanceBits (2 + k)).readBits 9) = len at h10 ⊢
    have e : 2 + (1 + (k - 1)) + 9 + 32 + len = 2 + k + 9 + (32 + len) := by omega
    rw [e, readBits_size h10]
    refine ⟨rfl, rfl, h10, fun gv => ?_⟩
    have ht' : tag = 3 := by
      have : tag ≠ 2 := by simpa using ht
      omega
    unfold Slice.skipMessageAddr
    rw [take_ok h2, htag, ht']
    simp only [bind, Except.bind]
    by_cases hg : gv ≥ 10
    · refine Or.inr ⟨hg, ?_⟩; rw [if_pos hg]
    · rw [if_neg hg]
      rcases hskip gv with hs | hs
      · left
        simp only [hs, pure, Except.pure]
        rw [take_ok (by rw [haveBits_advance]; exact h9)]
        simp only [hl, haveBits_advance, advanceBits_advanceBits, h10, if_true]
      · exact absurd hs.1 hg

/-- `Reader.msgAddressInt_eq'` without the version. -/
theorem Reader.msgAddressInt_eq {s s' : Slice} {b : BitString} (h : Reader.msgAddressInt s = some (b, s')) :
    s' = s.advanceBits b.size ∧ b = s.readBits b.size ∧ s.haveBits b.size = true ∧
      ∀ gv, s.skipMessageAddr gv = .ok s' ∨ s.skipMessageAddr gv = .error .cellUnd :=
  let h := Reader.msgAddressInt_eq' h
  ⟨h.1, h.2.1, h.2.2.1, fun gv => (h.2.2.2 gv).imp id And.right⟩

/-! ### The internal header -/

/-- The slice between two positions over the same references, as `LDMSGADDR` pushes it: the bits, no reference. -/
theorem prefixCell_moved (c : Cell) (p n r : Nat) :
    Slice.prefixCell ⟨c, p, r⟩ ⟨c, n, r⟩ = Cell.mkOrdinary (c.bits.extract p n) #[] := by
  show Cell.mkOrdinary (c.bits.extract p n) (c.refs.extract r r) = _
  rw [Array.extract_eq_empty_of_le (Nat.min_le_left _ _)]

/-- The first four bits one by one. -/
theorem four_flags {bs : BitString} (h : 4 ≤ bs.size) :
    bs.extract 0 4 = #[(bs.extract 0 1)[0]!, (bs.extract 1 2)[0]!, (bs.extract 2 3)[0]!, (bs.extract 3 4)[0]!] := by
  obtain ⟨l⟩ := bs
  match l, h with
  | a :: b :: c :: d :: t, _ => simp

/-- **What FunC reads of an internal header**: the four flags (`load_uint(4)`), then the sender: `LDMSGADDR`
after them reads the bits of `info.src`, or fails with cell_und. -/
theorem IntHeader.read' {msg : Cell} {info : IntMsgInfo} (h : IntHeader msg info) :
    msg.bits.extract 0 4 = #[false, info.ihrDisabled, info.bounce, info.bounced] ∧
      4 + info.src.size ≤ msg.bits.size ∧
      msg.bits.extract 4 (4 + info.src.size) = info.src ∧
      ∀ gv, Slice.skipMessageAddr ⟨msg, 4, 0⟩ gv = .ok ⟨msg, 4 + info.src.size, 0⟩ ∨
        gv ≥ 10 ∧ Slice.skipMessageAddr ⟨msg, 4, 0⟩ gv = .error .cellUnd := by
  obtain ⟨rest, h⟩ := h
  simp only [Reader.intMsgInfo, Reader.bind_eq_some, Reader.bool_eq_some] at h
  obtain ⟨_, _, ⟨h1, hx⟩, h⟩ := h
  cases hx
  split at h
  · simp only [Reader.bind_eq_some, Reader.fail_eq_some] at h
    simp at h
  rename_i hb0
  simp only [Reader.bind_eq_some, Reader.bool_eq_some, Reader.pure_eq_some] at h
  obtain ⟨_, _, hu, _, _, ⟨h2, hx2⟩, _, _, ⟨h3, hx3⟩, _, _, ⟨h4, hx4⟩, src, _, hs, dest, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hinfo⟩ := h
  cases hu; cases hx2; cases hx3; cases hx4
  cases hinfo
  simp only [haveBits_advance, advanceBits_advanceBits] at h2 h3 h4 hs ⊢
  obtain ⟨e1, e2, e3, e4⟩ := Reader.msgAddressInt_eq' hs
  have e : (Slice.ofCell msg).advanceBits (1 + 1 + 1 + 1) = ⟨msg, 4, 0⟩ := rfl
  rw [e] at e1 e2 e3 e4
  rw [haveBits_iff] at h4 e3
  refine ⟨?_, e3, e2.symm, ?_⟩
  · rw [four_flags (show 4 ≤ msg.bits.size by simpa [Slice.ofCell] using h4)]
    have hb0' : (msg.bits.extract 0 1)[0]! = false := by simpa using hb0
    rw [hb0']
    rfl
  · intro gv
    rcases e4 gv with h | h
    · left; rw [h, e1]; rfl
    · exact Or.inr h

/-- `IntHeader.read'` without the version. -/
theorem IntHeader.read {msg : Cell} {info : IntMsgInfo} (h : IntHeader msg info) :
    msg.bits.extract 0 4 = #[false, info.ihrDisabled, info.bounce, info.bounced] ∧
      4 + info.src.size ≤ msg.bits.size ∧
      msg.bits.extract 4 (4 + info.src.size) = info.src ∧
      ∀ gv, Slice.skipMessageAddr ⟨msg, 4, 0⟩ gv = .ok ⟨msg, 4 + info.src.size, 0⟩ ∨
        Slice.skipMessageAddr ⟨msg, 4, 0⟩ gv = .error .cellUnd :=
  let h := IntHeader.read' h
  ⟨h.1, h.2.1, h.2.2.1, fun gv => (h.2.2.2 gv).imp id And.right⟩
/-- The slice `LDMSGADDR` pushes when it reads the sender from the message cell: the bits of `info.src`, no
reference, the slice `INMSG_SRC` pushes. -/
theorem IntHeader.prefix_src {msg : Cell} {info : IntMsgInfo} (h : IntHeader msg info) :
    Slice.prefixCell ⟨msg, 4, 0⟩ ⟨msg, 4 + info.src.size, 0⟩ = Cell.mkOrdinary info.src #[] := by
  rw [prefixCell_moved, h.read.2.2.1]

/-! ## The environment of a transaction -/

/-- The environment of the compute phase of `u` (as `u` is after the phase: the balance of the phase is
`Tx.vmBalance`). -/
def Tx.env (u : Tx) : Env where
  kind := match u.kind with
    | .ord => if u.inMsgExtern then .external else .internal
    | .tick => .tick
    | .tock => .tock
  msg := u.inMsg
  info := u.inMsgInfo
  init := u.inMsgState
  body := u.inMsgBody
  value := u.msgBalanceRemaining
  valueExtra := u.msgExtra
  balance := u.vmBalance
  balanceExtra := u.balanceExtra
  now := u.now
  blockLt := u.account.blockLt
  lt := u.startLt
  addr := u.account.addr
  myAddr := u.myAddr
  myAddrExact := u.myAddrExact
  configRoot := u.cfg.root
  prevBlocks := u.cfg.prevBlocks
  storageFees := (u.storagePhase.map (·.feesCollected)).getD 0
  duePayment := u.duePayment
  gv := u.gv

theorem Tx.env_params (u : Tx) (seed : BitString) {code : Cell} (hc : u.newCode = some code) :
    ∃ params, ({ u with balance := u.vmBalance } : Tx).c7 seed = .tuple params ∧ u.env.Params code params := by
  unfold Tx.c7
  refine ⟨_, rfl, ?_⟩
  have hin : ({ u with balance := u.vmBalance } : Tx).inMsgParams = .tuple u.env.inMsgParams := by
    simp only [Tx.inMsgParams, Env.inMsgParams, Tx.env]
    cases u.kind
    · cases u.inMsgExtern <;> rfl
    · rfl
    · rfl
  rw [hin]
  have hgv : u.env.gv = u.gv := rfl
  generalize hp : u.env.inMsgParams = p
  by_cases h4 : 4 ≤ u.gv <;> by_cases h6 : 6 ≤ u.gv <;> by_cases h11 : 11 ≤ u.gv <;>
    first
    | omega
    | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => ?_, ?_⟩ <;> first
        | (exact absurd h h11)
        | (refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> first | omega | simp [h4, h6, h11])
        | (rw [hp]; simp [h4, h6, h11]; done)
        | simp [h4, h6, h11, hc, Tx.env, balanceTuple])

/-- **The VM of a compute phase starts in the environment of its transaction** (`VmStart.Facts`: the stack
of `prepare_vm_stack`, `c7` of `prepare_vm_c7`). -/
theorem VmStart.Facts.starts {gas : GasPrices} {seed : BitString} {u : Tx} {st : VmState} {code : Cell}
    (h : VmStart.Facts gas seed u st) (hc : u.newCode = some code) : u.env.Starts code st where
  stack := by
    rw [h.stack]
    unfold Tx.vmStack Env.stack Tx.env
    cases u.kind
    · cases u.inMsgExtern <;> rfl
    · rfl
    · rfl
  c7 := by
    obtain ⟨params, h1, h2⟩ := u.env_params seed hc
    exact ⟨params, by rw [h.c7, h1], h2⟩
  gv := h.gv

/-! ## The run in its environment -/

/-- `Ran` in the environment `e`: a committed run of the compute phase from a state of `VmStart` of the code
`code` and the data `data` whose stack, `c7` and global version are those of `e`, and whose global version and library collections satisfy
`Lib`. -/
def RanInWith (Lib : LibCond) (e : Env) (code : Cell) (data : Option Cell) (c4 c5 : Cell) : Prop :=
  ∃ st, VmStart code (data.getD Cell.empty) st ∧ e.Starts code st ∧ (vmFinal st).cstate.committed = true ∧
    (vmFinal st).gas.gasCredit = 0 ∧ c4 = (vmFinal st).cstate.c4 ∧ c5 = (vmFinal st).cstate.c5 ∧
    Lib.Of st.globalVersion st.libraries

/-- `RanInWith` with any libraries. -/
abbrev RanIn : Env → Cell → Option Cell → Cell → Cell → Prop := RanInWith .any

theorem RanInWith.ranIn {Lib : LibCond} {e : Env} {code : Cell} {data : Option Cell} {c4 c5 : Cell}
    (h : RanInWith Lib e code data c4 c5) : RanIn e code data c4 c5 := by
  obtain ⟨st, h1, h2, h3, h4, h5, h6, _⟩ := h
  exact ⟨st, h1, h2, h3, h4, h5, h6, LibCond.of_any _ _⟩

/-- A run in an environment is a run. -/
theorem RanIn.ran {e : Env} {code : Cell} {data : Option Cell} {c4 c5 : Cell} (h : RanIn e code data c4 c5)
    (hw : e.WF) : Ran code data c4 c5 := by
  obtain ⟨st, hs, hst, hc, hg, h4, h5, hl⟩ := h
  refine ⟨st, hs, hc, hg, h4, h5, ?_, hl⟩
  intro bal val msg body ext he
  have hs := hst.stack.symm.trans he
  unfold Env.stack at hs
  split at hs <;> rename_i hk
  · have e := congrArg (fun s : Stack => s[2]?) hs
    simp only [computePhaseStack] at e
    simp at e
    rw [← e]; exact (hw.external hk).1
  · have e := congrArg (fun s : Stack => s[2]?) hs
    simp only [computePhaseStack] at e
    simp at e
    rw [← e]; exact (hw.internal hk).1
  · have e := congrArg Array.size hs
    simp [computePhaseStack] at e
  · have e := congrArg Array.size hs
    simp [computePhaseStack] at e

end TvmLean.Tx
