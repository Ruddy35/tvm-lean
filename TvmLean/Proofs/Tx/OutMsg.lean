import TvmLean.Proofs.Tx.Env

/-!
# What an outbound message is

A contract asks for a message with `SENDRAWMSG mode msg`, an action of the action list. What the account sends is not
`msg`: the action phase (`Tx.actionSendMsg`, C++ `try_action_send_msg`) replaces the source, rewrites the destination,
takes the fees off the value or adds them, adds to it what the mode says, and may move the `StateInit` and the body into
references. `OutMsg` is a message sent, by its fields, `OutMsg.cell` its cell, and

* `SentAs e mode msg o`: the message `o` that the action `SENDRAWMSG mode msg` of a run in the environment `e` sends:
  its source is the account, its destination that of `msg` (`destAs`: the same address, in the form the action phase
  writes), its `bounce` flag that of `msg`, its value at most what the mode allows (`ValueAs`), its `StateInit` and its
  body those of `msg`, in place or in a reference;
* `Sent e c5 o`: `o` is sent by an action of the action list `c5`.

`actionPhaseRun_out` (TvmLean/Proofs/Tx/ActionOut.lean) proves that every message the action phase sends is the cell of
such an `o`, so a rule "every message sent goes to X" is `∀ o, Sent e c5 o → o.dest = X`.
-/

namespace TvmLean.Tx

/-- A message an account sends. -/
structure OutMsg where
  /-- an external one (`ext_out_msg_info$11`), not an internal one -/
  external : Bool
  ihrDisabled : Bool := true
  /-- the receiver returns it if it fails -/
  bounce : Bool := false
  /-- the source, as the bits of its address -/
  src : BitString
  /-- the destination -/
  dest : BitString
  /-- the value the receiver gets -/
  value : Currencies := { grams := 0 }
  /-- the IHR fee, from version 12 the extra flags -/
  extraFlags : Nat := 0
  /-- what is left of the forwarding fee for the next validators -/
  fwdFee : Nat := 0
  createdLt : Nat
  createdAt : Nat
  /-- the bits and references of `init:(Maybe (Either StateInit ^StateInit))` -/
  init : Slice
  /-- the bits and references of `body:(Either X ^X)` -/
  body : Slice

/-- The header as the action phase writes it. -/
def OutMsg.header (o : OutMsg) : W :=
  if o.external then ((((({} : W).uint 3 2).bitStr o.src).bitStr o.dest).uint o.createdLt 64).uint o.createdAt 32
  else
    let w : W := (((({} : W).bool false).bool o.ihrDisabled).bool o.bounce).bool false
    let w := ((w.bitStr o.src).bitStr o.dest).currencies { grams := o.value.grams, extra := o.value.extra }
    let w := (w.grams o.extraFlags).grams o.fwdFee
    (w.uint o.createdLt 64).uint o.createdAt 32

/-- The cell of the message. -/
def OutMsg.cell (o : OutMsg) : Cell := ((o.header.slice o.init).slice o.body).cell

/-- The `init` field `s` with its `StateInit` moved into a reference. -/
def initInRef (s : Slice) : Slice := Slice.ofCell (Cell.mkOrdinary #[true, true] #[(s.advanceBits 2).toCellRemaining])

/-- The `body` field `s` moved into a reference, where it is not in one already. -/
def bodyInRef (s : Slice) : Slice :=
  if (s.readBits 1)[0]! then s else Slice.ofCell (Cell.mkOrdinary #[true] #[(s.advanceBits 1).toCellRemaining])

/-- The parts of a `MsgAddressInt`: its tag, the anycast, the workchain, the length and the address. -/
def Reader.destParts : Reader (Nat × Option (Nat × BitString) × Int × Nat × BitString) := do
  let tag ← Reader.uint 2
  let anycast ← Reader.maybe (do
    let d ← Reader.uint 5
    return (d, ← Reader.bits d))
  if tag == 2 then return (tag, anycast, ← Reader.int 8, 256, ← Reader.bits 256)
  else if tag == 3 then
    let len ← Reader.uint 9
    let wc ← Reader.int 32
    return (tag, anycast, wc, len, ← Reader.bits len)
  else Reader.fail

/-- The `anycast:(Maybe Anycast)` field of an address the account of address `mine` writes: its own prefix, of the
length of the one given. -/
def anycastBits (mine : BitString) : Option (Nat × BitString) → BitString
  | some (d, _) => #[true] ++ natToBits d 5 ++ mine.extract 0 d
  | none => #[false]

/-- The anycast prefix is not that of the address `mine`. -/
def otherAnycast (mine : BitString) : Option (Nat × BitString) → Bool
  | some (d, pfx) => pfx != mine.extract 0 d
  | none => false

/-- The address of these parts, written as the action phase of the account of address `mine` does, or `dest`, its bits, if
nothing is to change. -/
def destWritten (mine dest : BitString) (tag : Nat) (anycast : Option (Nat × BitString)) (wc : Int) (len : Nat)
    (addr : BitString) : BitString :=
  let std := len == 256 && -128 ≤ wc && wc < 128
  if (tag == 3 && std) || otherAnycast mine anycast then
    if std then #[true, false] ++ anycastBits mine anycast ++ (({} : W).int wc 8).bits ++ addr
    else #[true, true] ++ anycastBits mine anycast ++ natToBits len 9 ++ (({} : W).int wc 32).bits ++ addr
  else dest

/-- The destination `dest` as the action phase of the account of address `mine` writes it
(`Transaction::check_rewrite_dest_addr`): the same bits, but for an `addr_var` that fits an `addr_std`, written so, and
an anycast (before version 10), whose prefix becomes the account's own. -/
def destAs (mine dest : BitString) : BitString :=
  if !dest[0]! then dest
  else match Reader.destParts (Slice.ofCell (Cell.mkOrdinary dest)) with
    | none => dest
    | some ((tag, anycast, wc, len, addr), _) => destWritten mine dest tag anycast wc len addr

/-- The value `out` of the message sent, for an action of the mode `mode` with the value `value`: with neither the
mode 64 nor 128, the grams asked for, less the fees unless the mode has the flag 1 (the fees paid apart); with 64, at
most those and the value of the inbound message; always at most the balance. -/
def ValueAs (e : Env) (mode : Nat) (value out : Currencies) : Prop :=
  (mode &&& 0xc0 = 0 → out.grams ≤ value.grams ∧ (mode &&& 1 ≠ 0 → out.grams = value.grams)) ∧
    (mode &&& 0x80 = 0 → out.grams ≤ value.grams + e.value) ∧ out.grams ≤ e.balance

/-- The header of the message `o` sent, from that of the action's message. -/
def HeaderAs (e : Env) (mode : Nat) (o : OutMsg) : RelaxedInfo → Prop
  | .int _ bounce _ _ dest value _ _ _ _ =>
    o.external = false ∧ o.bounce = bounce ∧ o.dest = destAs e.addr dest ∧ ValueAs e mode value o.value
  | .ext _ dest => o.external = true ∧ o.dest = destAs e.addr dest ∧ o.value.grams = 0

/-- **The message `o` that the action `SENDRAWMSG mode msg` sends** in the environment `e`. -/
def SentAs (e : Env) (mode : Nat) (msg : Cell) (o : OutMsg) : Prop :=
  ∃ m, parseRelaxedMsg msg validateMaxCells = some m ∧ HeaderAs e mode o m.info ∧
    (o.src = e.myAddr.bits ∨ o.src = e.myAddrExact.bits) ∧ o.createdAt = e.now ∧
    (o.init = m.init ∨ o.init = initInRef m.init) ∧ (o.body = m.body ∨ o.body = bodyInRef m.body)

/-- The action list `c5` sends the message `msg` with the mode `mode`, after the actions of the list `prev`. -/
def SendsAfter (c5 : Cell) (mode : Nat) (msg prev : Cell) : Prop :=
  ∃ i, (∀ j ≤ i, ¬Terminal (actionNode c5 j)) ∧ parseOutAction (actionNode c5 i) = some (.sendMsg mode msg) ∧ (actionNode c5 i).refs[0]! = prev

/-- What the reserves of the action list `prev` leave: `v` is no more than the balance less the grams of each `RAWRESERVE` in it with the mode 0
(exactly so many) or 2 (at most so many). -/
def Within (e : Env) (prev : Cell) (v : Nat) : Prop :=
  ∀ mode x, ActionIn prev (.reserve mode x) → mode = 0 ∨ mode = 2 → v ≤ e.balance - x.grams

/-- **`o` is a message the action list `c5` sends** in the environment `e`: that of one of its `SENDRAWMSG` actions, with no more than the reserves
before it leave. -/
def Sent (e : Env) (c5 : Cell) (o : OutMsg) : Prop :=
  ∃ mode msg prev, SendsAfter c5 mode msg prev ∧ SentAs e mode msg o ∧ Within e prev o.value.grams

theorem SendsAfter.actionIn {c5 : Cell} {mode : Nat} {msg prev : Cell} (h : SendsAfter c5 mode msg prev) : ActionIn c5 (.sendMsg mode msg) := by
  obtain ⟨i, h1, h2, _⟩ := h
  exact ⟨i, h1, h2⟩

/-! ## The destination -/

theorem destAs_of {mine dest addr : BitString} {tag len : Nat} {anycast : Option (Nat × BitString)} {wc : Int} {r : Slice}
    (h1 : ¬(!dest[0]!) = true)
    (h2 : Reader.destParts (Slice.ofCell (Cell.mkOrdinary dest)) = some ((tag, anycast, wc, len, addr), r)) :
    destAs mine dest = destWritten mine dest tag anycast wc len addr := by
  unfold destAs
  rw [if_neg h1, h2]

/-- An address that is not `MsgAddressInt` stays as it is. -/
theorem destAs_ext {mine dest : BitString} (h : dest[0]! = false) : destAs mine dest = dest := by
  simp [destAs, h]

end TvmLean.Tx
