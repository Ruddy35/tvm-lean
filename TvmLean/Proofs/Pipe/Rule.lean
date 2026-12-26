import TvmLean.Proofs.Tx.Standard
import TvmLean.Proofs.Tx.OneSend
import TvmLean.Proofs.Layout.Change

/-!
# The language of rules of the pipeline, and what its rules mean

An agent describes a contract in a small language (tools/pipeline/README.md): the fields of its data, the messages it takes,
rules on a transaction. The text is parsed into the types here, and what a rule says is said once, for every rule there can be:

* `Ty`, `Val`, `Part`, `Shape`: the fields of the data, by the instruction that reads each, over the data cell and the cells it
  refers to; `Shape.Reads shape data vs`: the values `vs` are those of the fields, in order;
* `Num`, `Adr`, `Key`, `Cond`: the terms and conditions, over the environment of the transaction (`Tx.Env`), the data before
  and after, the messages sent (`Tx.Sent`);
* `Rule`, and `Rule.Holds r e old new actions`: a relation of the kind `contract-check` proves of every transaction.

The numbers are natural ones with sums and products only, so nothing is cut off at zero. The text that `contract-check`
proves is written by a program; a theorem in the same module (`<rule>.link`) says that it implies `Holds` of the rule as
data, so that the program is not trusted. What decides a rule on a concrete transaction is TvmLean/Proofs/Pipe/Check.lean.
-/

namespace TvmLean.Pipe

open TvmLean.Layout (Field Addr)

/-! ## The data -/

/-- What a field is, by the instruction that reads it. -/
inductive Ty where
  /-- `LDU n`: a number, a key, a hash -/
  | uint (n : Nat)
  /-- `LDI n` -/
  | int (n : Nat)
  /-- `LDGRAMS` -/
  | coins
  /-- `LDSTDADDR` -/
  | addr
  /-- `LDOPTSTDADDR` -/
  | optAddr
  /-- `LDREF` -/
  | cell
  /-- `LDDICT`: a dictionary with keys of `key` bits, or an optional reference (`key` is 0 then) -/
  | dict (key : Nat)
  deriving DecidableEq, Repr, Inhabited, Lean.FromJson, Lean.ToJson

/-- The value of a field. -/
inductive Val where
  | num (n : Nat)
  | int (x : Int)
  | addr (a : Addr)
  | optAddr (a : Option Addr)
  | cell (c : Cell)
  | dict (r : Option Cell)
  deriving Inhabited

/-- The field of this type with this value, if the value is one of the type. -/
def Ty.field : Ty → Val → Option Field
  | .uint n, .num x => some (.uint n x)
  | .int n, .int x => some (.int n x)
  | .coins, .num x => some (.coins x)
  | .addr, .addr a => some (.stdAddr a)
  | .optAddr, .optAddr a => some (.optStdAddr a)
  | .cell, .cell c => some (.ref c)
  | .dict _, .dict r => some (.dict r)
  | _, _ => none

/-- The fields of these types with these values. -/
def fields : List Ty → List Val → Option (List Field)
  | [], [] => some []
  | t :: ts, v :: vs => (t.field v).bind fun f => (fields ts vs).map (f :: ·)
  | _, _ => none

/-- The fields of one cell: the data cell, or the cell in the field `slot` of the shape. `exact`: there is nothing after them. -/
structure Part where
  slot : Option Nat
  tys : List Ty
  exact : Bool
  deriving DecidableEq, Repr, Inhabited, Lean.FromJson, Lean.ToJson

/-- The fields of the data: those of the data cell, then those of the cells in fields before. The fields are numbered through all parts. -/
abbrev Shape := List Part

/-- The cell of a part. -/
def cellOf (data : Cell) (all : List Val) : Option Nat → Option Cell
  | none => some data
  | some i => match all[i]? with
    | some (.cell c) => some c
    | _ => none

/-- The cell `c` holds the fields of the part `p` with the values `vs`. -/
def Part.Reads (p : Part) (c : Cell) (vs : List Val) : Prop :=
  ∃ fs, fields p.tys vs = some fs ∧ if p.exact then Layout.Exactly c fs else Layout.At c fs

/-- The parts, one after another, have the values `vs`; `all` are the values of all the parts. -/
def readsFrom (data : Cell) (all : List Val) : Shape → List Val → Prop
  | [], vs => vs = []
  | p :: ps, vs => (∃ c, cellOf data all p.slot = some c ∧ p.Reads c (vs.take p.tys.length)) ∧ readsFrom data all ps (vs.drop p.tys.length)

/-- **The fields of the data are `vs`.** -/
def Shape.Reads (s : Shape) (data : Cell) (vs : List Val) : Prop := readsFrom data vs s vs

/-! ## The terms -/

/-- The slice after a field of this type. -/
def Ty.skip : Ty → Slice → Slice
  | .uint n, s | .int n, s => s.advanceBits n
  | .coins, s => s.advanceBits (4 + 8 * bitsToNat (s.readBits 4))
  | .addr, s => s.advanceBits 267
  | .optAddr, s => if s.readBits 2 = #[false, false] then s.advanceBits 2 else s.advanceBits 267
  | .cell, s => { s with refPos := s.refPos + 1 }
  | .dict _, s => if s.readBits 1 = #[true] then { s.advanceBits 1 with refPos := s.refPos + 1 } else s.advanceBits 1

/-- The slice after these fields. -/
def skips (ts : List Ty) (s : Slice) : Slice := ts.foldl (fun s t => t.skip s) s

/-- The number a field of this type is at the start of a slice; of a slice too short, that of the bits it has. -/
def Ty.num : Ty → Slice → Nat
  | .uint n, s => bitsToNat (s.readBits n)
  | .coins, s => Layout.coins s
  | _, _ => 0

/-- The bits of the address at the start of a slice. -/
def Ty.adr : Ty → Slice → BitString
  | .optAddr, s => if s.readBits 2 = #[false, false] then #[false, false] else s.readBits 267
  | _, s => s.readBits 267

/-- Where the fields of a message start: after its operation (`op`), or at the start of the body. -/
def bodyFrom (e : Tx.Env) (op : Bool) : Slice := if op then e.body.advanceBits 32 else e.body

/-- What a condition speaks of: the transaction, its data before and after, the values of their fields, its actions. -/
structure Ctx where
  e : Tx.Env
  old : Cell
  new : Cell
  acts : Cell
  olds : List Val
  news : List Val

/-- The value of a field, after the transaction (`new`) or before it. -/
def Ctx.val (x : Ctx) (new : Bool) (i : Nat) : Val := (if new then x.news else x.olds).getD i default

/-- An address. -/
inductive Adr where
  | slot (new : Bool) (i : Nat)
  /-- a field of the message, after the fields `skip` -/
  | msg (op : Bool) (skip : List Ty) (t : Ty)
  | me
  | lit (workchain : Int) (hash : Nat)
  /-- `addr_none` -/
  | none
  /-- of an external message: whatever its source is -/
  | sender
  /-- the destination of the message sent -/
  | outDest
  deriving DecidableEq, Repr, Inhabited, Lean.FromJson, Lean.ToJson

/-- The bits of the address. -/
def Adr.eval (x : Ctx) (o : Tx.OutMsg) : Adr → BitString
  | .slot new i => match x.val new i with
    | .addr a => a.bits
    | .optAddr (some a) => a.bits
    | _ => #[false, false]
  | .msg op skip t => t.adr (skips skip (bodyFrom x.e op))
  | .me => x.e.myAddr.bits
  | .lit w h => (Addr.mk w h).bits
  | .none => #[false, false]
  | .sender => x.e.sender
  | .outDest => o.dest

mutual

/-- A number. -/
inductive Num where
  | lit (n : Nat)
  | slot (new : Bool) (i : Nat)
  /-- a field of the message, after the fields `skip` -/
  | msg (op : Bool) (skip : List Ty) (t : Ty)
  /-- what the account got with the message -/
  | value
  /-- the balance, the value of the message in it -/
  | balance
  | now
  /-- the TON of the message sent -/
  | outValue
  /-- a field of the record of the dictionary in the field `d`, after the fields `skip`: 0 if there is no such record -/
  | recd (new : Bool) (d : Nat) (key : Key) (skip : List Ty) (t : Ty)
  | add (a b : Num)
  | mul (a b : Num)

/-- A key of a dictionary. -/
inductive Key where
  /-- a number in so many bits -/
  | num (bits : Nat) (x : Num)
  /-- the 267 bits of an address -/
  | adr (a : Adr)
  /-- the last 256 bits of an address -/
  | hash (a : Adr)

end

deriving instance Repr, Lean.FromJson, Lean.ToJson for Num, Key
instance : Inhabited Num := ⟨.lit 0⟩
instance : Inhabited Key := ⟨.num 0 (.lit 0)⟩

/-- The record of a dictionary in the field `d` at a key. -/
def Ctx.record (x : Ctx) (new : Bool) (d : Nat) (key : BitString) : Option Cell :=
  match x.val new d with
  | .dict r => Dict.value r key
  | _ => none

mutual

def Num.eval (x : Ctx) (o : Tx.OutMsg) : Num → Nat
  | .lit n => n
  | .slot new i => match x.val new i with
    | .num n => n
    | _ => 0
  | .msg op skip t => t.num (skips skip (bodyFrom x.e op))
  | .value => x.e.value
  | .balance => x.e.balance
  | .now => x.e.now
  | .outValue => o.value.grams
  | .recd new d key skip t => match x.record new d (key.eval x o) with
    | some c => t.num (skips skip (Slice.ofCell c))
    | none => 0
  | .add a b => a.eval x o + b.eval x o
  | .mul a b => a.eval x o * b.eval x o

def Key.eval (x : Ctx) (o : Tx.OutMsg) : Key → BitString
  | .num bits n => natToBits (n.eval x o) bits
  | .adr a => a.eval x o
  | .hash a => (a.eval x o).extract 11 267

end

/-! ## The conditions -/

/-- A condition on a transaction, or on one of the messages it sends (inside `everySent`). -/
inductive Cond where
  | tru
  | eq (a b : Num)
  | le (a b : Num)
  | adrEq (a b : Adr)
  /-- an internal message from this address -/
  | sender (a : Adr)
  | external
  | internal
  | tickTock
  /-- an internal message, no bounced one, whose body starts with these 32 bits -/
  | message (op : Nat)
  | bounced
  /-- the body has a signature with this key at this place (`CHKSIGNU`) -/
  | signed (key : Num) (sig : Tx.SigPlace)
  /-- the field keeps its value -/
  | same (i : Nat)
  /-- the data is the same cell -/
  | sameData
  /-- there is a record of the dictionary in the field `d` at the key -/
  | present (new : Bool) (d : Nat) (key : Key)
  /-- the records of the dictionary in the field `d`, with keys of so many bits, are the same but for those at these keys -/
  | othersSame (d bits : Nat) (keys : List Key)
  /-- the contract sends something (only in what a rule takes for granted) -/
  | sends
  /-- the contract sends nothing -/
  | quiet
  /-- the contract sends one message at most (only in what a rule says): `everySent` bounds each, not how many there are -/
  | once
  /-- every message the contract sends is so (only in what a rule says) -/
  | everySent (c : Cond)
  | outBounce
  | outExternal
  /-- the first 32 bits of the body of the message sent, also in a reference -/
  | outOp (op : Nat)
  /-- the actions install a code -/
  | installs
  | not (c : Cond)
  | and (a b : Cond)
  | or (a b : Cond)
  deriving Inhabited

deriving instance Repr, Lean.FromJson, Lean.ToJson for Tx.SigPlace
deriving instance Repr, Lean.FromJson, Lean.ToJson for Cond

/-- The body of a message sent starts with these 32 bits, in it or in its reference. -/
def outStarts (o : Tx.OutMsg) (op : Nat) : Prop :=
  let b := if o.body.readBits 1 = #[true] then Slice.ofCell o.body.cell.refs[o.body.refPos]! else o.body.advanceBits 1
  b.readBits 32 = natToBits op 32

instance (o : Tx.OutMsg) (op : Nat) : Decidable (outStarts o op) := by unfold outStarts; infer_instance

/-- What a condition says; `o` is the message sent, inside `everySent`. -/
def Cond.Holds (x : Ctx) (o : Tx.OutMsg) : Cond → Prop
  | .tru => True
  | .eq a b => a.eval x o = b.eval x o
  | .le a b => a.eval x o ≤ b.eval x o
  | .adrEq a b => a.eval x o = b.eval x o
  | .sender a => x.e.kind = .internal ∧ x.e.sender = a.eval x o
  | .external => x.e.kind = .external
  | .internal => x.e.kind = .internal
  | .tickTock => x.e.kind = .tick ∨ x.e.kind = .tock
  | .message op => x.e.kind = .internal ∧ x.e.bounced = false ∧ x.e.body.bitPos + 32 ≤ x.e.body.cell.bits.size ∧
      x.e.body.readBits 32 = natToBits op 32
  | .bounced => x.e.kind = .internal ∧ x.e.bounced = true
  | .signed key sig => (x.e.kind = .external ∨ x.e.kind = .internal) ∧
      chkSignU x.e.gv (cellHash (sig.cell x.e.body)) (key.eval x o) (sig.bits x.e.body) = true
  | .same i => x.val true i = x.val false i
  | .sameData => x.new = x.old
  | .present new d key => (x.record new d (key.eval x o)).isSome = true
  | .othersSame d bits keys => ∀ k : BitString, k.size = bits → k ∉ keys.map (·.eval x o) → x.record true d k = x.record false d k
  | .sends => ∃ o, Tx.Sent x.e x.acts o
  | .quiet => ∀ o, ¬Tx.Sent x.e x.acts o
  | .once => Tx.OneSend x.acts
  | .everySent c => ∀ o, Tx.Sent x.e x.acts o → c.Holds x o
  | .outBounce => o.bounce = true
  | .outExternal => o.external = true
  | .outOp op => outStarts o op
  | .installs => ∃ c, Tx.Installs x.acts c
  | .not c => ¬c.Holds x o
  | .and a b => a.Holds x o ∧ b.Holds x o
  | .or a b => a.Holds x o ∨ b.Holds x o

/-! ## The rules -/

/-- No message: what `o` is outside `everySent`, where no condition speaks of it. -/
def noMsg : Tx.OutMsg :=
  { external := false, src := #[], dest := #[], createdLt := 0, createdAt := 0, init := Slice.ofCell Cell.empty, body := Slice.ofCell Cell.empty }

/-- A rule on the transactions of a contract whose data have the shape `shape`: if what is assumed and the premise hold, so does the conclusion. -/
structure Rule where
  shape : Shape
  assumed : Cond := .tru
  premise : Cond := .tru
  concl : Cond
  deriving Inhabited, Repr, Lean.FromJson, Lean.ToJson

/-- **What the rule says of a transaction**: the data before and after are of the shape, and of the values of their fields, the
message and what is sent the rule is true. -/
def Rule.Holds (r : Rule) (e : Tx.Env) (old new acts : Cell) : Prop :=
  ∃ olds news, r.shape.Reads old olds ∧ r.shape.Reads new news ∧
    (r.assumed.Holds ⟨e, old, new, acts, olds, news⟩ noMsg → r.premise.Holds ⟨e, old, new, acts, olds, news⟩ noMsg →
      r.concl.Holds ⟨e, old, new, acts, olds, news⟩ noMsg)

/-- What is always true of the data: their shape, and a condition on the values of their fields. -/
structure Always where
  shape : Shape
  cond : Cond := .tru
  deriving Inhabited, Repr, Lean.FromJson, Lean.ToJson

/-- The data are of the shape, and the condition is true of them. -/
def Always.Holds (a : Always) (data : Cell) : Prop :=
  ∃ vs, a.shape.Reads data vs ∧ a.cond.Holds ⟨default, data, data, Cell.empty, vs, vs⟩ noMsg

end TvmLean.Pipe
