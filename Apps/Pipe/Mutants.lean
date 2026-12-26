import Apps.Pipe.Run

/-!
# Broken copies of a code

A copy differs from the code in one instruction, replaced by another of the same length, so that every cell keeps its size and every
place its bit: a check taken out, a comparison turned or moved by one, operands swapped, a rounding turned, a number changed,
data not stored, a message not sent. `places` walks the code as the machine reads it (the continuations an instruction carries, the
implicit jumps, the methods of a dictionary of procedures) and knows for every instruction the cell and the bit it stands at.
-/

namespace Pipe

open TvmLean TvmLean.Tx

/-- A slice of code: where its cell is in the whole code (`path`, the bit 0 of the cell there, the first of its references there). -/
structure Where where
  path : List Nat
  base : Nat
  refBase : Nat
  s : Slice

structure Place where
  path : List Nat
  bit : Nat
  len : Nat
  instr : Instr
  spot : Spot
  bits : BitString
  /-- the instruction after it, if there is one in the cell -/
  next : Option Instr := none
  /-- in a procedure with this number, if in one -/
  proc : Option Int := none

/-- The code slices an instruction carries, with whether they are in references. -/
def codeOf : Instr → List Slice
  | .pushRefCont c => [Slice.ofCell c]
  | .pushCont c | .ifref c | .ifnotref c | .ifjmpref c | .ifnotjmpref c | .ifrefElse c | .ifelseRef c | .callRef c | .jmpRef c | .jmpRefData c => [c]
  | .ifrefElseRef t f => [t, f]
  | .contExt (.ifbitjmpref _ c) | .contExt (.ifnbitjmpref _ c) => [c]
  | _ => []

/-- The values of a dictionary of code, with where they are. -/
def procs : Nat → List Nat → Cell → Nat → BitString → List (BitString × Where)
  | 0, _, _, _, _ => []
  | fuel + 1, path, c, n, pfx =>
    match parseDictLabel c n with
    | .error _ => []
    | .ok lbl =>
      let key := pfx ++ dictLabelBits lbl
      let rem := n - lbl.len
      let s := lbl.remainder.advanceBits lbl.storedBits
      if rem == 0 then [(key, { path, base := 0, refBase := 0, s })]
      else if s.refsRemaining < 2 then []
      else procs fuel (path ++ [s.refPos]) (s.cell.refs[s.refPos]!) (rem - 1) (key.push false) ++
        procs fuel (path ++ [s.refPos + 1]) (s.cell.refs[s.refPos + 1]!) (rem - 1) (key.push true)

def keyInt (k : BitString) : Int :=
  let u := bitsToNat k
  if k.size > 0 && k[0]! then (u : Int) - (2 ^ k.size : Nat) else u

structure Walk where
  places : Array Place := #[]
  seen : Std.HashSet (List Nat × Nat) := {}
  /-- where no instruction could be read -/
  holes : Array (List Nat × Nat) := #[]

partial def walk (w : Where) (proc : Option Int) (acc : Walk) : Walk := Id.run do
  let mut acc := acc
  let mut s := w.s
  let mut last : Option Nat := none
  repeat
    let at_ := (w.path, w.base + s.bitPos)
    if s.bitsRemaining == 0 then
      if s.refsRemaining != 0 then
        acc := walk { path := w.path ++ [w.refBase + s.refPos], base := 0, refBase := 0, s := Slice.ofCell s.cell.refs[s.refPos]! } proc acc
      return acc
    if acc.seen.contains at_ then return acc
    acc := { acc with seen := acc.seen.insert at_ }
    match decodeCp0WithBits s with
    | .error _ => return { acc with holes := acc.holes.push at_ }
    | .ok (i, _, rest) =>
      let len := rest.bitPos - s.bitPos
      if let some k := last then acc := { acc with places := acc.places.modify k ({ · with next := some i }) }
      last := some acc.places.size
      acc := { acc with places := acc.places.push { path := w.path, bit := at_.2, len, instr := i, spot := spotOf s, bits := s.readBits len, proc } }
      let cs := codeOf i
      -- a body in the bits after the head of the instruction, or in references
      if let .pushCont c := i then
        acc := walk { path := w.path, base := at_.2 + len - c.cell.bits.size, refBase := w.refBase + s.refPos, s := c } proc acc
      else
        let first := w.refBase + s.refPos
        for (c, k) in cs.zipIdx do
          acc := walk { path := w.path ++ [first + k], base := 0, refBase := 0, s := c } proc acc
      if let .dictPushConst d n := i then
        for (k, v) in procs (n + 2) (w.path ++ [w.refBase + s.refPos]) d n #[] do
          acc := walk v (some (keyInt k)) acc
      s := rest
  return acc

/-- The instructions of a code. -/
def places (code : Cell) : Walk := walk { path := [], base := 0, refBase := 0, s := Slice.ofCell code } none {}

/-- `code` with these bits at this place. -/
def patch : (path : List Nat) → (bit : Nat) → BitString → Cell → Cell
  | [], bit, b, c => Cell.mkOrdinary (c.bits.extract 0 bit ++ b ++ c.bits.extract (bit + b.size) c.bits.size) c.refs
  | i :: path, bit, b, c => Cell.mkOrdinary c.bits (c.refs.modify i (patch path bit b))

/-! ## What is broken -/

structure Mutant where
  place : Place
  /-- the kind of what is broken -/
  kind : String
  bits : BitString

def hexBits (s : String) : BitString := s.toList.foldl (fun b c =>
  let v := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'A'.toNat + 10
  b ++ natToBits v 4) #[]

/-- The bits an instruction carries as a constant, not as code. -/
def constOf : Instr → Option BitString
  | .stSliceConst s | .pushSliceConst s | .sdBeginsConst _ s => some (s.readBits s.bitsRemaining)
  | _ => none

/-- The instruction as the listing has it, with its constant. -/
def saidInstr (i : Instr) : String :=
  match constOf i with
  | some b => (i.pretty.takeWhile (· != '(')) ++ " x{" ++
      (if b.size % 4 == 0 then String.mk (List.map (fun k => (Nat.toDigits 16 (bitsToNat (b.extract (4 * k) (4 * k + 4)))).headD '0') (List.range (b.size / 4)))
       else "b" ++ String.mk (b.toList.map fun x => if x then '1' else '0')) ++ "}"
  | none => i.pretty

/-- The other instructions in the place of one, by its bits: the kind, the new bits. -/
def broken (p : Place) : List (String × BitString) := Id.run do
  let v := bitsToNat p.bits
  let h (n : Nat) := natToBits n p.len
  let mut out : List (String × BitString) := []
  let add (l : List (String × BitString)) (k : String) (b : BitString) := if b.size == p.len && b != p.bits then l ++ [(k, b)] else l
  let turned := "a comparison turned"
  let edge := "a comparison moved by one"
  let gone := "a check taken out"
  let num := "a number changed"
  if p.len == 8 then
    -- LESS, EQUAL, LEQ, GREATER, NEQ, GEQ
    match v with
    | 0xB9 => out := add (add out turned (h 0xBC)) edge (h 0xBB)
    | 0xBA => out := add out turned (h 0xBD)
    | 0xBB => out := add (add out turned (h 0xBE)) edge (h 0xB9)
    | 0xBC => out := add (add out turned (h 0xB9)) edge (h 0xBE)
    | 0xBD => out := add out turned (h 0xBA)
    | 0xBE => out := add (add out turned (h 0xBB)) edge (h 0xBC)
    | 0xA0 => out := add out "an addition turned into a subtraction" (h 0xA1)
    | 0xA1 => out := add (add out "operands swapped" (h 0xA2)) "a subtraction turned into an addition" (h 0xA0)
    | 0xA2 => out := add out "operands swapped" (h 0xA1)
    | 0xB0 => out := add out "`and` turned into `or`" (h 0xB1)
    | 0xB1 => out := add out "`or` turned into `and`" (h 0xB0)
    | 0x01 => out := add out "operands swapped" (h 0x00)
    -- IF, IFNOT, IFJMP, IFNOTJMP
    | 0xDE => out := add out "a condition turned" (h 0xDF)
    | 0xDF => out := add out "a condition turned" (h 0xDE)
    | 0xE0 => out := add out "a condition turned" (h 0xE1)
    | 0xE1 => out := add out "a condition turned" (h 0xE0)
    | _ => pure ()
    if v / 16 == 7 then out := add out num (h (0x70 + (v + 1) % 16))
  if p.len == 16 then
    let hi := v / 256
    let lo := v % 256
    let small (d : Nat) := h (hi * 256 + (lo + d) % 256)
    -- EQINT, LESSINT, GTINT, NEQINT
    match hi with
    | 0xC0 => out := add (add out turned (h (0xC300 + lo))) num (small 1)
    | 0xC1 => out := add (add out turned (h (0xC200 + lo))) edge (small 1)
    | 0xC2 => out := add (add out turned (h (0xC100 + lo))) edge (small 255)
    | 0xC3 => out := add (add out turned (h (0xC000 + lo))) num (small 1)
    | 0xA6 | 0xA7 | 0x80 => out := add out num (small 1)
    | 0xF2 =>
      -- THROWIF, THROWIFNOT with 6 bits
      if 0x40 ≤ lo && lo < 0xC0 then
        out := add out gone (hexBits "3000")
        out := add out turned (h (0xF200 + (if lo < 0x80 then lo + 0x40 else lo - 0x40)))
    | 0xE3 =>
      -- IFREF, IFNOTREF, IFJMPREF, IFNOTJMPREF
      if lo < 4 then out := add out "a condition turned" (h (0xE300 + (if lo % 2 == 0 then lo + 1 else lo - 1)))
    | _ => pure ()
    match v with
    -- SDEQ: the addresses compared are always the same; the answer turned is a check on the others
    | 0xC705 => out := add out gone (hexBits "5B7F")
    -- CHKSIGNU, CHKSIGNS: any signature is good (the hash is left in the place of the answer)
    | 0xF910 | 0xF911 => out := add out gone (hexBits "5B00")
    | 0xED54 => out := add out "data not stored" (hexBits "3000")
    | 0xFB00 => out := add out "a message not sent" (hexBits "5B00")
    | 0xFB02 => out := add out "a reserve left out" (hexBits "5B00")
    | 0xB608 => out := add out "the smaller turned into the larger" (hexBits "B609")
    | 0xB609 => out := add out "the larger turned into the smaller" (hexBits "B608")
    | _ => pure ()
  if p.len == 24 then
    let hi := v / 256
    if v / 65536 == 0xF2 && 0xD0 ≤ hi % 256 && hi % 256 < 0xE8 then
      if hi % 256 < 0xD8 then out := add (add out gone (hexBits "300000")) turned (h (v + 0x1000))
      else if 0xE0 ≤ hi % 256 then out := add (add out gone (hexBits "300000")) turned (h (v - 0x1000))
    if v / 65536 == 0x81 then out := add out num (h (v / 256 * 256 + (v + 1) % 256))
  if (p.len == 16 || p.len == 24) && v / 2 ^ (p.len - 8) == 0xA9 then
    -- division and shifts: the rounding is in the last two bits of the byte after A9 (down, nearest, up)
    let f := (v / 2 ^ (p.len - 16)) % 4
    let with_ (g : Nat) := h (v - f * 2 ^ (p.len - 16) + g * 2 ^ (p.len - 16))
    if f == 0 then out := add out "rounded the other way" (with_ 2)
    if f == 1 then out := add out "rounded the other way" (with_ 0)
    if f == 2 then out := add out "rounded the other way" (with_ 0)
  -- a constant: its bits are the last ones before the `1` that completes it; each of a short one, the last of a long one
  if let some b := constOf p.instr then
    let t := (List.range p.len).reverse.find? (fun k => p.bits[k]!) |>.getD 0
    if b.size > 0 && b.size ≤ t && p.bits.extract (t - b.size) t == b then
      for k in (if b.size ≤ 6 then List.range b.size else [b.size - 1]) do
        out := add out s!"the bit {k} of a constant turned" (p.bits.set! (t - b.size + k) (!b[k]!))
  -- a mode of sending: a number just before SENDRAWMSG
  if let some (.tonEnvOp .sendRawMsg) := p.next then
    if p.len == 8 && v / 16 == 7 then
      let m := v % 16
      if m < 8 then out := add out "the mode of sending changed" (h (0x70 + (if m == 0 then 2 else 0)))
    if p.len == 24 && v / 65536 == 0x81 then out := add out "the mode of sending changed" (hexBits "810080")
    if p.len == 16 && v / 256 == 0x80 then
      out := add out "the mode of sending changed" (h (0x8000 + (if v % 256 < 64 then v % 256 + 64 else 0)))
  return out

/-- What `patch` puts in the place decodes, to an instruction of the same length. -/
def fits (code : Cell) (p : Place) (b : BitString) : Bool :=
  let rec cellAt : List Nat → Cell → Option Cell
    | [], c => some c
    | i :: l, c => (c.refs[i]?).bind (cellAt l)
  match cellAt p.path (patch p.path p.bit b code) with
  | none => false
  | some c =>
    -- (the first of the instructions put there)
    match decodeCp0WithBits ⟨c, p.bit, 0⟩ with
    | .ok _ => true
    | .error _ => false

/-- **The broken copies of a code**: one for each instruction and each way to break it. -/
def mutants (code : Cell) : Walk × Array Mutant :=
  let w := places code
  (w, w.places.flatMap fun p => ((broken p).filter fun (_, b) => fits code p b).toArray.map fun (kind, bits) => { place := p, kind, bits })

def Mutant.code (m : Mutant) (code : Cell) : Cell := patch m.place.path m.place.bit m.bits code

end Pipe
