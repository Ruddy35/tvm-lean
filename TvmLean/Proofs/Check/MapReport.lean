import TvmLean.Proofs.Check.Map
import TvmLean.Proofs.Check.MapTx

/-!
# The behaviour map as a report

`contract_map` (TvmLean/Proofs/Check/Map.lean) leaves the map as an inductive predicate and its theorem;
here it is written out for tools (`#contract_map_json "file"`) and, from that file, for people
(`tools/contract-map`). A path's conditions and outcome are read off the type of its constructor: a term
the renderer knows is written in words (`body[0:32]`, `data.seqno`, `sender`), any other as Lean prints
it; the Lean term is always next to it (`raw`). Nothing here is proved: the words are a reading of the
theorem, the theorem is about the constructor.
-/

namespace TvmLean.Check.Report

open Lean Meta

/-- What the words of a report are about: the names of the variables of the path (a variable that an
equation of the path gives stands for the other side), the data at the start and the names of its
fields (the terms of its bits). -/
structure Ctx where
  names : Std.HashMap FVarId String := {}
  data : Option Expr := none
  fields : Array (Expr × String × Option Nat) := #[]

/-- `e` without what only changes the type of a value (casts, `Value.int`, `IntVal.num`). -/
def strip (e : Expr) : (depth : Nat := 16) → Expr
  | 0 => e
  | d + 1 =>
    let e := e.consumeMData
    if e.isAppOfArity ``Nat.cast 3 || [``Int.ofNat, ``Int.toNat, ``IntVal.num, ``Value.int, ``Value.slice,
        ``Value.cell, ``Value.builder].any (e.isAppOfArity · 1) then strip e.appArg! d
    else e

/-- The value of a literal number. -/
def lit? (e : Expr) : Option Int :=
  let e := strip e
  match e.nat? with
  | some n => some n
  | none => match e.int? with
    | some n => some n
    | none => e.rawNatLit?.map Int.ofNat

/-- A number in words: a power of two from `2 ^ 16` on as such. -/
def numText (n : Int) : String :=
  let k := n.toNat.log2
  if n ≥ 65536 && n.toNat == 2 ^ k then s!"2^{k}" else toString n

/-- The bits of a list of literal Booleans. -/
def bitsList? : (depth : Nat) → Expr → Option (List Bool)
  | 0, _ => none
  | d + 1, l =>
    if l.isAppOfArity ``List.nil 1 then some []
    else if l.isAppOfArity ``List.cons 3 then do
      let b ← if (l.getArg! 1).isConstOf ``Bool.true then some true
        else if (l.getArg! 1).isConstOf ``Bool.false then some false else none
      return b :: (← bitsList? d (l.getArg! 2))
    else none

/-- The bits of an array of literal Booleans, `#[...]`. -/
def bitsLit? (e : Expr) : Option (List Bool) :=
  if e.isAppOfArity ``List.toArray 2 then bitsList? 2000 e.appArg! else none

/-- Bits as `x{ab12}` or `b{0101}`. -/
def bitsText (bs : List Bool) : String :=
  let nib (l : List Bool) : Nat := l.foldl (fun a b => 2 * a + (if b then 1 else 0)) 0
  if bs.length % 4 == 0 && bs.length ≥ 8 then
    "x{" ++ String.mk ((List.range (bs.length / 4)).map fun i => Nat.digitChar (nib ((bs.drop (4 * i)).take 4))) ++ "}"
  else "b{" ++ String.mk (bs.map fun b => if b then '1' else '0') ++ "}"

/-- The size of an array of literal bits. -/
def litSize? (e : Expr) : Option Int :=
  if e.isAppOfArity ``Array.size 2 then (bitsLit? e.appArg!).map fun l => (l.length : Int) else none

/-- A number the term says: a literal, the size of literal bits, the least of two such (`min 32 #[...].size`). -/
def num? (e : Expr) : Option Int :=
  let e := strip e
  if e.isAppOfArity ``Min.min 4 then
    match (lit? (e.getArg! 2)).orElse fun _ => litSize? (e.getArg! 2), (lit? (e.getArg! 3)).orElse fun _ => litSize? (e.getArg! 3) with
    | some a, some b => some (min a b)
    | _, _ => none
  else (lit? e).orElse fun _ => litSize? e

/-- A sum as its other summands and its constant. -/
def linear (e : Expr) : (depth : Nat := 64) → Array Expr × Nat
  | 0 => (#[e], 0)
  | d + 1 =>
    if let some n := num? e then (#[], n.toNat)
    else if e.isAppOfArity ``HAdd.hAdd 6 then
      let (a, m) := linear (e.getArg! 4) d
      let (b, n) := linear (e.getArg! 5) d
      (a ++ b, m + n)
    else (#[e], 0)

/-- The names of the entries of the tuple of parameters `c7[0]`. -/
def paramNames : Array String :=
  #["magic", "actions", "msgs_sent", "now", "block_lt", "lt", "rand_seed", "balance", "my_address", "config",
    "my_code", "incoming_value", "storage_fees", "prev_blocks", "unpacked_config", "due_payment",
    "precompiled_gas", "in_msg"]

/-- The names of the entries of the inbound message's tuple `c7[0][17]`. -/
def inMsgNames : Array String :=
  #["in_msg.bounce", "in_msg.bounced", "sender", "in_msg.fwd_fee", "in_msg.lt", "in_msg.utime",
    "in_msg.orig_value", "in_msg.value", "in_msg.value_extra", "in_msg.state_init"]

/-- The text Lean prints of a term, on one line, shortened. -/
def plain (e : Expr) (max : Nat := 160) : MetaM String := do
  let s := toString (← ppExpr e)
  let s := " ".intercalate ((s.split Char.isWhitespace).filter (· ≠ ""))
  return if s.length > max then s.take max ++ "…" else s

/-- A variable of the path in words. -/
def varText (c : Ctx) (f : FVarId) : MetaM String := do
  if let some s := c.names[f]? then return s
  return toString (← f.getUserName).eraseMacroScopes

/-- The slice of an amount: `len` is a length of 4 or 5 bits read where the slice `s` has just been read up to. -/
def lengthBefore? (s len : Expr) : Option Expr := do
  guard (len.isAppOfArity ``bitsToNat 1 && len.appArg!.isAppOfArity ``Slice.readBits 2)
  let l := len.appArg!.getArg! 0
  let k ← lit? (len.appArg!.getArg! 1)
  guard (s.isAppOfArity ``Slice.mk 3)
  let (vs, n) := linear (s.getArg! 1)
  if l.isAppOfArity ``Slice.mk 3 then
    let (vs', n') := linear (l.getArg! 1)
    guard (s.getArg! 0 == l.getArg! 0 && vs == vs' && n == n' + k.toNat)
  else guard ((s.getArg! 0) == mkApp (mkConst ``Slice.cell) l && n == k.toNat)
  return l

/-- The cell of a slice that is the whole of a cell: `Slice.ofCell c`, `⟨c, 0, 0⟩`. -/
def wholeOf? (s : Expr) : Option Expr :=
  if s.isAppOfArity ``Slice.ofCell 1 then some s.appArg!
  else if s.isAppOfArity ``Slice.mk 3 && lit? (s.getArg! 1) == some 0 && lit? (s.getArg! 2) == some 0 then some (s.getArg! 0)
  else none

/-- The bits of a cell written out (`Cell.mkOrdinary b r`, `Cell.mk b r _ _`). -/
def bitsOf? (c : Expr) : Option Expr :=
  if c.isAppOfArity ``Cell.mkOrdinary 2 || c.isAppOfArity ``Cell.mk 4 then some (c.getArg! 0) else none

/-- `n` bits read at the slice `t` (in words): `body[0:32]`. -/
def rangeText (t n : String) : String :=
  if t.endsWith ":]" then
    let base := t.dropRight 2
    let i := (base.splitOn "[").getLast?.getD ""
    match i.toNat?, n.toNat? with
    | some a, some b => s!"{base.dropRight i.length}{a}:{a + b}]"
    | _, _ => s!"{base}: +{n}]"
  else s!"{t}[0:{n}]"

/-- A field of a cell's bits: its text, its length if known, its term, and of literal bits their value. -/
structure Seg where
  text : String
  len : Option Nat := none
  term : Expr
  lit : Option (List Bool) := none
  /-- The number stored, of a number. -/
  num : Option String := none
  deriving Inhabited

/-- The length in bytes of the amount `v` (`(natLenBits v + 7) / 8`), if `e` is one: `v`. -/
def amountLen? (e : Expr) : Option Expr := do
  let e := strip e
  guard (e.isAppOfArity ``HDiv.hDiv 6 && lit? (e.getArg! 5) == some 8)
  let a := strip (e.getArg! 4)
  guard (a.isAppOfArity ``HAdd.hAdd 6 && lit? (a.getArg! 5) == some 7)
  let l := strip (a.getArg! 4)
  guard (l.isAppOfArity ``natLenBits 1)
  return strip l.appArg!

/-- The fields with each amount (`Grams`: 4 bits of its length in bytes, then the bytes) as one. -/
def joinAmounts (segs : Array Seg) : Array Seg := Id.run do
  let mut out : Array Seg := #[]
  let mut i := 0
  for _ in [0:segs.size] do
    let some a := segs[i]? | break
    let v? := if a.term.isAppOfArity ``natToBits 2 && a.len == some 4 then amountLen? (a.term.getArg! 0) else none
    match v?, segs[i + 1]? with
    | some v, some b =>
      if b.term.isAppOfArity ``natToBits 2 && strip (b.term.getArg! 0) == v then
        let t := (b.num.getD b.text)
        out := out.push { text := s!"coins {t}", term := b.term, num := some t }
        i := i + 2
      else
        out := out.push a
        i := i + 1
    | _, _ =>
      out := out.push a
      i := i + 1
  return out

mutual

/-- A cell in words. -/
def cellText (c : Ctx) : (depth : Nat) → Expr → MetaM String
  | 0, _ => pure "…"
  | d + 1, e => do
    let e := (strip e)
    if c.data.any (· == e) then return "data"
    if e.isFVar then return ← varText c e.fvarId!
    if e.isConstOf ``Cell.empty then return "empty cell"
    if e.isAppOfArity ``Slice.cell 1 then return ← sliceText c d e.appArg!
    if e.isAppOfArity ``getElem! 8 && (e.getArg! 6).isAppOfArity ``Cell.refs 1 then
      let base ← cellText c d (e.getArg! 6).appArg!
      let (vs, n) := linear (e.getArg! 7)
      let more ← (vs.filter fun v => !v.isAppOfArity ``Slice.refPos 1).mapM (termText c d)
      let i := " + ".intercalate (more.toList ++ (if n == 0 && !more.isEmpty then [] else [toString n]))
      return s!"{base}.ref{if more.isEmpty then i else "(" ++ i ++ ")"}"
    if e.isAppOfArity ``Cell.mkOrdinary 2 then
      let segs := joinAmounts (← segments c d (e.getArg! 0))
      let refs ← refsText c d (e.getArg! 1)
      return "cell(" ++ ", ".intercalate (segs.toList.map (·.text) ++ refs) ++ ")"
    if e.isAppOfArity ``Cell.mk 4 then
      let segs := joinAmounts (← segments c d (e.getArg! 0))
      let refs ← refsText c d (e.getArg! 1)
      return "cell(" ++ ", ".intercalate (segs.toList.map (·.text) ++ refs) ++ ")"
    if e.isAppOfArity ``Slice.toCellRemaining 1 then return ← sliceText c d e.appArg!
    if e.isAppOfArity ``Slice.prefixCell 2 then return ← prefixText c d (e.getArg! 0) (e.getArg! 1)
    plain e

/-- The references of a cell in words. -/
def refsText (c : Ctx) : (depth : Nat) → Expr → MetaM (List String)
  | 0, _ => pure ["…"]
  | d + 1, e => do
    let e := e.consumeMData
    if e.isAppOfArity ``List.toArray 2 then return ← refsText c d e.appArg!
    if e.isAppOfArity ``List.nil 1 then return []
    if e.isAppOfArity ``List.cons 3 then
      return ("^" ++ (← cellText c d (e.getArg! 1))) :: (← refsText c d (e.getArg! 2))
    if e.isAppOfArity ``Array.push 3 then
      return (← refsText c d (e.getArg! 1)) ++ ["^" ++ (← cellText c d (e.getArg! 2))]
    if e.isAppOfArity ``HAppend.hAppend 6 then
      return (← refsText c d (e.getArg! 4)) ++ (← refsText c d (e.getArg! 5))
    if e.isAppOfArity ``Cell.refs 1 then
      let x := e.appArg!
      if x.isAppOfArity ``Cell.mk 4 || x.isAppOfArity ``Cell.mkOrdinary 2 then return ← refsText c d (x.getArg! 1)
      if x.isAppOfArity ``Slice.toCellRemaining 1 then
        let y := x.appArg!
        if let some z := wholeOf? y then return ← refsText c d (mkApp e.appFn! z)
      -- the bits of an address, no reference (`Slice.prefixCell` of a slice and the slice after it)
      if x.isAppOfArity ``Slice.prefixCell 2 then return []
      return ["refs of " ++ (← cellText c d x)]
    return [← plain e]

/-- The bits `e` as fields. -/
def segments (c : Ctx) : (depth : Nat) → Expr → MetaM (Array Seg)
  | 0, e => pure #[{ text := "…", term := e }]
  | d + 1, e => do
    let e := e.consumeMData
    if let some (_, nm, _) := c.fields.find? (·.1 == e) then
      let num := e.isAppOfArity ``natToBits 2
      return #[{ text := nm, len := if num then (lit? e.appArg!).map Int.toNat else none, term := e,
                 num := if num then some nm else none }]
    if let some bs := bitsLit? e then
      return if bs.isEmpty then #[] else #[{ text := bitsText bs, len := bs.length, term := e, lit := bs }]
    if e.isAppOfArity ``HAppend.hAppend 6 then
      return (← segments c d (e.getArg! 4)) ++ (← segments c d (e.getArg! 5))
    if e.isAppOfArity ``Array.push 3 then
      let s ← segments c d (e.getArg! 1)
      let b := e.getArg! 2
      let one := if b.isConstOf ``Bool.true then some [true] else if b.isConstOf ``Bool.false then some [false] else none
      let t ← match one with | some b => pure (bitsText b) | none => termText c d b
      return s.push { text := t, len := some 1, term := b, lit := one }
    if e.isAppOfArity ``natToBits 2 || e.isAppOfArity ``twosBits 2 then
      let n := (lit? (e.getArg! 1)).map Int.toNat
      if let (some n, some v) := (n, lit? (e.getArg! 0)) then
        let v := (v % (2 ^ n : Nat)).toNat
        return #[{ text := s!"{v}:u{n}", len := some n, term := e, num := some (toString v),
                   lit := (List.range n).map fun i => v.testBit (n - 1 - i) }]
      let len ← match n with | some n => pure (toString n) | none => pure s!"({← termText c d (e.getArg! 1)})"
      let t ← termText c d (e.getArg! 0)
      return #[{ text := s!"{t}:{if e.isAppOf ``twosBits then "i" else "u"}{len}", len := n, term := e, num := some t }]
    if e.isAppOfArity ``Slice.readBits 2 then
      return #[{ text := ← termText c d e, len := (lit? (e.getArg! 1)).map Int.toNat, term := e }]
    if e.isAppOfArity ``Cell.bits 1 then
      let x := e.appArg!
      if x.isAppOfArity ``Slice.toCellRemaining 1 then
        let y := x.appArg!
        -- the whole of a cell written out: its fields
        if let some b := (wholeOf? y).bind bitsOf? then return ← segments c d b
        return #[{ text := ← termText c d y, term := e }]
      if x.isAppOfArity ``Cell.mkOrdinary 2 || x.isAppOfArity ``Cell.mk 4 then return ← segments c d (x.getArg! 0)
      if x.isAppOfArity ``Slice.prefixCell 2 then
        -- the address of a standard address read (`LDSTDADDR`): 267 bits
        return #[{ text := ← cellText c d x, term := e }]
      return #[{ text := ← cellText c d x, term := e }]
    if e.isAppOfArity ``Array.extract 4 then
      let x := e.getArg! 1
      let (va, a) := linear (e.getArg! 2)
      let (vb, b) := linear (e.getArg! 3)
      -- all the bits of a cell of just these bits
      let n := e.getArg! 3
      if lit? (e.getArg! 2) == some 0 && n.isAppOfArity ``Slice.bitsRemaining 1 then
        if (wholeOf? n.appArg!).bind bitsOf? == some x then return ← segments c d x
      if va.size ≤ 1 && vb.size ≤ 1 then
        if x.isAppOfArity ``Cell.bits 1 then
          return #[{ text := s!"{← cellText c d x.appArg!}[{a}:{b}]", len := some (b - a), term := e }]
        if x.isAppOfArity ``Slice.readBits 2 && a == 0 && lit? (x.getArg! 1) == some (b : Int) then
          return ← segments c d x
    -- bits given by a definition (of the data's description): unfolded
    if let .const n _ := e.getAppFn then
      if (← getConstInfo n) matches .defnInfo _ then
        if let some e' ← unfoldDefinition? e then
          if e'.headBeta.isAppOf ``HAppend.hAppend then return ← segments c d e'.headBeta
    return #[{ text := ← plain e, term := e }]

/-- An address read at the slice `s` (of the inbound message: the sender). -/
def addrText (c : Ctx) : (depth : Nat) → Expr → MetaM String
  | 0, _ => pure "…"
  | d + 1, s => do
    let t ← sliceText c d s
    return if t == "msg[4:]" then "sender" else s!"address at {t}"

/-- The address between the slice `s` and the slice `t` after it: its bits where both are written out. -/
def prefixText (c : Ctx) : (depth : Nat) → (s t : Expr) → MetaM String
  | 0, _, _ => pure "…"
  | d + 1, s, t => do
    if t.isAppOfArity ``Slice.mk 3 then
      let p := if s.isAppOfArity ``Slice.mk 3 then linear (s.getArg! 1) else (#[], 0)
      let q := linear (t.getArg! 1)
      if p.1 == q.1 && q.2 > p.2 then return rangeText (← sliceText c d s) (toString (q.2 - p.2))
    addrText c d s

/-- A slice in words: the cell and the position it is at. -/
def sliceText (c : Ctx) : (depth : Nat) → Expr → MetaM String
  | 0, _ => pure "…"
  | d + 1, e => do
    let e := strip e
    if e.isFVar then return ← varText c e.fvarId!
    if e.isAppOfArity ``Slice.ofCell 1 then
      let x := e.appArg!
      if x.isAppOfArity ``Slice.prefixCell 2 then return ← prefixText c d (x.getArg! 0) (x.getArg! 1)
      return ← cellText c d x
    if e.isAppOfArity ``Slice.mk 3 then
      let nm ← cellText c d (e.getArg! 0)
      let (vs, n) := linear (e.getArg! 1)
      let more ← (vs.filter fun v => !v.isAppOfArity ``Slice.bitPos 1).mapM (termText c d)
      let off := " + ".intercalate (more.toList ++ (if more.isEmpty || n != 0 then [toString n] else []))
      let (_, k) := linear (e.getArg! 2)
      if off == "0" && k == 0 then return nm
      return s!"{nm}[{off}:]"
    if e.isAppOfArity ``getElem! 8 then return ← termText c d e
    plain e

/-- A term in words. -/
def termText (c : Ctx) : (depth : Nat) → Expr → MetaM String
  | 0, _ => pure "…"
  | d + 1, e => do
    let e := strip e
    if let some n := num? e then return numText n
    if e.isFVar then return ← varText c e.fvarId!
    let bin (op : String) (i j : Nat) : MetaM String := do
      return s!"{← atomText c d (e.getArg! i)} {op} {← atomText c d (e.getArg! j)}"
    if e.isAppOfArity ``HAdd.hAdd 6 then
      let (vs, n) := linear e
      -- a position in the bits or the references of a slice
      if let #[v] := vs then
        if v.isAppOfArity ``Slice.bitPos 1 && v.appArg!.isFVar then return s!"bit {n} of {← sliceText c d v.appArg!}"
        if v.isAppOfArity ``Slice.refPos 1 && v.appArg!.isFVar then return s!"reference {n} of {← sliceText c d v.appArg!}"
      return " + ".intercalate ((← vs.mapM (atomText c d)).toList ++ (if n == 0 then [] else [numText n]))
    if e.isAppOfArity ``Slice.bitPos 1 && e.appArg!.isFVar then return s!"bit 0 of {← sliceText c d e.appArg!}"
    if e.isAppOfArity ``Slice.refPos 1 && e.appArg!.isFVar then return s!"reference 0 of {← sliceText c d e.appArg!}"
    for (n, op) in [ (``HSub.hSub, "-"), (``HMul.hMul, "*"), (``HDiv.hDiv, "/"),
        (``HMod.hMod, "%"), (``HPow.hPow, "^")] do
      if e.isAppOfArity n 6 then return ← bin op 4 5
    if e.isAppOfArity ``Eq 3 then return ← bin "=" 1 2
    if e.isAppOfArity ``LE.le 4 then return ← bin "≤" 2 3
    if e.isAppOfArity ``LT.lt 4 then return ← bin "<" 2 3
    if e.isAppOfArity ``And 2 then return ← bin "and" 0 1
    if e.isAppOfArity ``Or 2 then return ← bin "or" 0 1
    if e.isAppOfArity ``bitsToNat 1 then
      let x := e.appArg!
      if let some bs := bitsLit? x then return bitsText bs
      return ← termText c d x
    if e.isAppOfArity ``Slice.readBits 2 then
      let s := e.getArg! 0
      -- the bits of a cell of the code
      if s.isAppOfArity ``Slice.mk 3 && (s.getArg! 0).isAppOfArity ``Cell.mk 4 then
        if let (some bs, some a, some n) := (bitsLit? ((s.getArg! 0).getArg! 0), lit? (s.getArg! 1), lit? (e.getArg! 1)) then
          return bitsText ((bs.drop a.toNat).take n.toNat)
      let n := e.getArg! 1
      let t ← sliceText c d s
      -- all of it, or an amount (`Grams`: its length in bytes read just before)
      if n.isAppOfArity ``Slice.bitsRemaining 1 && n.appArg! == s then return t
      if n.isAppOfArity ``HMul.hMul 6 && lit? (n.getArg! 5) == some 8 then
        if let some l := lengthBefore? s (strip (n.getArg! 4)) then
          return s!"amount at {← sliceText c d l}"
      return rangeText t (← termText c d n)
    if e.isAppOfArity ``getElem! 8 then
      let xs := e.getArg! 6
      if xs.isAppOfArity ``Cell.refs 1 then return ← cellText c d e
      let t ← termText c d xs
      if let some i := lit? (e.getArg! 7) then
        if t == "params" then return (paramNames[i.toNat]?).getD s!"params[{i}]"
        if t == "in_msg" then return (inMsgNames[i.toNat]?).getD s!"in_msg[{i}]"
      return s!"{t}[{← termText c d (e.getArg! 7)}]"
    if e.isAppOfArity ``Min.min 4 then
      return s!"min({← termText c d (e.getArg! 2)}, {← termText c d (e.getArg! 3)})"
    if e.isAppOfArity ``Array.size 2 then
      if e.appArg!.isAppOfArity ``Cell.bits 1 then return s!"size of {← cellText c d e.appArg!.appArg!}"
      return s!"size of {← termText c d e.appArg!}"
    if e.isAppOfArity ``Spec.loadIntValue 2 then
      let t ← termText c d e.appArg!
      return if (e.getArg! 0).isConstOf ``Bool.true then t else s!"signed {t}"
    if e.isAppOfArity ``cellHash 1 then return s!"hash({← cellText c d e.appArg!})"
    if e.isAppOfArity ``Array.extract 4 || e.isAppOfArity ``Cell.bits 1 then
      return ", ".intercalate ((← segments c d e).toList.map (·.text))
    if let .const n _ := e.getAppFn then
      -- a field of the data's description (`d.seqno`)
      if let some info ← getProjectionFnInfo? n then
        if e.getAppNumArgs == info.numParams + 1 && e.appArg!.isFVar && !info.fromClass then
          return s!"{← varText c e.appArg!.fvarId!}.{n.getString!}"
      if e.getAppNumArgs > 0 && !(n.getRoot == `TvmLean && n.components.length ≤ 3) then
        let t ← inferType e
        if t.isConstOf ``BitString then return " ".intercalate ((← segments c d e).toList.map (·.text))
    let ty ← try whnfR (← inferType e) catch _ => pure (mkConst ``Nat)
    if ty.isConstOf ``Cell then return ← cellText c d e
    if ty.isConstOf ``Slice then return ← sliceText c d e
    plain e

/-- A term in words, in parentheses where it is a sum or the like. -/
def atomText (c : Ctx) : (depth : Nat) → Expr → MetaM String
  | 0, _ => pure "…"
  | d + 1, e => do
    let s ← termText c d e
    let e := strip e
    let infx := [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``And, ``Or, ``Eq, ``LE.le,
      ``LT.lt].any e.isAppOf
    return if infx && (lit? e).isNone then "(" ++ s ++ ")" else s

end

/-- A condition of a path. -/
structure Cond where
  /-- What it is about: `sender`, `signature`, `op`, `time`, `message`, `data`, `body`, `size` (enough bits or
  references to read), `limit` (a new cell or number fits), `env` (the shape of `c7`), `def` (it names a
  variable), `shape` (the data as given), `version`, `other`. A reading of the words, no proof. -/
  cls : String
  text : String
  raw : String
  /-- An equality or a truth that holds on the path (not a negation, not an inequality). -/
  eq : Bool := false
  /-- Of a `size`: of what, and how many bits. -/
  need : Option (String × Nat) := none

/-- The variable that an equation `a = b` names: `b` a variable under constructors
(`Value.int (IntVal.num x)`, `Except.ok x`), with the other side. -/
def defines? (named : FVarId → Bool) : (depth : Nat) → (a b : Expr) → Option (FVarId × Expr)
  | 0, _, _ => none
  | d + 1, a, b =>
    let a := a.consumeMData
    let b := b.consumeMData
    if b.isFVar then (if named b.fvarId! then none else some (b.fvarId!, a))
    else if [``Value.int, ``IntVal.num, ``Value.tuple, ``Value.cell, ``Value.slice, ``Value.builder].any
        (b.isAppOfArity · 1) then
      defines? named d (if a.getAppFn == b.getAppFn && a.getAppNumArgs == 1 then a.appArg! else a) b.appArg!
    else if b.isAppOfArity ``Except.ok 3 || b.isAppOfArity ``Option.some 2 then defines? named d a b.appArg!
    else none

/-- `∀ x, a = C x → False`, `a = C → False`: what `a` is not. -/
def notA? : Expr → Option (Expr × String)
  | .forallE _ t (.const ``False _) _ => do
    let (_, a, v) ← t.eq?
    let v := if v.isAppOfArity ``Value.int 1 then v.appArg! else v
    let w ← match v.getAppFn with
      | .const ``Value.int _ | .const ``IntVal.num _ => some "an integer"
      | .const ``IntVal.nan _ => some "NaN"
      | .const ``Value.tuple _ => some "a tuple"
      | .const ``Value.slice _ => some "a slice"
      | .const ``Value.cell _ => some "a cell"
      | .const ``Value.builder _ => some "a builder"
      | .const ``Value.null _ => some "null"
      | .bvar _ => some "an integer"
      | _ => none
    return (a, w)
  | .forallE _ _ b _ => notA? b
  | _ => none

/-- A condition in words, or its negation. -/
def condText (c : Ctx) : (depth : Nat) → (e : Expr) → (neg : Bool) → MetaM String
  | 0, e, _ => plain e
  | d + 1, e, neg => do
    let e := e.consumeMData
    let n := if neg then "not " else ""
    if e.isAppOfArity ``Not 1 then return ← condText c d e.appArg! (!neg)
    -- `∀ x, a = .slice x → False`: `a` is not a slice
    if !neg then
      if let some (a, w) := notA? e then return s!"{← termText c 64 a} is not {w} (shape)"
    if e.isAppOfArity ``Decidable.decide 2 then return ← condText c d (e.getArg! 0) neg
    if e.isAppOfArity ``Eq 3 || e.isAppOfArity ``BEq.beq 4 then
      let a := e.appFn!.appArg!
      let b := e.appArg!
      if b.isConstOf ``Bool.true then return ← condText c d a neg
      if b.isConstOf ``Bool.false then return ← condText c d a (!neg)
      let a' := a
      let a := strip a
      if lit? b == some 0 && a.getAppNumArgs == 1 then
        if a.isAppOf ``Slice.refsRemaining then
          return s!"{← sliceText c 64 a.appArg!} has {if neg then "" else "no "}references"
        if a.isAppOf ``Slice.bitsRemaining then
          return s!"{← sliceText c 64 a.appArg!} {if neg then "has bits" else "is at its end"}"
      -- the first three bits `100` (`addr_std$10`, no anycast): what `LDSTDADDR` asks of the 267 bits
      if a.isAppOfArity ``Slice.readBits 2 && lit? (a.getArg! 1) == some 3 then
        if ← (try withReducible (isDefEq b (toExpr (#[true, false, false] : Array Bool))) catch _ => pure false) then
          return s!"{rangeText (← sliceText c 64 (a.getArg! 0)) "267"} is {n}a standard address"
      return s!"{← termText c 64 a'} {if neg then "≠" else "="} {← termText c 64 b}"
    if e.isAppOfArity ``LE.le 4 then
      if let (some v, some 16) := (amountLen? (e.getArg! 3), lit? (e.getArg! 2)) then
        return s!"{← termText c 64 v} {if neg then "fits" else "does not fit"} an amount (range)"
      return s!"{← termText c 64 (e.getArg! 2)} {if neg then ">" else "≤"} {← termText c 64 (e.getArg! 3)}"
    if e.isAppOfArity ``LT.lt 4 then
      if let (some v, some 16) := (amountLen? (e.getArg! 2), lit? (e.getArg! 3)) then
        return s!"{← termText c 64 v} {if neg then "does not fit" else "fits"} an amount (range)"
      return s!"{← termText c 64 (e.getArg! 2)} {if neg then "≥" else "<"} {← termText c 64 (e.getArg! 3)}"
    -- `0 ≤ x ∧ x < 2 ^ k`: the number fits a field
    if e.isAppOfArity ``And 2 then
      let lo := e.getArg! 0
      let hi := e.getArg! 1
      if lo.isAppOfArity ``LE.le 4 && hi.isAppOfArity ``LT.lt 4 && lo.getArg! 3 == hi.getArg! 2 then
        if lit? (lo.getArg! 2) == some (-(2 ^ 256)) && lit? (hi.getArg! 3) == some (2 ^ 256) then
          return s!"{← termText c 64 (hi.getArg! 2)} {if neg then "does not fit" else "fits"} an integer (range)"
        if let (some 0, some m) := (lit? (lo.getArg! 2), lit? (hi.getArg! 3)) then
          return s!"{← termText c 64 (hi.getArg! 2)} {if neg then "does not fit" else "fits"} {numText m} (range)"
    -- its negation as the run has it: `¬(x < 0 ∨ 2 ^ k ≤ x)`
    if e.isAppOfArity ``Or 2 then
      let lo := e.getArg! 0
      let hi := e.getArg! 1
      if lo.isAppOfArity ``LT.lt 4 && hi.isAppOfArity ``LE.le 4 && lit? (lo.getArg! 3) == some 0 &&
          lo.getArg! 2 == hi.getArg! 3 then
        if let some m := lit? (hi.getArg! 2) then
          return s!"{← termText c 64 (hi.getArg! 3)} {if neg then "fits" else "does not fit"} {numText m} (range)"
    if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 then
      let a ← condText c d (e.getArg! 0) neg
      let b ← condText c d (e.getArg! 1) neg
      return if e.isAppOf ``And != neg then s!"{a} and {b}" else s!"({a} or {b})"
    if e.isAppOfArity ``chkSignU 4 then
      return s!"{n}valid signature {← termText c 64 (e.getArg! 3)} of {← termText c 64 (e.getArg! 1)} \
        with the key {← termText c 64 (e.getArg! 2)}"
    if e.isAppOfArity ``Slice.haveRefs 2 || e.isAppOfArity ``Slice.haveBits 2 then
      return s!"{← sliceText c 64 (e.getArg! 0)} has {if neg then "fewer than" else "at least"} \
        {← termText c 64 (e.getArg! 1)} {if e.isAppOf ``Slice.haveBits then "bits" else "references"}"
    if e.isAppOfArity ``isValidStdMsgAddr 1 then
      return s!"{← sliceText c 64 (e.getArg! 0)} is {n}a standard address"
    if e.isAppOfArity ``Builder.canExtendBy 3 || e.isAppOfArity ``Cell.refsDepthOk 1 then
      return s!"{n}a new cell fits"
    return n ++ (← termText c 64 e)

/-- `n ≤ s.cell.bits.size` (enough bits to read), alone or with a comparison of the bits read: what
is read, and how many bits it needs. -/
def needOf (c : Ctx) (e : Expr) : MetaM (Option (String × Nat)) := do
  let e := e.consumeMData
  unless e.isAppOfArity ``LE.le 4 && (e.getArg! 3).isAppOfArity ``Array.size 2 &&
    (e.getArg! 3).appArg!.isAppOfArity ``Cell.bits 1 do return none
  let (vs, n) := linear (e.getArg! 2)
  let mut n := n
  for v in vs do
    if v.isAppOfArity ``Slice.bitPos 1 then continue
    let some k := (← termText c 64 v).toNat? | return none
    n := n + k
  return some (← cellText c 64 (e.getArg! 3).appArg!.appArg!, n)

/-- The hypothesis `ty` of a path as a condition. -/
def condOf (c : Ctx) (ty : Expr) : MetaM Cond := do
  let raw ← plain ty 4000
  -- (`enough bits ∧ the bits are ...`: the second part says it)
  let ty' := ty.consumeMData
  let body? ← do
    let (inner, neg) := if ty'.isAppOfArity ``Not 1 then (ty'.appArg!.consumeMData, true) else (ty', false)
    if inner.isAppOfArity ``And 2 && (inner.getArg! 1).isAppOfArity ``Eq 3 then
      if (← needOf c (inner.getArg! 0)).isSome then pure (some (inner.getArg! 1, neg)) else pure none
    else pure none
  let text ← match body? with
    | some (b, neg) => condText c 64 b neg
    | none => condText c 64 ty false
  let has (n : Name) : Bool := (ty.find? (·.isAppOf n)).isSome
  let hasText (s : String) : Bool := (text.splitOn s).length > 1
  let isEq := !ty'.isAppOfArity ``Not 1 &&
    (ty'.isAppOfArity ``Eq 3 && !(ty'.getArg! 2).isConstOf ``Bool.false || body?.isSome)
  let need ← needOf c ty
  let cls :=
    if (ty.find? fun x => x.isAppOfArity ``Cell.special 1).isSome then "shape"
    else if need.isSome then "size"
    else if has ``chkSignU then "signature"
    else if has ``Builder.canExtendBy || has ``Cell.refsDepthOk then "limit"
    else if (ty.find? fun x => x.isAppOfArity ``LT.lt 4 && (x.getArg! 2).isAppOf ``cellHash).isSome then "limit"
    else if hasText "(range)" then "limit"
    else if hasText "(shape)" then "env"
    else if hasText "size of params" || hasText "size of in_msg" || hasText "params" || hasText "in_msg.size" || hasText "size in_msg" then "env"
    else if hasText "is a standard address" || hasText "is not a standard address" then "size"
    else if hasText "sender" then "sender"
    else if hasText "now" then "time"
    else if has ``Slice.refsRemaining || has ``Slice.bitsRemaining || has ``Slice.haveRefs || hasText "size" then "size"
    else if hasText "body[0:32]" then "op"
    else if hasText "in_msg" || hasText "msg" || hasText "incoming_value" then "message"
    else if hasText "data" then "data"
    else if hasText "body" then "body"
    else if hasText "gv" then "version"
    else "other"
  return { cls, text := if need.isSome then s!"{need.get!.1} has at least {need.get!.2} bits" else text, raw, eq := isEq, need }

/-- An output action. -/
structure Act where
  kind : String
  mode : String := ""
  modeVal : Option Nat := none
  fields : Array (String × String) := #[]
  raw : String := ""

/-- The fields of a message that the contract builds (`int_msg_info$0`: bounce, destination, value, the
rest), read from the fields of its bits as written; else the message as it is. -/
def messageFields (c : Ctx) (msg : Expr) : MetaM (Array (String × String)) := do
  unless msg.isAppOfArity ``Cell.mkOrdinary 2 do return #[("message", ← cellText c 64 msg)]
  let segs := joinAmounts (← segments c 64 (msg.getArg! 0))
  let refs ← refsText c 64 (msg.getArg! 1)
  let all := ", ".intercalate (segs.toList.map (·.text) ++ refs)
  let front := (segs.toList.takeWhile (·.lit.isSome)).flatMap fun s => s.lit.getD []
  let mut rest := segs.toList.dropWhile (·.lit.isSome)
  unless front.take 1 == [false] && front.length ≥ 6 && (front.drop 4).take 2 == [false, false] do
    return #[("message", all)]
  let after := front.drop 6
  let mut dest := ""
  if after.isEmpty then
    if let s :: r := rest then dest := s.text; rest := r
  else if after.take 3 == [true, false, false] then
    match rest with
    | a :: b :: r => if a.len == some 8 && b.len == some 256 then dest := s!"{a.text} {b.text}"; rest := r
    | _ => pure ()
  if dest.isEmpty then return #[("message", all)]
  let mut out := #[("bounce", toString (front[2]?.getD false)), ("destination", dest)]
  -- `Grams`: 4 bits of the length in bytes, the amount
  match rest with
  | s :: r =>
    if let some bs := s.lit then
      if bs.take 4 == [false, false, false, false] then
        out := out.push ("value", "0")
        rest := r
    else if s.text.startsWith "coins " then
      out := out.push ("value", s.num.getD s.text)
      rest := r
  | [] => pure ()
  return out.push ("rest", ", ".intercalate (rest.map (·.text) ++ refs))

/-- The action list `c5`, the first action first; a list it goes on from (`list`) first. -/
def actsOf (c : Ctx) : (depth : Nat) → Expr → MetaM (Array Act)
  | 0, e => return #[{ kind := "list", raw := ← plain e }]
  | d + 1, e => do
    let e := e.consumeMData
    if e.isConstOf ``Cell.empty then return #[]
    let raw ← plain e 4000
    let act (kind : String) (prev : Nat) (mode : Option Nat) (fields : Array (String × String)) : MetaM (Array Act) := do
      let before ← actsOf c d (e.getArg! prev)
      match mode with
      | some i => return before.push { kind, mode := ← termText c 64 (e.getArg! i), modeVal := (lit? (e.getArg! i)).map Int.toNat, fields, raw }
      | none => return before.push { kind, fields, raw }
    if e.isAppOfArity ``OutAction.sendMsg 3 then return ← act "send" 1 (some 0) (← messageFields c (e.getArg! 2))
    if e.isAppOfArity ``OutAction.reserve 3 then
      return ← act "reserve" 2 (some 0) #[("amount", ← termText c 64 (e.getArg! 1))]
    if e.isAppOfArity ``OutAction.reserveExtra 4 then
      return ← act "reserve" 2 (some 0) #[("amount", ← termText c 64 (e.getArg! 1)), ("extra", ← termText c 64 (e.getArg! 3))]
    if e.isAppOfArity ``OutAction.setCode 2 then return ← act "setcode" 0 none #[("code", ← cellText c 64 (e.getArg! 1))]
    if e.isAppOfArity ``OutAction.setLibCode 3 then
      return ← act "setlibcode" 1 (some 0) #[("code", ← cellText c 64 (e.getArg! 2))]
    if e.isAppOfArity ``OutAction.changeLib 3 then
      return ← act "changelib" 1 (some 0) #[("hash", ← termText c 64 (e.getArg! 2))]
    return #[{ kind := "list", fields := #[("from", ← cellText c 64 e)], raw }]

/-- The fields of the data at the start by its bits: `data.seqno` where the term is a field of the
data's description, else `data.field0`, ... by position. -/
def fieldNames (c : Ctx) (bits : Expr) : MetaM (Array (Expr × String × Option Nat)) := do
  let segs ← segments { c with fields := #[] } 64 bits
  return segs.zipIdx.map fun (s, i) =>
    let nm := s.num.getD ""
    let nm := if s.lit.isSome then s.text
      else if nm.startsWith "data." && !nm.contains ' ' && !nm.contains '(' then nm else s!"data.field{i}"
    (s.term, nm, s.len)

/-- How many fields of `a` and of `b` from the front make groups that end at the same bit, as pairs of
their ends; stops at a field whose length is not known. -/
def commonEnds (a b : Array (Option Nat)) : Array (Nat × Nat) := Id.run do
  let ends (x : Array (Option Nat)) : Array Nat := Id.run do
    let mut out := #[]
    let mut n := 0
    for l in x do
      let some k := l | break
      n := n + k
      out := out.push n
    return out
  let ea := ends a
  let eb := ends b
  let mut out := #[]
  for (n, i) in ea.zipIdx do
    if let some j := eb.idxOf? n then out := out.push (i + 1, j + 1)
  return out

/-- The fields `new` next to the fields `old` they are in the place of: groups of both that take the same bits,
from the front and from the back; what is left between, if a length is not known, is one group. -/
def alignFields (old : Array (String × Option Nat)) (new : Array Seg) : Array (String × String × Bool) := Id.run do
  let front := commonEnds (old.map (·.2)) (new.map (·.len))
  let back := (commonEnds (old.map (·.2)).reverse (new.map (·.len)).reverse).map
    fun (i, j) => (old.size - i, new.size - j)
  let (f1, f2) := front.back?.getD (0, 0)
  let cuts := front ++ (back.reverse.filter fun (i, j) => i ≥ f1 && j ≥ f2) ++ #[(old.size, new.size)]
  let mut out := #[]
  let mut a := (0, 0)
  for (i, j) in cuts do
    if i == a.1 && j == a.2 then continue
    let names := ((old.extract a.1 i).map (·.1)).toList
    let texts := ((new.extract a.2 j).map (·.text)).toList
    out := out.push (" ".intercalate names, " ".intercalate texts, names != texts)
    a := (i, j)
  return out

/-- The JSON of a condition. -/
def Cond.json (x : Cond) : Json :=
  Json.mkObj ([("class", toJson x.cls), ("text", toJson x.text), ("raw", toJson x.raw), ("eq", toJson x.eq)] ++
    match x.need with
    | some (b, n) => [("of", toJson b), ("bits", toJson n)]
    | none => [])

/-- The JSON of an action. -/
def Act.json (a : Act) : Json :=
  Json.mkObj [("kind", toJson a.kind), ("mode", toJson a.mode), ("modeValue", toJson a.modeVal),
    ("fields", Json.arr (a.fields.map fun (k, v) => Json.arr #[toJson k, toJson v])), ("raw", toJson a.raw)]

/-- A term with the definitions of the data's description (`d.encode`, `d.bits`) unfolded down to its
bits and references. -/
def unfoldData : (depth : Nat) → Expr → MetaM Expr
  | 0, e => pure e
  | d + 1, e => do
    if e.isAppOfArity ``Cell.mkOrdinary 2 then
      return mkApp2 e.getAppFn (← unfoldData d (e.getArg! 0)) (e.getArg! 1)
    if e.isAppOfArity ``HAppend.hAppend 6 then
      return mkAppN e.getAppFn #[e.getArg! 0, e.getArg! 1, e.getArg! 2, e.getArg! 3, ← unfoldData d (e.getArg! 4), ← unfoldData d (e.getArg! 5)]
    if let .const n _ := e.getAppFn then
      unless [``natToBits, ``twosBits, ``Slice.readBits, ``List.toArray, ``Cell.bits, ``Array.extract, ``Cell.empty].contains n do
        if let some e' ← unfoldDefinition? e then return ← unfoldData d e'.headBeta
    return e

/-- Whether `e` is the variable named `n`. -/
def isInput (e : Expr) (n : Name) : MetaM Bool := do
  unless e.isFVar do return false
  return (← e.fvarId!.getUserName).eraseMacroScopes == n

/-- The words for a variable `f` of the description of the data (`∃ d : Data, data = some d.encode`):
`data`, whose fields are `data.seqno`, ...; a variable that is a field itself (`∃ seqno, ...`), `data.seqno`. -/
def dataVar (f : FVarId) : MetaM String := do
  let ty ← whnfR (← f.getType)
  let env ← getEnv
  let isStruct := match ty.getAppFn with
    | .const n _ => isStructure env n
    | _ => false
  if isStruct then return "data"
  return s!"data.{(← f.getUserName).eraseMacroScopes}"

/-- A path of `run` as JSON: its conditions in their order with the events between them, its outcome.
`dataFn`: of a loop, the data at the start as a function of parameters of the loop, by their names. -/
def pathJson (run : MapRun) (p : MapPath) (dataFn : Option (Array Name × Expr) := none) : MetaM Json := do
  let np := run.params.size
  forallBoundedTelescope p.type (some (np + p.binders.size)) fun fs body => do
    let ps := fs.extract 0 np
    let bs := fs.extract np fs.size
    let mut c : Ctx := {}
    -- the data at the start and its fields
    let setData (c : Ctx) (cell : Expr) : MetaM Ctx := do
      let mut c := { c with data := some cell }
      for f in (collectFVars {} cell).fvarIds do c := { c with names := c.names.insert f (← dataVar f) }
      let cell' ← unfoldData 32 cell
      if cell'.isAppOfArity ``Cell.mkOrdinary 2 then c := { c with fields := ← fieldNames c (cell'.getArg! 0) }
      return c
    let mut data0 : Option Expr := none
    if let some (names, fn) := dataFn then
      let args ← names.mapM fun n => ps.findM? fun x => return (← x.fvarId!.getUserName).eraseMacroScopes == n
      if args.all (·.isSome) then c ← setData c (fn.beta (args.filterMap id))
    for (b, (isC, _)) in bs.zip p.binders do
      unless isC do continue
      let some (_, a, v) := (← inferType b).eq? | continue
      unless a.isFVar && ps.contains a && v.isAppOfArity ``Option.some 2 do continue
      unless (← a.fvarId!.getUserName).eraseMacroScopes == `data do continue
      let cell := v.appArg!
      data0 := some cell
      c ← setData c cell
    let mut trail : Array Json := #[]
    for t in p.trail do
      match t with
      | .inr e => trail := trail.push (Json.mkObj [("event", toJson e.what), ("pos", toJson e.pos)])
      | .inl i =>
        let some b := bs[i]? | continue
        let ty ← instantiateMVars (← inferType b)
        if let some (_, a, v) := ty.eq? then
          if v.isAppOfArity ``Option.some 2 && data0 == some v.appArg! then
            trail := trail.push ({ cls := "shape", text := "the data is as given", raw := ← plain ty 4000 } : Cond).json
            continue
          let names := c.names
          let named := fun f => names.contains f || ps.any (· == mkFVar f)
          if a.isAppOfArity ``Slice.skipStdMessageAddr 1 && v.isAppOf ``Except.ok then
            trail := trail.push ({ cls := "size", text := s!"{rangeText (← sliceText c 64 a.appArg!) "267"} is a standard address", raw := ← plain ty 4000 } : Cond).json
            continue
          if let some (f, other) := (defines? named 8 a v).orElse fun _ => defines? named 8 v a then
            let nm ← if other.isAppOf ``Slice.skipStdMessageAddr || other.isAppOf ``Slice.skipMessageAddr then
                pure s!"(after the address at {← sliceText c 64 (other.getArg! 0)})"
              else if ← isInput other `c7 then pure "params"
              else termText c 64 other
            trail := trail.push ({ cls := "def", text := s!"{(← f.getUserName).eraseMacroScopes} := {nm}", raw := ← plain ty 4000 } : Cond).json
            c := { c with names := c.names.insert f nm }
            continue
        trail := trail.push (← condOf c ty).json
    let outcome ← outcomeJson c body
    let kind := match p.kind with
      | .commit => "commit"
      | .call _ => "loop"
      | .again => "again"
      | .unmapped _ => "unmapped"
      | .fail => "fail"
    return Json.mkObj [("constructor", toJson (if p.ctor.isAnonymous then "" else toString p.ctor)), ("kind", toJson kind),
      ("why", toJson (match p.kind with | .unmapped w => w | _ => "")),
      ("pos", toJson p.pos), ("trail", Json.arr trail), ("outcome", outcome)]
where
  /-- The fields of the bits of the cell `e`, with their lengths. -/
  segsJson (c : Ctx) (e : Expr) : MetaM Json := do
    unless e.isAppOfArity ``Cell.mkOrdinary 2 do return Json.null
    let segs := joinAmounts (← segments c 64 (e.getArg! 0))
    return Json.arr (segs.map fun s => Json.arr #[toJson (s.num.getD s.text), toJson s.len])
  /-- The outcome of a path. -/
  outcomeJson (c : Ctx) (body : Expr) : MetaM Json := forallTelescope body fun es concl => do
    let a := concl.getAppArgs
    let ec := a[a.size - 3]!
    let mut o : List (String × Json) := [("exit", toJson (← termText c 64 ec))]
    match p.kind with
    | .commit =>
      let c4 := a[a.size - 2]!
      let c5 := a[a.size - 1]!
      let mut fields : Array Json := #[]
      let c4' ← unfoldData 32 c4
      if c4'.isAppOfArity ``Cell.mkOrdinary 2 && !c.fields.isEmpty then
        let new ← segments c 64 (c4'.getArg! 0)
        for (n, t, ch) in alignFields (c.fields.map (·.2)) new do
          fields := fields.push (Json.mkObj [("name", toJson n), ("new", toJson t), ("changed", toJson ch)])
      let mut extra := #[]
      for e in es do
        let ty ← inferType e
        if ← isProp ty then extra := extra.push (toJson (← condText c 64 ty false))
      o := o ++ [("extra", Json.arr extra), ("dataUnchanged", toJson (c.data == some c4)),
        ("data", toJson (← cellText { c with data := none } 64 c4')),
        ("dataSegments", ← segsJson { c with data := none } c4'),
        ("dataFields", Json.arr fields), ("dataRaw", toJson (← plain c4 8000)),
        ("actions", Json.arr ((← actsOf c 300 c5).map Act.json)), ("actionsRaw", toJson (← plain c5 8000))]
    | .call _ | .again =>
      -- the loop's node and its arguments, the action list by its actions
      let h ← inferType es[3]!
      let some n := h.getAppFn.constName? | pure ()
      let names := ((run.nodes.find? (·.name == n)).map (·.params)).getD #[]
      let mut args : Array Json := #[]
      for (e, nm) in (h.getAppArgs.extract 0 (h.getAppNumArgs - 3)).zip names do
        let mut arg := [("name", toJson (toString nm)), ("new", toJson (← termText c 64 e))]
        if nm == `acts then
          let l ← actsOf c 300 e
          arg := arg ++ [("actions", Json.arr (l.map Act.json))]
        args := args.push (Json.mkObj arg)
      o := o ++ [("loop", toJson (toString n)), ("args", Json.arr args), ("continues", toJson (← plain h 4000))]
    | _ => pure ()
    return Json.mkObj o

/-- The loops of a map: a node each, its ends (with the nodes after the loop unfolded) as paths whose
outcome is one of the loop's predicate. -/
def loopRuns (run : MapRun) : MetaM (Array (MapNode × Array MapPath)) := do
  let table := run.nodes.foldl (fun t n => t.insert n.name n) ({} : Std.HashMap Name MapNode)
  let mut out := #[]
  for n in run.nodes do
    unless n.loop do continue
    let ends ← IO.mkRef (#[] : Array MapPath)
    forallBoundedTelescope (← getConstInfo n.name).type (some n.nparams) fun ps _ => do
      for l in n.leaves do
        let ty ← instantiateForall l.type ps
        forallBoundedTelescope ty (some (l.nvars + l.nconds)) fun fs body => do
          -- the arguments of the loop on this end: its parameters, the state of its head
          let head ← forallTelescope body fun _ concl => return concl.getAppArgs.extract 0 (n.nparams + n.nidx)
          let acc := l.acc {} fs
          let add (acc : MapAcc) (l : NodeLeaf) (body : Expr) : MetaM Unit := do
            let ty ← instantiateMVars (← mkForallFVars (ps ++ acc.fs) (← pathOutcome n.name head body))
            ends.modify (·.push { kind := l.kind, ctor := l.ctor, type := ty, binders := acc.binders,
                                  trail := acc.trail, via := acc.via, pos := l.pos })
          match ← l.rest? table body with
          | some (c, args) => walkNode table add 1000 c args acc
          | none => add acc l body
    out := out.push (n, ← ends.get)
  return out

/-- A map as JSON. -/
def runJson (run : MapRun) : MetaM Json := do
  let mut paths := #[]
  for p in run.paths do paths := paths.push (← pathJson run p)
  -- the data at the start as a function of the variables that describe it, for the loops
  let mut dataFn : Option (Array Name × Expr) := none
  if let some p := run.paths[0]? then
    dataFn ← forallTelescope p.type fun fs _ => do
      for f in fs do
        let some (_, a, v) := (← inferType f).eq? | continue
        unless v.isAppOfArity ``Option.some 2 do continue
        unless ← isInput a `data do continue
        let xs := (collectFVars {} v.appArg!).fvarIds
        return some (← xs.mapM fun x => return (← x.getUserName).eraseMacroScopes, ← mkLambdaFVars (xs.map mkFVar) v.appArg!)
      return none
  let mut loops := #[]
  for (n, ends) in ← loopRuns run do
    let sub : MapRun := { run with params := n.params.extract 0 n.nparams }
    let mut ps := #[]
    for p in ends do ps := ps.push (← pathJson sub p dataFn)
    loops := loops.push (Json.mkObj [("name", toJson (toString n.name)), ("pos", toJson n.pos),
      ("params", toJson (n.params.map toString)), ("nparams", toJson n.nparams), ("paths", Json.arr ps)])
  let axs ← collectAxioms (run.ns ++ `complete)
  return Json.mkObj [("namespace", toJson (toString run.ns)), ("params", toJson (run.params.map toString)),
    ("inductive", toJson (toString run.path)), ("theorem", toJson (toString (run.ns ++ `complete))),
    ("statement", toJson (← plain (← getConstInfo (run.ns ++ `complete)).type 4000)),
    ("axioms", toJson (axs.map toString)),
    ("nodes", toJson run.nodes.size), ("steps", toJson run.steps), ("reused", toJson run.reused),
    ("milliseconds", toJson run.time), ("flat", toJson run.flat),
    ("paths", Json.arr paths), ("loops", Json.arr loops)]

/-- `#contract_map_json "file"`: the maps of the module and its imports as JSON. -/
elab "#contract_map_json " file:str : command => Elab.Command.liftTermElabM do
  let runs := mapExt.getState (← getEnv)
  let mut out := #[]
  for r in runs do out := out.push (← runJson r)
  IO.FS.writeFile file.getString (Json.mkObj [("maps", Json.arr out)]).pretty
  logInfo m!"{runs.size} maps written to {file.getString}"

end TvmLean.Check.Report
