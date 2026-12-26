import TvmLean.Proofs.Check.Map
import TvmLean.Proofs.Check.MapTx

/-!
# The behaviour map for the report

`contract_map` (TvmLean/Proofs/Check/Map.lean) leaves the map as an inductive predicate and its theorem;
`#contract_map_json "file"` writes it out for `tools/contract-map`, which puts it in words. A path's conditions
and outcome are read off the type of its constructor and written as small trees (JSON arrays, the head a tag), the
Lean term beside each:

* the layouts of the cells the path knows (`c.bits = field ++ ... ++ rest`, found by the reads of the code,
  TvmLean/Proofs/Check/Layout.lean) give the variables their places: `["f", cell, offset, kind, length]` is the field of
  the cell `cell` at the bit `offset`. Cells: `data`, `msg` (the message), `body` (its body, a slice), `data^0` (the
  first reference of the data), `cell1` (one the run loaded without knowing it), ... An offset counts from the start
  of the cell, or, after a field whose length varies, from its end: `96~267` is 267 bits after the end of the field at 96;
* terms: `["n", number]`, `["v", variable]`, `["param", i]` (an entry of `c7[0]`), `["inmsg", i]` (one of `c7[0][17]`),
  `["+", ...]` and the like, `["hash", cell]`, `["c", cell]`, `["cell", fields, references]` (a cell written out, each field
  `[length, term]`), `["slice", cell, offset, reference]`, `["app", function, arguments...]` (anything else);
* conditions: `["=", a, b]`, `["<", a, b]`, `["≤", a, b]`, `["and", ...]`, `["or", ...]`, `["not", c]`, `["sig", hash, signature,
  key]`, `["std", slice]` (a standard address there), `["bits", cell, n]` (at least `n` bits), `["found", instruction, [taken...],
  [left...]]` (what an instruction left on the stack for what it took: the value of a dictionary), ...

The trees are a reading, no proof: the theorem is about the terms.
-/

namespace TvmLean.Check.Report

open Lean Meta
open TvmLean.Layout

/-- What the terms of a path are called: trees by terms, cells by terms. -/
structure Ctx where
  names : Std.HashMap Expr Json := {}
  cells : Std.HashMap Expr String := {}
  /-- The layouts: the cell, its bits as parts, each with its offset. -/
  offsets : Array (String × Lin × String) := #[]
  /-- The bits that are an address as `LDMSGADDR` reads it (`Layout.MsgAddrOk`), in more than one part. -/
  addrs : Array (Array Expr) := #[]
  /-- What the layouts say beside the places: a field that is a literal, two fields that are the same variable. -/
  same : Array Json := #[]
  /-- Fields that are an address written out: the field, its bits as a term, put in words when all is named. -/
  written : Array (Json × Expr) := #[]
  deriving Inhabited

def arr (tag : String) (xs : Array Json) : Json := Json.arr (#[toJson tag] ++ xs)

/-- `e` without casts and the constructors of a stack entry around it. -/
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

/-- A number as JSON: a string, for the numbers a reader of JSON would round. -/
def numJson (n : Int) : Json := if n.natAbs < 2 ^ 53 then toJson n else toJson (toString n)

/-- The entries of a list of literal Booleans. -/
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

def bitString (bs : List Bool) : String := String.mk (bs.map fun b => if b then '1' else '0')

/-- The text Lean prints of a term, on one line, shortened. -/
def plain (e : Expr) (max : Nat := 160) : MetaM String := do
  let s := toString (← ppExpr e)
  let s := " ".intercalate ((s.split Char.isWhitespace).filter (· ≠ ""))
  return if s.length > max then s.take max ++ "…" else s

/-- The parts of a concatenation. -/
def appended (e : Expr) : (depth : Nat := 1000) → Array Expr
  | 0 => #[e]
  | d + 1 =>
    let e := e.consumeMData
    if e.isAppOfArity ``HAppend.hAppend 6 then appended (e.getArg! 4) d ++ appended (e.getArg! 5) d
    else if e.isAppOfArity ``Array.push 3 then appended (e.getArg! 1) d ++ #[e]
    else #[e]

/-- The length of a part of a cell's bits as a linear term: of a variable by the condition of the path that says it
(`sizes`). -/
def partSize (sizes : Std.HashMap Expr Expr) (p : Expr) : MetaM Lin := do
  if let some n := sizes[p]? then return ← linOf n
  if p.isAppOfArity ``Array.push 3 then return { const := 1 }
  if p.isAppOfArity ``List.toArray 2 then
    if let some l := litArray? p then return { const := l.length }
  let (n, _) ← sizeOf p
  linOf n

/-- The length in bytes of the amount `v` (`(natLenBits v + 7) / 8`), if `e` is one: `v`. -/
def amountLen? (e : Expr) : Option Expr := do
  let e := strip e
  guard (e.isAppOfArity ``HDiv.hDiv 6 && lit? (e.getArg! 5) == some 8)
  let a := strip (e.getArg! 4)
  guard (a.isAppOfArity ``HAdd.hAdd 6 && lit? (a.getArg! 5) == some 7)
  let l := strip (a.getArg! 4)
  guard (l.isAppOfArity ``natLenBits 1)
  return strip l.appArg!

/-- Whether the parts `a`, `b` are an amount (`Grams`): 4 bits of its length in bytes, then the bytes. -/
def amount? (a b : Expr) : Option Expr := do
  if b.isAppOfArity ``natToBits 2 then
    -- (the length read as bits: `natToBits v (bitsToNat a * 8)`)
    let m := b.getArg! 1
    if a.isFVar && m.isAppOfArity ``HMul.hMul 6 && lit? (m.getArg! 5) == some 8 then
      let k := m.getArg! 4
      guard (k.isAppOfArity ``bitsToNat 1 && k.appArg! == a)
      return b.getArg! 0
  guard (a.isAppOfArity ``natToBits 2 && lit? (a.getArg! 1) == some 4)
  let n := a.getArg! 0
  if b.isAppOfArity ``natToBits 2 then
    let v := strip (b.getArg! 0)
    if let some v' := amountLen? n then
      guard (v' == v)
      return b.getArg! 0
    let m := b.getArg! 1
    guard (m.isAppOfArity ``HMul.hMul 6 && ((m.getArg! 4 == n && lit? (m.getArg! 5) == some 8) || (m.getArg! 5 == n && lit? (m.getArg! 4) == some 8)))
    return b.getArg! 0
  none

/-- How many parts from the `i`-th on are an address (`Ctx.addrs`): more than one, or none. -/
def Ctx.addrAt? (c : Ctx) (parts : Array Expr) (i : Nat) : Option Nat :=
  (c.addrs.find? fun a => parts.extract i (i + a.size) == a).map (·.size)

/-- The term `v` called `f`; if it has a name, the two are the same. -/
def Ctx.name (c : Ctx) (v : Expr) (f : Json) : Ctx :=
  match c.names[v]? with
  | some f' => if f' == f then c else { c with same := c.same.push (arr "=" #[f', f]) }
  | none => { c with names := c.names.insert v f }

/-- The parts of the bits `e` (`appended`); of `(p ++ q ++ ...).extract 0 n`, those that make the first `n` bits. -/
def bitsParts (e : Expr) : MetaM (Array Expr) := do
  let e := e.consumeMData
  if e.isAppOfArity ``Array.extract 4 && lit? (e.getArg! 2) == some 0 then
    let ps := appended (e.getArg! 1)
    let n ← linOf (e.getArg! 3)
    let mut l : Lin := {}
    for (p, i) in ps.zipIdx do
      l := l.add (← partSize {} p)
      if l.beq n then return ps.extract 0 (i + 1)
  return appended e

/-- The arguments of an application that are written, not found. -/
def explicitArgs (e : Expr) : MetaM (Array Expr) := do
  let info ← getFunInfoNArgs e.getAppFn e.getAppNumArgs
  let mut out := #[]
  for (a, i) in e.getAppArgs.zipIdx do
    if (info.paramInfo[i]?).any (·.binderInfo.isExplicit) then out := out.push a
  return out

/-- An offset as text: the bits after the last part whose length varies, after what is known of it. -/
def offText (base : String) (n : Nat) : String := if base.isEmpty then toString n else s!"{base}~{n}"

/-- The parts of the bits `S` of the cell named `cell` (from the part `skip` on, what is before a slice) with their
offsets: the variables in them named in the context. -/
def layoutOf (c : Ctx) (cell : String) (parts : Array Expr) (sizes : Std.HashMap Expr Expr) (start : Lin) :
    MetaM (Ctx × Array Json) := do
  let mut c := c
  let mut out := #[]
  let mut base := ""
  let mut n := 0
  let mut at_ := start
  let mut i := 0
  for _ in [0:parts.size] do
    let some p := parts[i]? | break
    if bitsLit? p == some [] then
      i := i + 1
      continue
    c := { c with offsets := c.offsets.push (cell, at_, offText base n) }
    let off := offText base n
    let field (kind : String) (len : Json) : Json := arr "f" #[toJson cell, toJson off, toJson kind, len]
    if let some v := (parts[i + 1]?).bind (amount? p) then
      let f := field "coins" Json.null
      c := (c.name (strip v) f).name (if p.isFVar then p else strip (p.getArg! 0)) (arr "len" #[f])
      if (lit? v).isSome then c := { c with same := c.same.push (arr "=" #[f, arr "n" #[numJson ((lit? v).getD 0)]]) }
      out := out.push (Json.arr #[toJson off, toJson "coins", Json.null])
      let sz := (← partSize sizes p).add (← partSize sizes parts[i + 1]!)
      at_ := at_.add sz
      base := off; n := 0; i := i + 2
      continue
    if let some k := c.addrAt? parts i then
      let f := field "addr" Json.null
      let mut sz : Lin := {}
      -- an address the path has made equal to one it computed
      let vs := (parts.extract i (i + k)).filterMap fun q =>
        let v := strip (if q.isAppOfArity ``natToBits 2 then q.getArg! 0 else q)
        if v.isFVar then some v else none
      if vs.all c.names.contains then
        c := { c with written := c.written.push (f, ← (parts.extract (i + 1) (i + k)).foldlM (init := parts[i]!) fun a b => mkAppM ``HAppend.hAppend #[a, b]) }
      for q in parts.extract i (i + k) do
        sz := sz.add (← partSize sizes q)
        -- (its parts: the tag, the rest)
        let v := strip (if q.isAppOfArity ``natToBits 2 then q.getArg! 0 else q)
        if v.isFVar && !c.names.contains v then c := { c with names := c.names.insert v (arr "addrpart" #[f]) }
      out := out.push (Json.arr #[toJson off, toJson "addr", Json.null])
      at_ := at_.add sz
      base := off; n := 0; i := i + k
      continue
    -- `addr_none$00`: an address that is not there (`split_none`)
    if bitsLit? p == some [false, false] then
      let f := field "addr" Json.null
      c := { c with same := c.same.push (arr "=" #[f, arr "none" #[]]) }
      out := out.push (Json.arr #[toJson off, toJson "addr", Json.null])
      at_ := at_.add { const := 2 }
      base := off; n := 0; i := i + 1
      continue
    let sz ← partSize sizes p
    let last := i + 1 == parts.size
    let len : Json := if sz.terms.isEmpty then toJson sz.const else Json.null
    let (kind, v?) : String × Option Expr :=
      if p.isAppOfArity ``natToBits 2 then ("u", some (p.getArg! 0))
      else if p.isAppOfArity ``twosBits 2 then ("i", some (p.getArg! 0))
      else if p.isAppOfArity ``Addr.bits 1 then ("std", some p.appArg!)
      else if p.isAppOfArity ``Field.enc 1 && p.appArg!.isAppOfArity ``Field.dict 1 then ("dict", some p.appArg!.appArg!)
      else if let some bs := bitsLit? p then (s!"={bitString bs}", none)
      else if p.isAppOfArity ``List.toArray 2 then ("bit", (litArray? p).bind (·.head?))
      else if p.isAppOfArity ``Array.push 3 then ("bit", some p.appArg!)
      else if last && !sz.terms.isEmpty then ("rest", none)
      else if !sz.terms.isEmpty then ("addr", none)
      else ("raw", none)
    let f := field kind len
    if let some v := v? then
      if let some k := lit? v then
        c := { c with same := c.same.push (arr "=" #[f, arr "n" #[numJson k]]) }
      else c := (c.name (strip v) f)
      unless c.names.contains p do c := { c with names := c.names.insert p ((c.names[strip v]?).getD f) }
    else if let some bs := bitsLit? p then
      c := { c with same := c.same.push (arr "=" #[field "u" len, arr "lit" #[toJson (bitString bs)]]) }
    else if kind == "rest" then
      unless c.names.contains p do c := { c with names := c.names.insert p f }
    else c := c.name p f
    out := out.push (Json.arr #[toJson off, toJson kind, len])
    at_ := at_.add sz
    if sz.terms.isEmpty then n := n + sz.const else base := off; n := 0
    i := i + 1
  c := { c with offsets := c.offsets.push (cell, at_, offText base n) }
  return (c, out)

/-- The length of a part, if it is a literal. -/
def lenOf (p : Expr) : MetaM (Option Int) := do
  if p.isAppOfArity ``natToBits 2 || p.isAppOfArity ``twosBits 2 then return lit? (p.getArg! 1)
  let (n, _) ← sizeOf p
  return lit? n

/-- The offset `l` in the cell `t` as text: that of a part, or a number of bits after one. -/
def offsetOf? (c : Ctx) (t : String) (l : Lin) : Option String := Id.run do
  let mut best : Option (Nat × String) := none
  for (t', l', o) in c.offsets do
    if t' != t then continue
    let some d := l.sub? l' | continue
    unless d.terms.isEmpty do continue
    if best.all (d.const < ·.1) then
      let parts := o.splitOn "~"
      let last := (parts.getLast!.toNat?.getD 0) + d.const
      best := some (d.const, "~".intercalate (parts.dropLast ++ [toString last]))
  return best.map (·.2)

/-- `Cell.bits x` for a cell the path names: the name. -/
def bitsOfCell? (c : Ctx) (e : Expr) : Option String := do
  guard (e.isAppOfArity ``Cell.bits 1)
  c.cells[strip e.appArg!]?

unsafe def evalInstrUnsafe (e : Expr) : MetaM Instr := evalExpr Instr (mkConst ``Instr) e

/-- The value of the closed instruction `e`. -/
@[implemented_by evalInstrUnsafe] opaque evalInstr (e : Expr) : MetaM Instr

/-- The name of an instruction for the report: `Instr.pretty`, but that of the dictionaries written out. -/
def instrName : Instr → String
  | .dictExt op =>
    let k (intKey unsigned : Bool) : String := if !intKey then "" else if unsigned then "U" else "I"
    match op with
    | .del i u => s!"DICT{k i u}DEL"
    | .mutGet i u r m => s!"DICT{k i u}{match m with | .set => "SET" | .replace => "REPLACE" | .add => "ADD" | .del => "DEL"}GET{if r then "REF" else ""}"
    | .mutGetB i u m => s!"DICT{k i u}{match m with | .set => "SET" | .replace => "REPLACE" | .add => "ADD"}GETB"
    | .getOptRef i u => s!"DICT{k i u}GETOPTREF"
    | .setGetOptRef i u => s!"DICT{k i u}SETGETOPTREF"
    | .subdictGet i u rp => s!"SUBDICT{k i u}{if rp then "RP" else ""}GET"
    | .pfxSet m => s!"PFXDICT{match m with | .set => "SET" | .replace => "REPLACE" | .add => "ADD"}"
    | .pfxDel => "PFXDICTDEL"
    | .pfxGet .getQ => "PFXDICTGETQ"
    | .pfxGet .get => "PFXDICTGET"
    | op => (Instr.dictExt op).pretty
  | i => i.pretty

mutual

/-- A cell as a tree. -/
def cellTree (c : Ctx) : (depth : Nat) → Expr → MetaM Json
  | 0, _ => pure (arr "…" #[])
  | d + 1, e => do
    let e := strip e
    if let some t := c.cells[e]? then return arr "c" #[toJson t]
    if let some t := c.names[e]? then return t
    if e.isConstOf ``Cell.empty then return arr "cell" #[Json.arr #[], Json.arr #[]]
    if e.isAppOfArity ``Slice.toCellRemaining 1 then return ← sliceTree c d e.appArg!
    if e.isAppOfArity ``Cell.mkOrdinary 2 || e.isAppOfArity ``Cell.mk 4 then
      return arr "cell" #[Json.arr (← segs c d (e.getArg! 0)), Json.arr (← refs c d (e.getArg! 1))]
    if e.isAppOfArity ``Slice.prefixCell 2 then
      let a ← sliceTree c d (e.getArg! 0)
      let b ← sliceTree c d (e.getArg! 1)
      return arr "between" #[a, b]
    if e.isAppOfArity ``getElem! 8 && (e.getArg! 6).isAppOfArity ``Cell.refs 1 then
      return arr "ref" #[← cellTree c d (e.getArg! 6).appArg!, ← term c d (e.getArg! 7)]
    -- (a reference of a cell whose references have a name of their own)
    if e.isAppOfArity ``getElem! 8 then
      if let some (.arr #[.str "refs", x]) := c.names[strip (e.getArg! 6)]? then return arr "ref" #[x, ← term c d (e.getArg! 7)]
    if e.isAppOfArity ``Slice.cell 1 then return ← sliceTree c d e.appArg!
    other c d e

/-- The references of a cell as trees. -/
def refs (c : Ctx) : (depth : Nat) → Expr → MetaM (Array Json)
  | 0, _ => pure #[]
  | d + 1, e => do
    let e := e.consumeMData
    if let some l := litArray? e then return ← l.toArray.mapM (cellTree c d)
    if e.isAppOfArity ``Array.push 3 then return (← refs c d (e.getArg! 1)).push (← cellTree c d (e.getArg! 2))
    if e.isAppOfArity ``HAppend.hAppend 6 then return (← refs c d (e.getArg! 4)) ++ (← refs c d (e.getArg! 5))
    if e.isAppOfArity ``Cell.refs 1 then return #[arr "refs" #[← cellTree c d e.appArg!]]
    return #[arr "refs" #[← term c d e]]

/-- Bits written out as fields: `[length, term]` each. -/
def segs (c : Ctx) : (depth : Nat) → Expr → MetaM (Array Json)
  | 0, _ => pure #[]
  | d + 1, e => do
    let parts ← bitsParts e
    let mut out := #[]
    let mut i := 0
    for _ in [0:parts.size] do
      let some p := parts[i]? | break
      if let some v := (parts[i + 1]?).bind (amount? p) then
        out := out.push (Json.arr #[toJson "coins", ← term c d v])
        i := i + 2
        continue
      if let some k := c.addrAt? parts i then
        let q := parts[i]!
        if let some (.arr #[.str "addrpart", f]) := c.names[strip (if q.isAppOfArity ``natToBits 2 then q.getArg! 0 else q)]? then
          out := out.push (Json.arr #[Json.null, f])
          i := i + k
          continue
      out := out ++ (← seg c d p)
      i := i + 1
    return out

/-- One part of bits written out. -/
def seg (c : Ctx) : (depth : Nat) → Expr → MetaM (Array Json)
  | 0, _ => pure #[]
  | d + 1, p => do
    if let some f := c.names[p]? then
      let len ← if p.isFVar then pure ((f.getArrVal? 4).toOption.getD Json.null) else return #[Json.arr #[toJson (← lenOf p), f]]
      return #[Json.arr #[len, f]]
    if let some bs := bitsLit? p then
      return if bs.isEmpty then #[] else #[Json.arr #[toJson bs.length, arr "lit" #[toJson (bitString bs)]]]
    if p.isAppOfArity ``natToBits 2 || p.isAppOfArity ``twosBits 2 then
      let n? := lit? (p.getArg! 1)
      if let (some n, some v) := (n?.map Int.toNat, lit? (p.getArg! 0)) then
        let v := (v % (2 ^ n : Nat)).toNat
        return #[Json.arr #[toJson n, arr "lit" #[toJson (bitString ((List.range n).map fun i => v.testBit (n - 1 - i)))]]]
      let t ← term c d (p.getArg! 0)
      return #[Json.arr #[← term1 c d (p.getArg! 1), if p.isAppOf ``twosBits then arr "signed" #[t] else t]]
    if p.isAppOfArity ``Addr.bits 1 then return #[Json.arr #[toJson 267, ← term c d p.appArg!]]
    if p.isAppOfArity ``Field.enc 1 && p.appArg!.isAppOfArity ``Field.dict 1 then
      return #[Json.arr #[toJson 1, ← term c d p.appArg!.appArg!]]
    if p.isAppOfArity ``List.toArray 2 then
      if let some l := litArray? p then return ← l.toArray.mapM fun b => return Json.arr #[toJson 1, ← term c d b]
    if p.isAppOfArity ``Array.push 3 then return #[Json.arr #[toJson 1, ← term c d p.appArg!]]
    if p.isAppOfArity ``Cell.bits 1 then
      let x := p.appArg!
      if x.isAppOfArity ``Cell.mkOrdinary 2 || x.isAppOfArity ``Cell.mk 4 then return ← segs c d (x.getArg! 0)
      if x.isAppOfArity ``Slice.toCellRemaining 1 then return #[Json.arr #[Json.null, ← sliceTree c d x.appArg!]]
      return #[Json.arr #[Json.null, ← cellTree c d x]]
    -- bits given by a definition (of a description of the data): unfolded
    if let .const n _ := p.getAppFn then
      if (← getConstInfo n) matches .defnInfo _ then
        if let some p' ← unfoldDefinition? p then
          if p'.headBeta.isAppOf ``HAppend.hAppend then return ← segs c d p'.headBeta
    return #[Json.arr #[Json.null, ← term c d p]]

/-- A length: a number, or a tree. -/
def term1 (c : Ctx) : (depth : Nat) → Expr → MetaM Json
  | 0, _ => pure (arr "…" #[])
  | d + 1, e => do
    match lit? e with
    | some n => return numJson n
    | none => term c d e

/-- A slice as a tree: its cell, the offset it is at by the layout of the cell, its reference. -/
def sliceTree (c : Ctx) : (depth : Nat) → Expr → MetaM Json
  | 0, _ => pure (arr "…" #[])
  | d + 1, e => do
    let e := strip e
    if let some t := c.names[e]? then return t
    if e.isAppOfArity ``Slice.ofCell 1 then
      let x := e.appArg!
      -- the bits of an address, alone in a cell
      if x.isAppOfArity ``Cell.mkOrdinary 2 && ((litArray? x.appArg!).map (·.isEmpty)).getD false then
        let s ← segs c d (x.getArg! 0)
        if let #[Json.arr #[_, t]] := s then return t
        return arr "bits-of" s
      if let some t := c.cells[x]? then return arr "slice" #[toJson t, toJson "0", toJson 0]
      return ← cellTree c d x
    if e.isAppOfArity ``Slice.mk 3 then
      let x := strip (e.getArg! 0)
      let r ← linOf (e.getArg! 2)
      let r : Json := toJson r.const
      if let some t := c.cells[x]? then
        let l ← linOf (e.getArg! 1)
        if let some o := offsetOf? c t l then return arr "slice" #[toJson t, toJson o, r]
        return arr "slice" #[toJson t, ← term c d (e.getArg! 1), r]
      return arr "slice" #[← cellTree c d x, ← term1 c d (e.getArg! 1), r]
    other c d e

/-- A term as a tree. -/
def term (c : Ctx) : (depth : Nat) → Expr → MetaM Json
  | 0, _ => pure (arr "…" #[])
  | d + 1, e => do
    let e := strip (← instantiateMVars e)
    if let some n := lit? e then return arr "n" #[numJson n]
    if let some t := c.names[e]? then return t
    if let some t := c.cells[e]? then return arr "c" #[toJson t]
    if e.isFVar then return arr "v" #[toJson (toString (← e.fvarId!.getUserName).eraseMacroScopes)]
    for (n, op) in [(``HSub.hSub, "-"), (``HMul.hMul, "*"), (``HDiv.hDiv, "/"), (``HMod.hMod, "%"), (``HPow.hPow, "^")] do
      if e.isAppOfArity n 6 then return arr op #[← term c d (e.getArg! 4), ← term c d (e.getArg! 5)]
    if e.isAppOfArity ``HAdd.hAdd 6 then
      return arr "+" #[← term c d (e.getArg! 4), ← term c d (e.getArg! 5)]
    -- `(BitVec.ofInt n a &&& BitVec.ofInt n b).toInt`
    if e.isAppOf ``BitVec.toInt then
      let x := e.appArg!
      for (f, op) in [(``HAnd.hAnd, "land"), (``HOr.hOr, "lor"), (``HXor.hXor, "xor")] do
        if x.isAppOfArity f 6 && (x.getArg! 4).isAppOf ``BitVec.ofInt && (x.getArg! 5).isAppOf ``BitVec.ofInt then
          return arr "app" #[toJson op, ← term c d (x.getArg! 4).appArg!, ← term c d (x.getArg! 5).appArg!]
    if e.isAppOfArity ``Neg.neg 3 then return arr "neg" #[← term c d e.appArg!]
    if e.isAppOfArity ``Min.min 4 then return arr "min" #[← term c d (e.getArg! 2), ← term c d (e.getArg! 3)]
    if e.isAppOfArity ``Max.max 4 then return arr "max" #[← term c d (e.getArg! 2), ← term c d (e.getArg! 3)]
    if e.isAppOfArity ``ite 5 then
      return arr "if" #[← cond c d (e.getArg! 1), ← term c d (e.getArg! 3), ← term c d (e.getArg! 4)]
    if e.isAppOfArity ``bitsToNat 1 then
      -- (a number read back from its bits)
      if let #[q] := (← bitsParts e.appArg!) then
        if q.isAppOfArity ``natToBits 2 then return ← term c d (q.getArg! 0)
      let s ← segs c d e.appArg!
      if let #[Json.arr #[_, t]] := s then return t
      return arr "bits-of" s
    if e.isAppOfArity ``Spec.loadIntValue 2 then
      let t ← term c d e.appArg!
      return if (e.getArg! 0).isConstOf ``Bool.true then t else arr "signed" #[t]
    if e.isAppOfArity ``Slice.readBits 2 then
      return arr "read" #[← sliceTree c d (e.getArg! 0), ← term1 c d (e.getArg! 1)]
    -- the bits of a cell between two positions
    if e.isAppOfArity ``Array.extract 4 then
      if let some t := bitsOfCell? c (e.getArg! 1) then
        let a ← linOf (e.getArg! 2)
        if let (some o, some n) := (offsetOf? c t a, (← linOf (e.getArg! 3)).sub? a) then
          if n.terms.isEmpty then return arr "f" #[toJson t, toJson o, toJson "u", toJson n.const]
    if e.isAppOfArity ``cellHash 1 then return arr "hash" #[← cellTree c d e.appArg!]
    if e.isAppOfArity ``Addr.workchain 1 then return arr "workchain" #[← term c d e.appArg!]
    if e.isAppOfArity ``Addr.hash 1 then return arr "account" #[← term c d e.appArg!]
    if e.isAppOfArity ``Array.size 2 then
      let x := e.appArg!
      if x.isAppOfArity ``Cell.bits 1 then return arr "size" #[← cellTree c d x.appArg!]
      if x.isAppOfArity ``Cell.refs 1 then return arr "refcount" #[← cellTree c d x.appArg!]
      return arr "size" #[← term c d x]
    if e.isAppOfArity ``getElem! 8 then
      if (e.getArg! 6).isAppOfArity ``Cell.refs 1 then return ← cellTree c d e
      return arr "at" #[← term c d (e.getArg! 6), ← term c d (e.getArg! 7)]
    if e.isAppOfArity ``Cell.refs 1 then return arr "refs" #[← cellTree c d e.appArg!]
    if e.isAppOfArity ``inMsgValue 2 then return arr "inmsg" #[← term1 c d e.appArg!]
    if e.isAppOfArity ``paramValue 2 then return arr "param" #[← term1 c d e.appArg!]
    if e.isAppOfArity ``Excno.toInt 1 && e.appArg!.isConst then
      if let some v := lit? (← withTransparency .default <| whnf e) then return arr "n" #[numJson v]
    if e.isAppOfArity ``Option.some 2 then return arr "some" #[← term c d e.appArg!]
    if e.isAppOfArity ``Option.none 1 then return arr "none" #[]
    let ty ← try whnfR (← inferType e) catch _ => pure (mkConst ``Nat)
    if ty.isConstOf ``BitString || ty.isAppOfArity ``Array 1 && ty.appArg!.isConstOf ``Bool then
      let s ← if e.isAppOfArity ``HAppend.hAppend 6 || e.isAppOfArity ``List.toArray 2 || e.isAppOfArity ``natToBits 2 ||
          e.isAppOfArity ``twosBits 2 || e.isAppOfArity ``Addr.bits 1 || e.isAppOfArity ``Cell.bits 1 then segs c d e else pure #[]
      if let #[Json.arr #[_, t]] := s then return t
      if s.size > 1 then return arr "bits-of" s
    if ty.isConstOf ``Cell then return ← cellTree c d e
    if ty.isConstOf ``Slice then return ← sliceTree c d e
    other c d e

/-- Anything else: the function by its name, its arguments as trees. -/
def other (c : Ctx) : (depth : Nat) → Expr → MetaM Json
  | 0, _ => pure (arr "…" #[])
  | d + 1, e => do
    let e := e.consumeMData
    if e.isFVar then return arr "v" #[toJson (toString (← e.fvarId!.getUserName).eraseMacroScopes)]
    if e.isLambda || e.isForall || e.isLit || e.isSort then return arr "lean" #[toJson (← plain e)]
    let .const n _ := e.getAppFn | return arr "lean" #[toJson (← plain e)]
    -- a field of the data's description (`d.seqno`)
    if let some info ← getProjectionFnInfo? n then
      if e.getAppNumArgs == info.numParams + 1 && e.appArg!.isFVar && !info.fromClass then
        return arr "v" #[toJson s!"{(← e.appArg!.fvarId!.getUserName).eraseMacroScopes}.{n.getString!}"]
    let args ← (← explicitArgs e).mapM (term c d)
    return arr "app" (#[toJson n.getString!] ++ args)

/-- A condition as a tree. -/
def cond (c : Ctx) : (depth : Nat) → Expr → MetaM Json
  | 0, _ => pure (arr "…" #[])
  | d + 1, e => do
    let e := (← instantiateMVars e).consumeMData
    if e.isAppOfArity ``Not 1 then return arr "not" #[← cond c d e.appArg!]
    if e.isAppOfArity ``And 2 then return arr "and" #[← cond c d (e.getArg! 0), ← cond c d (e.getArg! 1)]
    if e.isAppOfArity ``Or 2 then return arr "or" #[← cond c d (e.getArg! 0), ← cond c d (e.getArg! 1)]
    if e.isAppOfArity ``Decidable.decide 2 then return ← cond c d (e.getArg! 0)
    if e.isAppOfArity ``Eq 3 || e.isAppOfArity ``BEq.beq 4 then
      let a := strip e.appFn!.appArg!
      let b := e.appArg!
      if b.isConstOf ``Bool.true then return ← cond c d a
      if b.isConstOf ``Bool.false then return arr "not" #[← cond c d a]
      if a.isAppOfArity ``Slice.skipStdMessageAddr 1 || a.isAppOfArity ``Slice.skipMessageAddr 2 then
        let t := arr (if a.isAppOfArity ``Slice.skipStdMessageAddr 1 then "std" else "anyaddr") #[← sliceTree c d (a.getArg! 0)]
        if b.isAppOf ``Except.ok then return t
        if b.isAppOf ``Except.error then return arr "not" #[t]
      if a.isAppOfArity ``Array.size 2 && lit? b == some 0 then
        if let some (.arr #[.str "f", t, o, .str "rest", _]) := c.names[a.appArg!]? then
          return arr "nobits" #[arr "slice" #[t, o, toJson (0 : Nat)]]
        if a.appArg!.isAppOfArity ``Cell.refs 1 then return arr "norefs" #[← cellTree c d a.appArg!.appArg!]
      if a.isAppOfArity ``Slice.bitsRemaining 1 && lit? b == some 0 then return arr "nobits" #[← sliceTree c d a.appArg!]
      if a.isAppOfArity ``Slice.refsRemaining 1 && lit? b == some 0 then return arr "norefs" #[← sliceTree c d a.appArg!]
      return arr "=" #[← term c d a, ← term c d b]
    if e.isAppOfArity ``Ne 3 then return arr "not" #[arr "=" #[← term c d (e.getArg! 1), ← term c d (e.getArg! 2)]]
    if e.isAppOfArity ``LE.le 4 then
      if let (some v, some 16) := (amountLen? (e.getArg! 3), lit? (e.getArg! 2)) then
        return arr "not" #[arr "fits" #[← term c d v, toJson "coins"]]
      -- `position ≤ size of the bits`: so many bits there
      let r := e.getArg! 3
      if r.isAppOfArity ``Array.size 2 then
        if let some t := bitsOfCell? c r.appArg! then
          if let some o := offsetOf? c t (← linOf (e.getArg! 2)) then return arr "reach" #[toJson t, toJson o]
        if let some (.arr #[.str "f", .str t, .str o, .str "rest", _]) := c.names[r.appArg!]? then
          let l ← linOf (e.getArg! 2)
          if l.terms.isEmpty then
            let parts := o.splitOn "~"
            return arr "reach" #[toJson t, toJson ("~".intercalate (parts.dropLast ++ [toString ((parts.getLast!.toNat?.getD 0) + l.const)]))]
          return arr "reach" #[toJson t, toJson o, ← term c d (e.getArg! 2)]
      return arr "≤" #[← term c d (e.getArg! 2), ← term c d (e.getArg! 3)]
    if e.isAppOfArity ``LT.lt 4 then
      if let (some v, some 16) := (amountLen? (e.getArg! 2), lit? (e.getArg! 3)) then
        return arr "fits" #[← term c d v, toJson "coins"]
      return arr "<" #[← term c d (e.getArg! 2), ← term c d (e.getArg! 3)]
    if e.isAppOfArity ``GE.ge 4 then return arr "≤" #[← term c d (e.getArg! 3), ← term c d (e.getArg! 2)]
    if e.isAppOfArity ``GT.gt 4 then return arr "<" #[← term c d (e.getArg! 3), ← term c d (e.getArg! 2)]
    if e.isAppOfArity ``chkSignU 4 then
      return arr "sig" #[← term c d (e.getArg! 1), ← term c d (e.getArg! 3), ← term c d (e.getArg! 2)]
    if e.isAppOfArity ``Cell.special 1 then return arr "special" #[← cellTree c d e.appArg!]
    if [``inMsgOk, ``inMsgRange, ``paramOk, ``paramRange].any (e.isAppOfArity · 2) then return arr "c7" #[← term1 c d e.appArg!]
    if e.isAppOfArity ``Slice.haveBits 2 then return arr "havebits" #[← sliceTree c d (e.getArg! 0), ← term c d (e.getArg! 1)]
    if e.isAppOfArity ``Slice.haveRefs 2 then return arr "haverefs" #[← sliceTree c d (e.getArg! 0), ← term c d (e.getArg! 1)]
    if e.isAppOfArity ``isValidStdMsgAddr 1 then return arr "std" #[← term c d (e.getArg! 0)]
    if e.isAppOfArity ``Builder.canExtendBy 3 || e.isAppOfArity ``Cell.refsDepthOk 1 then return arr "room" #[]
    -- what an instruction made of entries of the stack (a value of a dictionary)
    if e.isAppOfArity ``Framed.Found 3 then
      let entries (l : Expr) : MetaM Json := do
        let some (_, es) := l.listLit? | return Json.arr #[]
        return Json.arr (← es.toArray.mapM fun v => do if v.isConst then pure (arr "null" #[]) else term c d v)
      return arr "found" #[toJson (instrName (← evalInstr (e.getArg! 0))), ← entries (e.getArg! 1), ← entries (e.getArg! 2)]
    if e.isAppOfArity ``MsgAddrOk 2 then return arr "anyaddr" #[← term c d (e.getArg! 1)]
    if e.isAppOfArity ``Addr.Ok 1 then return arr "width" #[]
    if e.isConstOf ``True then return arr "true" #[]
    if e.isConstOf ``False then return arr "false" #[]
    -- `∀ x, a = C x → False`: what `a` is not
    if let some (a, w) := notA? e then return arr "nota" #[← term c d a, toJson w]
    if e.isForall || e.isLambda then return arr "lean" #[toJson (← plain e)]
    if e.isFVar || e.getAppFn.isFVar then return ← term c d e
    other c d e
where
  notA? : Expr → Option (Expr × String)
    | .forallE _ t (.const ``False _) _ => do
      let (_, a, v) ← t.eq?
      guard !a.hasLooseBVars
      let v := if v.isAppOfArity ``Value.int 1 then v.appArg! else v
      let w ← match v.getAppFn with
        | .const ``Value.int _ | .const ``IntVal.num _ => some "integer"
        | .const ``IntVal.nan _ => some "nan"
        | .const ``Value.tuple _ => some "tuple"
        | .const ``Value.slice _ => some "slice"
        | .const ``Value.cell _ => some "cell"
        | .const ``Value.builder _ => some "builder"
        | .const ``Value.null _ => some "null"
        | .bvar _ => some "integer"
        | _ => none
      return (a, w)
    | .forallE _ _ b _ => notA? b
    | _ => none

end

/-- The action list `c5`, the first action first; a list it goes on from first. -/
def actions (c : Ctx) : (depth : Nat) → Expr → MetaM (Array Json)
  | 0, e => return #[Json.mkObj [("kind", toJson "list"), ("raw", toJson (← plain e))]]
  | d + 1, e => do
    let e := e.consumeMData
    if e.isConstOf ``Cell.empty then return #[]
    let raw ← plain e 4000
    let act (kind : String) (prev : Nat) (fields : List (String × Json)) : MetaM (Array Json) := do
      return (← actions c d (e.getArg! prev)).push (Json.mkObj ([("kind", toJson kind), ("raw", toJson raw)] ++ fields))
    if e.isAppOfArity ``OutAction.sendMsg 3 then
      return ← act "send" 1 [("mode", ← term c 64 (e.getArg! 0)), ("message", ← cellTree c 64 (e.getArg! 2))]
    if e.isAppOfArity ``OutAction.reserve 3 then
      return ← act "reserve" 2 [("mode", ← term c 64 (e.getArg! 0)), ("amount", ← term c 64 (e.getArg! 1))]
    if e.isAppOfArity ``OutAction.reserveExtra 4 then
      return ← act "reserve" 2 [("mode", ← term c 64 (e.getArg! 0)), ("amount", ← term c 64 (e.getArg! 1)), ("extra", ← term c 64 (e.getArg! 3))]
    if e.isAppOfArity ``OutAction.setCode 2 then return ← act "setcode" 0 [("code", ← cellTree c 64 (e.getArg! 1))]
    if e.isAppOfArity ``OutAction.setLibCode 3 then
      return ← act "setlibcode" 1 [("mode", ← term c 64 (e.getArg! 0)), ("code", ← cellTree c 64 (e.getArg! 2))]
    if e.isAppOfArity ``OutAction.changeLib 3 then
      return ← act "changelib" 1 [("mode", ← term c 64 (e.getArg! 0)), ("library", ← term c 64 (e.getArg! 2))]
    return #[Json.mkObj [("kind", toJson "list"), ("from", ← term c 64 e), ("raw", toJson raw)]]

/-! ## The layouts of a path -/

/-- What a path says, its equations of variables used up: its conditions (`none`: used up), its layouts. -/
structure View where
  ctx : Ctx
  conds : Array (Option Expr)
  body : Expr
  layouts : Array Json
  deriving Inhabited

/-- The names of the parts of the cell `x`, `name` of its own, by the conditions `tys` that say its bits and its references
(`c.bits = ...`, each view of it), and of its references that are cells the path knows. -/
def nameCell (tys : Array Expr) (sizes : Std.HashMap Expr Expr) : (depth : Nat) → (x : Expr) → (name : String) → (skip : Nat) →
    (c : Ctx) → (out : Array Json) → MetaM (Ctx × Array Json)
  | 0, _, _, _, c, out => return (c, out)
  | d + 1, x, name, skip, c, out => do
    let mut c := { c with cells := c.cells.insert x name }
    let mut out := out
    let rhs (f : Name) : Array Expr := tys.filterMap fun ty => match ty.eq? with
      | some (_, l, r) => if l.isAppOfArity f 1 && l.appArg! == x then some r else none
      | none => none
    for S in rhs ``Cell.bits do
      let mut parts := appended S
      let mut start : Lin := {}
      if skip > 0 then
        for p in parts.extract 0 skip do start := start.add (← partSize sizes p)
        parts := parts.extract skip parts.size
      let (c', l) ← layoutOf c name parts sizes start
      c := c'
      out := out.push (Json.mkObj [("cell", toJson name), ("fields", Json.arr l)])
    for R in rhs ``Cell.refs do
      let mut i := 0
      for p in appended R do
        if let some l := litArray? p then
          for r in l do
            if !c.cells.contains r then
              let (c', out') ← nameCell tys sizes d r s!"{name}^{i}" 0 c out
              c := c'; out := out'
            i := i + 1
        else if p.isAppOfArity ``Field.refs 1 && p.appArg!.isAppOfArity ``Field.dict 1 then i := i + 1
    return (c, out)

/-- Whether `ty` is the equation `x = t` of one of the variables `xs` that `t` does not mention. -/
def eqOf? (xs : Array Expr) (ty : Expr) : Option (Expr × Expr) := do
  let (_, a, b) ← ty.eq?
  if a.isFVar && xs.contains a && !b.containsFVar a.fvarId! then return (a, b)
  if b.isFVar && xs.contains b && !a.containsFVar b.fvarId! then return (b, a)
  none

/-- The conditions `tys` and the outcome `body` of a path over the variables `xs` read (see `View`). `inputs`: the
parameters of the map, by their names; `known`: what they are called already (the parameters of a loop). -/
def viewPath (inputs xs : Array Expr) (tys : Array Expr) (body : Expr) (known : Ctx := {}) : MetaM View := do
  let mut conds : Array (Option Expr) := tys.map some
  let mut body := body
  let mut c : Ctx := known
  let nameOf (x : Expr) : MetaM String := return toString (← x.fvarId!.getUserName).eraseMacroScopes
  -- the equations of variables used: each variable replaced by its term everywhere
  let mut data? : Option Expr := none
  let mut slices : Array (String × Expr) := #[]
  for _ in [0:conds.size + 1] do
    let mut found : Option (Nat × Expr × Expr) := none
    for (t?, i) in conds.zipIdx do
      let some ty := t? | continue
      let ty := ty.consumeMData
      -- (an input stays as it is where it is compared; what it is made of is noted)
      if let some (x, t) := eqOf? (inputs ++ xs) ty then
        -- (`now = 5`, `bounced = true`: a condition on an input, not what a variable is)
        if inputs.contains x && !((t.isAppOfArity ``Option.some 2 && (← nameOf x) == "data") || t.isAppOfArity ``Slice.mk 3 ||
            (t.isFVar && xs.contains t)) then
          continue
        found := some (i, x, t)
        break
    let some (i, x, t) := found | break
    if inputs.contains x then
      let n ← nameOf x
      if n == "data" && t.isAppOfArity ``Option.some 2 then data? := some t.appArg!
      else if t.isAppOfArity ``Slice.mk 3 then slices := slices.push (n, t)
      else if t.isFVar && xs.contains t then
        -- the input's name for the variable
        body := body.replaceFVar t x
        conds := (conds.set! i none).map (·.map (·.replaceFVar t x))
        data? := data?.map (·.replaceFVar t x)
        slices := slices.map fun (n, s) => (n, s.replaceFVar t x)
        continue
    conds := (conds.set! i none).map (·.map (·.replaceFVar x t))
    body := body.replaceFVar x t
    data? := data?.map (·.replaceFVar x t)
    slices := slices.map fun (n, s) => (n, s.replaceFVar x t)
  let tys := conds.filterMap id
  let mut sizes : Std.HashMap Expr Expr := {}
  for ty in tys do
    if let some (_, a, b) := ty.eq? then
      if a.isAppOfArity ``Array.size 2 && a.appArg!.isFVar then sizes := sizes.insert a.appArg! b
  for ty in tys do
    if ty.isAppOfArity ``MsgAddrOk 2 then
      let ps := appended ty.appArg!
      if ps.size > 1 then c := { c with addrs := c.addrs.push ps }
  -- the cells, those of the inputs first
  let mut out := #[]
  if let some d := data? then
    let d := d.consumeMData
    if d.isFVar then
      let r ← nameCell tys sizes 32 d "data" 0 c out
      c := r.1; out := r.2
    else c := { c with cells := c.cells.insert d "data" }
  for x in inputs do
    let n ← nameOf x
    if c.names.contains x || c.cells.contains x then continue
    if (← inferType x).isConstOf ``Cell then
      let r ← nameCell tys sizes 32 x n 0 c out
      c := r.1; out := r.2
  for (n, s) in slices do
    let cell := s.getArg! 0
    -- what is before the slice: the parts up to its position
    let r ← nameCell tys sizes 32 cell n 1 c out
    c := r.1; out := r.2
    c := { c with names := c.names.insert s (arr "slice" #[toJson n, toJson "0", toJson 0]) }
    -- (its references count from its first one)
    let r := s.getArg! 2
    if r.isFVar && !c.names.contains r then c := { c with names := c.names.insert r (arr "n" #[toJson (0 : Nat)]) }
  for x in inputs do
    let n ← nameOf x
    if c.names.contains x then continue
    if (← inferType x).isConstOf ``Slice then
      let cell := mkApp (mkConst ``Slice.cell) x
      c := { c with names := c.names.insert x (arr "slice" #[toJson n, toJson "0", toJson (0 : Nat)])
                    cells := c.cells.insert cell n
                    offsets := c.offsets.push (n, { terms := #[(mkApp (mkConst ``Slice.bitPos) x, 1)] }, "0") }
  -- the references of a slice the run took one by one (`check_map_ref`; the variable of each is replaced by what it is), those of
  -- such a reference after it
  for _ in [0:8] do
    let mut more := false
    for ty in tys do
      let some (_, l, _) := ty.eq? | continue
      unless l.isAppOfArity ``Cell.bits 1 do continue
      let x := l.appArg!
      unless x.isAppOfArity ``getElem! 8 && (x.getArg! 6).isAppOfArity ``Cell.refs 1 && !c.cells.contains x do continue
      let some n := c.cells[(x.getArg! 6).appArg!]? | continue
      -- (counted from the first one of the slice)
      let i ← linOf (x.getArg! 7)
      if i.terms.all fun (e, _) => (c.names[e]?).any (· == arr "n" #[toJson (0 : Nat)]) || e.isAppOfArity ``Slice.refPos 1 then
        let p ← nameCell tys sizes 32 x s!"{n}^{i.const}" 0 c out
        c := p.1; out := p.2
        more := true
    unless more do break
  let mut k := 0
  for ty in tys do
    let some (_, l, _) := ty.eq? | continue
    unless (l.isAppOfArity ``Cell.bits 1 || l.isAppOfArity ``Cell.refs 1) && l.appArg!.isFVar do continue
    let x := l.appArg!
    if c.cells.contains x then continue
    k := k + 1
    let r ← nameCell tys sizes 32 x s!"cell{k}" 0 c out
    c := r.1; out := r.2
  -- what the layouts say is no condition any more
  let left := conds.map fun t? => t?.bind fun ty => match ty.eq? with
    | some (_, l, r) =>
      if l == r || l.isAppOfArity ``Cell.bits 1 || l.isAppOfArity ``Cell.refs 1 || (l.isAppOfArity ``Array.size 2 && l.appArg!.isFVar) then none
      else some ty
    | none => some ty
  return { ctx := c, conds := left, body, layouts := out }

/-- The slice that `a` parses as an address (`REWRITESTDADDR`, `REWRITEVARADDR`: `Slice.parseMessageAddr`, then the workchain and the
account): `a = .ok (workchain, account)`. -/
def parsedAddr? (a : Expr) : Option Expr := do
  guard (a.isAppOf ``bind || a.isAppOf ``Except.bind)
  let f ← a.find? (·.isAppOfArity ``Slice.parseMessageAddr 2)
  guard (a.find? fun x => x.isConstOf ``rewriteMessageAddr256 || x.isConstOf ``rewriteMessageAddr).isSome
  guard !f.hasLooseBVars
  return f.getArg! 0

/-- The variable that an equation `a = b` names: `b` a variable under constructors (`Value.int (IntVal.num x)`), with the
other side. -/
def defines? (c : Ctx) : (depth : Nat) → (a b : Expr) → Option (Expr × Expr)
  | 0, _, _ => none
  | d + 1, a, b =>
    let a := a.consumeMData
    let b := b.consumeMData
    if b.isFVar then (if c.names.contains b || c.cells.contains b then none else some (b, a))
    else if [``Value.int, ``IntVal.num, ``Value.tuple, ``Value.cell, ``Value.slice, ``Value.builder].any
        (b.isAppOfArity · 1) then
      defines? c d (if a.getAppFn == b.getAppFn && a.getAppNumArgs == 1 then a.appArg! else a) b.appArg!
    else if b.isAppOfArity ``Except.ok 3 || b.isAppOfArity ``Option.some 2 then defines? c d a b.appArg!
    else none

/-- `v[i]` of the parameters of `c7` and of its tuple of the message as `["param", i]`, `["inmsg", i]`. -/
def nameParams : (depth : Nat) → (j : Json) → Json
  | 0, j => j
  | d + 1, .arr xs =>
    let xs := xs.map (nameParams d)
    match xs with
    | #[.str "at", .arr #[.str "params"], .arr #[.str "n", i]] =>
      if i == toJson (17 : Nat) then .arr #[.str "inmsgs"] else .arr #[.str "param", i]
    | #[.str "at", .arr #[.str "inmsgs"], .arr #[.str "n", i]] => .arr #[.str "inmsg", i]
    | _ => .arr xs
  | d + 1, .obj kvs => .obj (kvs.foldl (fun m k v => m.insert k (nameParams d v)) ∅)
  | _, j => j

/-- What the trees call the fields of the environment that are inputs of a map (`tools/contract-map`): the sender as the field
of the message it is, the entries of `c7[0]` as such. The other fields of the header are named by the layout of the message. -/
def envNames : List (Name × Json) :=
  [(`src, arr "f" #[toJson "msg", toJson "4", toJson "addr", Json.null]), (`bounced, arr "isbounced" #[]), (`bounce, arr "inmsg" #[toJson (0 : Nat)]),
   (`value, arr "v" #[toJson "val"]), (`balance, arr "v" #[toJson "bal"]), (`now, arr "param" #[toJson (3 : Nat)]),
   (`blockLt, arr "param" #[toJson (4 : Nat)]), (`lt, arr "param" #[toJson (5 : Nat)]), (`myAddr, arr "param" #[toJson (8 : Nat)]),
   (`myAddrExact, arr "param" #[toJson (8 : Nat)]), (`configRoot, arr "param" #[toJson (9 : Nat)]), (`storageFees, arr "param" #[toJson (12 : Nat)]),
   (`prevBlocks, arr "param" #[toJson (13 : Nat)]), (`duePayment, arr "param" #[toJson (15 : Nat)]), (`params, arr "params" #[])]

/-- A path of `run` as JSON. `known`: what the arguments of its predicate are called (of a loop, where it is
entered). -/
def pathJson (run : MapRun) (p : MapPath) (known : Array (Option Json) := #[]) : MetaM Json := do
  let np := run.params.size
  forallBoundedTelescope p.type (some (np + p.binders.size)) fun fs body0 => do
    let ps := fs.extract 0 np
    let bs := fs.extract np fs.size
    let mut c0 : Ctx := {}
    let nq := ((← forallTelescope body0 fun _ concl => return concl.getAppFn.constName?).bind fun n =>
      (run.nodes.find? (·.name == n)).map (·.nloops)).getD 0
    let head ← forallTelescope body0 fun _ concl => return concl.getAppArgs.extract nq concl.getAppNumArgs
    for (x, j?) in head.zip known do
      if let some j := j? then
        if x.isFVar && !c0.names.contains x then c0 := { c0 with names := c0.names.insert x j }
    for x in ps do
      if let some (_, j) := envNames.find? (·.1 == (← x.fvarId!.getUserName).eraseMacroScopes) then
        c0 := { c0 with names := c0.names.insert x j }
    let isC (i : Nat) : Bool := (p.binders[i]?).any (·.1)
    let cs := (Array.range bs.size).filter isC
    let xs := ((Array.range bs.size).filter fun i => !isC i).map (bs[·]!)
    let tys ← cs.mapM fun i => do instantiateMVars (← inferType bs[i]!)
    let v ← viewPath ps xs tys body0 c0
    let mut c := v.ctx
    let mut trail : Array Json := #[]
    for t in p.trail do
      match t with
      | .inr e => trail := trail.push (Json.mkObj [("event", toJson e.what), ("pos", toJson e.pos)])
      | .inl i =>
        let some k := cs.idxOf? i | continue
        let some ty := (v.conds[k]?).join | continue
        let raw ← plain ty 4000
        if let some (_, a, b) := ty.eq? then
          -- the address the fast step of `REWRITESTDADDR` read, or none
          if a.isAppOfArity ``Slice.stdAddr 2 then
            let sT ← sliceTree c 64 (a.getArg! 0)
            if b.isAppOfArity ``Option.some 2 && b.appArg!.isAppOfArity ``Prod.mk 4 then
              for (v, w) in [(strip (b.appArg!.getArg! 2), "workchain"), (strip (b.appArg!.getArg! 3), "account")] do
                let t := arr w #[sT]
                if v.isFVar && !c.names.contains v then
                  c := { c with names := c.names.insert v t }
                  trail := trail.push (Json.mkObj [("def", t), ("raw", toJson raw)])
                else trail := trail.push (Json.mkObj [("cond", arr "=" #[t, ← term c 64 v]), ("raw", toJson raw)])
            else trail := trail.push (Json.mkObj [("cond", arr "not" #[arr "std" #[sT]]), ("raw", toJson raw)])
            continue
          if let some s := parsedAddr? a then
            let sT ← sliceTree c 64 s
            if b.isAppOfArity ``Except.ok 3 && b.appArg!.isAppOfArity ``Prod.mk 4 then
              for (v, w) in [(strip (b.appArg!.getArg! 2), "workchain"), (strip (b.appArg!.getArg! 3), "account")] do
                let t := arr w #[sT]
                if v.isFVar && !c.names.contains v then
                  c := { c with names := c.names.insert v t }
                  trail := trail.push (Json.mkObj [("def", t), ("raw", toJson raw)])
                else trail := trail.push (Json.mkObj [("cond", arr "=" #[t, ← term c 64 v]), ("raw", toJson raw)])
            else trail := trail.push (Json.mkObj [("cond", arr "not" #[arr "std" #[sT]]), ("raw", toJson raw)])
            continue
          if let some (x, t) := (defines? c 8 a b).orElse fun _ => defines? c 8 b a then
            -- a variable that stands for an entry of a tuple and the like
            let isC7 := (← plain t) == "c7"
            let nm ← if isC7 then pure (arr "params" #[]) else pure (nameParams 200 (← term c 64 t))
            c := { c with names := c.names.insert x nm }
            trail := trail.push (Json.mkObj [("def", nm), ("raw", toJson raw)])
            continue
        -- the parts of an address that `REWRITESTDADDR`, `REWRITEVARADDR` read: names of what they are
        if ty.isAppOfArity ``Framed.Found 3 then
          if (instrName (← evalInstr (ty.getArg! 0))).startsWith "REWRITE" then
            if let (some (_, [s]), some (_, wc :: a :: _)) := ((ty.getArg! 1).listLit?, (ty.getArg! 2).listLit?) then
              let sT ← sliceTree c 64 s
              for (v, w) in [(strip wc, "workchain"), (strip a, "account")] do
                if v.isFVar && !c.names.contains v then
                  c := { c with names := c.names.insert v (arr w #[sT]) }
                  trail := trail.push (Json.mkObj [("def", arr w #[sT]), ("raw", toJson raw)])
              continue
        trail := trail.push (Json.mkObj [("cond", ← cond c 64 ty), ("raw", toJson raw)])
    for (f, e) in c.written do c := { c with same := c.same.push (arr "=" #[f, ← term { c with addrs := #[] } 64 e]) }
    trail := (c.same.map fun s => Json.mkObj [("cond", s), ("raw", toJson "the layouts of the cells")]) ++ trail
    let kind := match p.kind with
      | .commit => "commit"
      | .call _ => "loop"
      | .again => "again"
      | .outer => "outer"
      | .unmapped _ => "unmapped"
      | .fail => "fail"
    let outcome ← outcomeJson c v.body
    return nameParams 200 <| Json.mkObj [("constructor", toJson (if p.ctor.isAnonymous then "" else toString p.ctor)), ("kind", toJson kind),
      ("why", toJson (match p.kind with | .unmapped w => w | _ => "")),
      ("pos", toJson p.pos), ("trail", Json.arr trail), ("layouts", Json.arr v.layouts), ("outcome", outcome)]
where
  /-- The outcome of a path. -/
  outcomeJson (c : Ctx) (body : Expr) : MetaM Json := forallTelescope body fun es concl => do
    let a := concl.getAppArgs
    let ec := a[a.size - 3]!
    let mut o : List (String × Json) := [("exit", ← term c 64 ec)]
    match p.kind with
    | .commit =>
      let c4 := a[a.size - 2]!
      let c5 := a[a.size - 1]!
      let mut extra := #[]
      for e in es do
        let ty ← inferType e
        if ← isProp ty then extra := extra.push (← cond c 64 ty)
      o := o ++ [("extra", Json.arr extra), ("data", ← cellTree c 64 c4), ("dataRaw", toJson (← plain c4 8000)),
        ("actions", Json.arr (← actions c 300 c5)), ("actionsRaw", toJson (← plain c5 8000))]
    | .call _ | .again | .outer =>
      -- the loop's node and its arguments, the action list by its actions
      let h := (← inferType es[3]!).headBeta
      let some n := h.getAppFn.constName? | pure ()
      let some node := run.nodes.find? (·.name == n) | pure ()
      let mut args : Array Json := #[]
      for (e, nm) in (h.getAppArgs.extract node.nloops (h.getAppNumArgs - 3)).zip node.params do
        let mut arg := [("name", toJson (toString nm)), ("new", ← term c 64 e)]
        if nm == `acts then arg := arg ++ [("actions", Json.arr (← actions c 300 e))]
        args := args.push (Json.mkObj arg)
      o := o ++ [("loop", toJson (toString n)), ("args", Json.arr args), ("continues", toJson (← plain h 4000))]
    | _ => pure ()
    return Json.mkObj o

/-- The loops of a map: a node each, its ends (with the nodes after the loop and in it unfolded) as paths whose
outcome is one of the loop's predicate. A loop in a loop has its predicate as a parameter: it is taken where the
loop around goes on in it. -/
def loopRuns (run : MapRun) : MetaM (Array (MapNode × Array MapPath)) := do
  let table := run.nodes.foldl (fun t n => t.insert n.name n) ({} : Std.HashMap Name MapNode)
  let out ← IO.mkRef (#[] : Array (MapNode × Array MapPath))
  -- the loops to go through, with the predicates of those around
  let todo ← IO.mkRef ((run.nodes.reverse.filter fun n => n.loop && n.nloops == 0).toList.map fun n => (n, (#[] : Array Expr)))
  let done ← IO.mkRef ({} : Std.HashSet Name)
  for _ in [0:100000] do
    let (n, qs) :: rest := ← todo.get | break
    todo.set rest
    if (← done.get).contains n.name then continue
    done.modify (·.insert n.name)
    let ends ← IO.mkRef (#[] : Array MapPath)
    let seen ← IO.mkRef {}
    let ty ← instantiateForall (← getConstInfo n.name).type qs
    forallBoundedTelescope ty (some (n.nparams - n.nloops)) fun ps _ => do
      for l in n.leaves do
        let ty ← instantiateForall l.type (qs ++ ps)
        forallBoundedTelescope ty (some (l.nvars + l.nconds)) fun fs body => do
          -- the arguments of the loop on this end: its parameters, the state of its head
          let head ← forallTelescope body fun _ concl => return concl.getAppArgs.extract n.nloops (n.nparams + n.nidx)
          let node := mkAppN (mkConst n.name) qs
          let acc := l.acc {} fs
          let add (acc : MapAcc) (l : NodeLeaf) (body : Expr) : MetaM Name := do
            -- a loop in this one
            if let .call c := l.kind then
              if let some m := table[c]? then
                if m.nloops > 0 then
                  let qs' ← forallBoundedTelescope body (some 4) fun es _ => do
                    return (← inferType es[3]!).getAppArgs.extract 0 m.nloops
                  if qs'.all (!·.hasFVar) then todo.modify (·.concat (m, qs'))
            let ty ← instantiateMVars (← mkForallFVars (ps ++ acc.fs) (← outcomeOf node head body))
            -- (back at the head from a node in the body: again)
            let kind ← if l.kind != .outer then pure l.kind else forallBoundedTelescope body (some 4) fun es _ => do
              return if (← inferType es[3]!).headBeta.isAppOf n.name then .again else .outer
            ends.modify (·.push { kind, ctor := l.ctor, type := ty, binders := acc.binders,
                                  trail := acc.trail, via := acc.via, pos := l.pos })
            return l.ctor
          match ← l.rest? table body with
          | some (c, args) => walkNode table seen add 1000 c args acc
          | none => discard <| add acc l body
    out.modify (·.push (n, ← ends.get))
  return ← out.get
where
  /-- `body` with `node` applied to `head` in the place of its predicate; the predicate of a loop around, a function,
  applied. -/
  outcomeOf (node : Expr) (head : Array Expr) (body : Expr) : MetaM Expr := forallTelescope body fun es concl => do
    let a := concl.getAppArgs
    let ty := mkAppN node (head ++ a.extract (a.size - 3) a.size)
    if h : es.size = 4 then
      let hTy := (← inferType es[3]).headBeta
      if hTy.getAppFn.isConst && hTy.getAppFn.constName! != ``Eq then
        return ← mkForallFVars (es.extract 0 3) (mkForall `rest .default hTy ty)
    mkForallFVars es ty

/-- What the arguments of the loops entered by the paths `ps` (as JSON) are called there, by the names of the loops: an
argument the entries do not agree on has no name. -/
def entries (ps : Array Json) (acc : Std.HashMap String (Array (Option Json))) : Std.HashMap String (Array (Option Json)) := Id.run do
  let mut acc := acc
  for p in ps do
    let .ok o := p.getObjVal? "outcome" | continue
    let (.ok (.str n), .ok (.arr args)) := (o.getObjVal? "loop", o.getObjVal? "args") | continue
    if (p.getObjVal? "kind").toOption != some (.str "loop") then continue
    let new := args.map fun a => (a.getObjVal? "new").toOption
    acc := acc.insert n <| match acc[n]? with
      | none => new
      | some old => (old.zip new).map fun (a, b) => if a == b then a else none
  return acc

/-- A map as JSON. -/
def runJson (run : MapRun) : MetaM Json := do
  let mut paths := #[]
  for p in run.paths do paths := paths.push (← pathJson run p)
  let mut known := entries paths {}
  let mut loops := #[]
  -- (a node is made before those that go on in it: `loopRuns` has the last first)
  for (n, ends) in ← loopRuns run do
    let sub : MapRun := { run with params := n.params.extract 0 (n.nparams - n.nloops) }
    let names := (known[toString n.name]?).getD #[]
    let mut ps := #[]
    for p in ends do ps := ps.push (← pathJson sub p ((names.extract 0 n.nfixed)))
    known := entries ps known
    loops := loops.push (Json.mkObj [("name", toJson (toString n.name)), ("pos", toJson n.pos),
      ("params", toJson (n.params.map toString)), ("nparams", toJson n.nfixed), ("inside", toJson (decide (n.nloops > 0))), ("paths", Json.arr ps)])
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
  IO.FS.writeFile file.getString (Json.mkObj [("maps", Json.arr out)]).compress
  logInfo m!"{runs.size} maps written to {file.getString}"

end TvmLean.Check.Report
