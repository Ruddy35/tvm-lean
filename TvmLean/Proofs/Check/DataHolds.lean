import TvmLean.Proofs.Check.Tactic
import TvmLean.Proofs.Layout.Field
import TvmLean.Proofs.Exec.Dict.Check

/-!
# Does the data the account has now satisfy the invariant?

A theorem of `tools/contract-check` speaks of the accounts whose data satisfies the invariant: of an
account whose data does not, it says nothing, however true. `check_data_holds [hints]` proves, for a
data cell given as a literal,

    ∃ params, P params (some data)

(`contract-check --data`). The unknowns (the parameters, the fields of the data) are solved from the
bits of the cell: the equation of the data with the layout the invariant gives it (`natToBits x n`,
`twosBits x n`, constant bits, a last or only field of any length, references) is read from left to
right, `matchBits`; a length written before the field it counts (`natToBits (len x) 4 ++ natToBits x
(len x * 8)`, an amount as `Coins`) is known when the field is read. The equation with the values
found and the other conditions are then proved: closed facts, checked by the kernel. A parameter that a field
only bounds (`n ≤ seqno`) gets the field's value. That a dictionary of the data is well-formed (`Dict.WF`) and what its
values are (`Dict.Vals`, of a property that can be decided) is shown by looking at all its nodes (`Dict.check`).

An invariant in the vocabulary of layouts (`Layout.Starts data [.stdAddr owner, .coins x]`,
TvmLean/Proofs/Layout/Field.lean) is read field by field (`readFields`), each as the instruction that loads
it reads it.

It is not a decision procedure: the invariant may give the data in a way it does not read (then it
says what is left), and a failure says only that this proof was not found. Where the bits contradict
the layout it says which: the data is then very likely not of this form.
-/

namespace TvmLean.Check

open Lean Meta Elab Tactic

/-- What `matchBits` knows besides the assignments: the closed values of terms read (a length before
its field), innermost last. -/
abbrev Known := Array (Expr × Nat)

/-- `e` with the terms of `known` replaced by their values and the assignments made. -/
def withKnown (known : Known) (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  let mut known' : Known := #[]
  for (k, v) in known do known' := known'.push (← instantiateMVars k, v)
  return e.replace fun x => (known'.find? (·.1 == x)).map fun (_, v) => mkNatLit v

/-- The value of a `Nat` term, once closed. -/
def natValue? (known : Known) (e : Expr) : MetaM (Option Nat) := do
  let e ← withKnown known e
  if let some n := e.nat? <|> e.rawNatLit? then return some n
  unless Exec.isClosed e do return none
  try return some (← Exec.evalNat e) catch _ => return none

unsafe def evalBitsUnsafe (e : Expr) : MetaM BitString := evalExpr BitString (mkConst ``BitString) e
/-- The value of a closed bit string. -/
@[implemented_by evalBitsUnsafe] opaque evalBits (e : Expr) : MetaM BitString

unsafe def evalCellUnsafe (e : Expr) : MetaM Cell := evalExpr Cell (mkConst ``Cell) e
/-- The value of a closed cell. -/
@[implemented_by evalCellUnsafe] opaque evalCell (e : Expr) : MetaM Cell

unsafe def evalIntUnsafe (e : Expr) : MetaM Int := evalExpr Int (mkConst ``Int) e
/-- The value of a closed `Int` term. -/
@[implemented_by evalIntUnsafe] opaque evalInt (e : Expr) : MetaM Int

/-- A layout written as the bit strings it is made of (`++` taken apart, projections of written
structures reduced, definitions unfolded down to the pieces `matchPiece` reads). -/
def bitPieces (e : Expr) : (fuel : Nat := 256) → MetaM (Array Expr)
  | 0 => return #[e]
  | fuel + 1 => do
    let e ← instantiateMVars e
    let e := (← projTerm e).consumeMData
    if e.isAppOfArity ``HAppend.hAppend 6 || e.isAppOfArity ``Append.append 4 then
      return (← bitPieces e.appFn!.appArg! fuel) ++ (← bitPieces e.appArg! fuel)
    if e.isAppOfArity ``Array.append 3 then
      return (← bitPieces e.appFn!.appArg! fuel) ++ (← bitPieces e.appArg! fuel)
    if e.getAppFn.isMVar || Exec.isClosed e then return #[e]
    if e.isAppOf ``natToBits || e.isAppOf ``twosBits then return #[e]
    match ← withTransparency .default (unfoldDefinition? e) with
    | some e' => bitPieces e'.headBeta fuel
    | none =>
      let e' ← whnfCore e
      if e' == e then return #[e] else bitPieces e' fuel

/-- The length of a piece, if it is known before the piece is read. -/
def pieceSize? (known : Known) (e : Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``natToBits 2 || e.isAppOfArity ``twosBits 2 then return ← natValue? known e.appArg!
  if Exec.isClosed e then return some (← evalBits e).size
  return none

/-- Assigns the unknown `x` the value `v`, or compares a known value; `false` if they differ. A term
that is neither is left to the proof of the equation. -/
def solveNat (known : Known) (x : Expr) (v : Nat) : MetaM (Bool × Known) := do
  let x ← projTerm (← instantiateMVars x)
  if x.isMVar then
    return (← isDefEq x (mkNatLit v), known)
  if let some n ← natValue? known x then return (n == v, known)
  return (true, known.push (x, v))

/-- The bits `lit` read by the layout `pieces`: every unknown assigned. The error says where the bits
contradict the layout. -/
def matchBits (lit : BitString) (pieces : Array Expr) (known : Known) : MetaM Known := do
  let bit (b : Bool) : String := if b then "1" else "0"
  let mut known := known
  let mut pos := 0
  for h : i in [0:pieces.size] do
    let e ← instantiateMVars pieces[i]
    let rest := lit.size - pos
    let size ← match ← pieceSize? known e with
      | some n => pure n
      | none =>
        -- the length of the one piece whose length is not known: what the pieces after it leave
        let mut after := 0
        for j in [i+1:pieces.size] do
          let some n ← pieceSize? known pieces[j]! |
            throwError "the lengths of two fields of the layout are not known: {e} and {pieces[j]!}"
          after := after + n
        if rest < after then throwError "the data has {lit.size} bits, fewer than the layout"
        pure (rest - after)
    if rest < size then
      throwError "the data has {lit.size} bits: the field {e} of {size} bits at bit {pos} is past their end"
    let bits := lit.extract pos (pos + size)
    if e.isAppOfArity ``natToBits 2 then
      let (ok, known') ← solveNat known e.appFn!.appArg! (bitsToNat bits)
      unless ok do throwError "bits {pos}..{pos + size} are {bitsToNat bits}, not {e.appFn!.appArg!}"
      known := known'
    else if e.isAppOfArity ``twosBits 2 then
      let n := bitsToNat bits
      let v : Int := if size > 0 && n ≥ 2 ^ (size - 1) then (n : Int) - (2 ^ size : Nat) else n
      let x ← projTerm (← instantiateMVars e.appFn!.appArg!)
      if x.isMVar then discard <| isDefEq x (toExpr v)
      else if Exec.isClosed x then
        unless (← evalInt x) == v do throwError "bits {pos}..{pos + size} are {v}, not {x}"
    else if e.isMVar then
      unless ← isDefEq e (toExpr bits) do throwError "bits {pos}..{pos + size}: {e}"
    else if Exec.isClosed e then
      let want ← evalBits e
      unless want == bits do
        let k := (List.range size).find? (fun k => want[k]! != bits[k]!) |>.getD 0
        throwError "bit {pos + k} of the data is {bit bits[k]!}, the layout has \
          {bit want[k]!} there"
    else throwError "a field the solver does not read: {e}"
    pos := pos + size
  unless pos == lit.size do
    throwError "the data has {lit.size} bits, the layout {pos}"
  return known

/-! ## Layouts -/

/-- Whether the value of a field fits its width, computed (`false` for `msgAddr`, not computed here). -/
def okField : Layout.Field → Bool
  | .uint n x => Nat.blt x (2 ^ n)
  | .int n x => decide (-2 ^ (n - 1) ≤ x) && decide (x < 2 ^ (n - 1))
  | .stdAddr a => decide (-128 ≤ a.workchain) && decide (a.workchain < 128) && Nat.blt a.hash (2 ^ 256)
  | .optStdAddr (some a) => decide (-128 ≤ a.workchain) && decide (a.workchain < 128) && Nat.blt a.hash (2 ^ 256)
  | .coins x => Nat.blt ((natLenBits x + 7) / 8) 16
  | .msgAddr _ => false
  | _ => true

theorem okAll_of (fs : List Layout.Field) (h : fs.all okField = true) : Layout.OkAll fs := by
  induction fs with
  | nil => trivial
  | cons f fs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    refine ⟨?_, ih h.2⟩
    have h1 := h.1
    unfold okField at h1
    split at h1 <;> simp_all [Layout.Field.Ok, Layout.Addr.Ok, Nat.blt_eq]

theorem starts_of {data : Option Cell} {fs : List Layout.Field} (rest : BitString) (restRefs : Array Cell)
    (h1 : (data.getD Cell.empty).special = false) (h2 : fs.all okField = true)
    (h3 : (data.getD Cell.empty).bits = Layout.bitsOf fs ++ rest)
    (h4 : (data.getD Cell.empty).refs = Layout.refsOf fs ++ restRefs) : Layout.Starts data fs :=
  ⟨h1, okAll_of fs h2, rest, restRefs, h3, h4⟩

theorem is_of {data : Option Cell} {fs : List Layout.Field}
    (h1 : (data.getD Cell.empty).special = false) (h2 : fs.all okField = true)
    (h3 : (data.getD Cell.empty).bits = Layout.bitsOf fs)
    (h4 : (data.getD Cell.empty).refs = Layout.refsOf fs) : Layout.Is data fs :=
  ⟨h1, okAll_of fs h2, h3, h4⟩

-- the fast twins of what the facts of a layout evaluate (`Fast.fastRflProof` may not make them inside a
-- theorem)
set_option Elab.async false in
fast_twin TvmLean.Layout.bitsOf
set_option Elab.async false in
fast_twin TvmLean.Layout.refsOf
set_option Elab.async false in
fast_twin TvmLean.Check.okField
set_option Elab.async false in
fast_twin TvmLean.Dict.check

/-- The unknowns of the fields `fs` (terms) read from the cell `c`, whose reference `i` is the term
`ref i`: the bits and references read. The error says which field the cell does not have. -/
def readFields (c : Cell) (ref : Nat → MetaM Expr) (fs : List Expr) : MetaM (Nat × Nat) := do
  let mut pos := 0
  let mut refs := 0
  for f in fs do
    let f ← whnfR (← instantiateMVars f)
    let name := (f.getAppFn.constName?.getD .anonymous).getString!
    let left := c.bits.size - pos
    let take (n : Nat) : MetaM BitString := do
      if left < n then throwError "the data has {c.bits.size} bits: no {name} of {n} bits at bit {pos}"
      return c.bits.extract pos (pos + n)
    let set (x : Expr) (v : Expr) : MetaM Unit := do
      let x ← instantiateMVars x
      unless ← isDefEq x v do throwError "the {name} at bit {pos} is {v}, not {x}"
    let addr (b : BitString) : Expr :=
      let wc := bitsToNat (b.extract 3 11)
      mkApp2 (mkConst ``Layout.Addr.mk) (toExpr (if wc ≥ 128 then (wc : Int) - 256 else wc)) (mkNatLit (bitsToNat (b.extract 11 267)))
    match name with
    | "uint" =>
      let some n ← natValue? #[] (f.getArg! 0) | throwError "the width of {f}"
      set (f.getArg! 1) (mkNatLit (bitsToNat (← take n)))
      pos := pos + n
    | "int" =>
      let some n ← natValue? #[] (f.getArg! 0) | throwError "the width of {f}"
      let v := bitsToNat (← take n)
      set (f.getArg! 1) (toExpr (if n > 0 && v ≥ 2 ^ (n - 1) then (v : Int) - (2 ^ n : Nat) else v))
      pos := pos + n
    | "stdAddr" =>
      let b ← take 267
      unless b.extract 0 3 == #[true, false, false] do throwError "no standard address at bit {pos}"
      set (f.getArg! 0) (addr b)
      pos := pos + 267
    | "optStdAddr" =>
      let b ← take 2
      if b == #[false, false] then
        set (f.getArg! 0) (← mkAppOptM ``Option.none #[mkConst ``Layout.Addr])
        pos := pos + 2
      else
        let b ← take 267
        unless b.extract 0 3 == #[true, false, false] do throwError "no standard address, nor none, at bit {pos}"
        set (f.getArg! 0) (← mkAppM ``Option.some #[addr b])
        pos := pos + 267
    | "coins" =>
      let len := bitsToNat (← take 4)
      let b ← take (4 + 8 * len)
      set (f.getArg! 0) (mkNatLit (bitsToNat (b.extract 4 (4 + 8 * len))))
      pos := pos + 4 + 8 * len
    | "ref" =>
      unless refs < c.refs.size do throwError "the data has {c.refs.size} references, no {name} after them"
      set (f.getArg! 0) (← ref refs)
      refs := refs + 1
    | "dict" =>
      if (← take 1)[0]! then
        unless refs < c.refs.size do throwError "the data has {c.refs.size} references, no {name} after them"
        set (f.getArg! 0) (← mkAppM ``Option.some #[← ref refs])
        refs := refs + 1
      else set (f.getArg! 0) (← mkAppOptM ``Option.none #[mkConst ``Cell])
      pos := pos + 1
    | _ => throwError "a field the solver does not read: {f}"
  return (pos, refs)

/-- The bits and references of a cell pattern `Cell.mkOrdinary bits refs`, definitions unfolded. -/
def ordinaryParts? (e : Expr) : (fuel : Nat := 64) → MetaM (Option (Expr × Expr))
  | 0 => return none
  | fuel + 1 => do
    let e := (← projTerm (← instantiateMVars e)).consumeMData
    if e.isAppOfArity ``Cell.mkOrdinary 2 then return some (e.appFn!.appArg!, e.appArg!)
    match ← withTransparency .default (unfoldDefinition? e) with
    | some e' => ordinaryParts? e'.headBeta fuel
    | none =>
      let e' ← whnfCore e
      if e' == e then return none else ordinaryParts? e' fuel

/-- The elements of an array pattern written out (`#[a, b]`, `(#[a]).push b`). -/
def arrayElems? (e : Expr) : (fuel : Nat := 64) → MetaM (Option (Array Expr))
  | 0 => return none
  | fuel + 1 => do
  let e := (← projTerm (← instantiateMVars e)).consumeMData
  if e.isAppOfArity ``Array.push 3 then
    let some xs ← arrayElems? e.appFn!.appArg! fuel | return none
    return some (xs.push e.appArg!)
  if e.isAppOfArity ``List.toArray 2 then
    let some (_, xs) := e.appArg!.listLit? | return none
    return some xs.toArray
  return none

/-- The cell `c` (with the term `cE`) read by the pattern `pat` (at most `depth` references deep). -/
def matchCell (c : Cell) (cE pat : Expr) (known : Known) : (depth : Nat := 64) → MetaM Known
  | 0 => throwError "a layout too deep"
  | depth + 1 => do
  let pat ← projTerm (← instantiateMVars pat)
  if pat.isMVar then
    unless ← isDefEq pat cE do throwError "the cell of {pat}"
    return known
  if Exec.isClosed pat then
    unless (← evalCell pat) == c do throwError "a cell of the data is not {pat}"
    return known
  if c.special then throwError "a cell of the data is exotic, the layout's is ordinary"
  let some (bits, refs) ← ordinaryParts? pat | throwError "a cell the solver does not read: {pat}"
  let known ← matchBits c.bits (← bitPieces bits) known
  let refs := (← projTerm (← instantiateMVars refs)).consumeMData
  if refs.isMVar then
    let elems ← (List.range c.refs.size).mapM fun i => refTerm cE i
    unless ← isDefEq refs (← mkArrayLit (mkConst ``Cell) elems) do throwError "the references {refs}"
    return known
  if Exec.isClosed refs then return known  -- compared by the proof of the equation
  let some xs ← arrayElems? refs | throwError "references the solver does not read: {refs}"
  unless xs.size == c.refs.size do
    throwError "a cell of the data has {c.refs.size} references, the layout {xs.size}"
  let mut known := known
  for i in [0:xs.size] do known ← matchCell c.refs[i]! (← refTerm cE i) xs[i]! known depth
  return known
where
  /-- The reference `i` of the cell term `cE`, by the literal of the data if it is written out. -/
  refTerm (cE : Expr) (i : Nat) : MetaM Expr := do
    if let some (_, refs) ← ordinaryParts? cE then
      if let some xs ← arrayElems? refs then
        if let some x := xs[i]? then return x
    mkAppOptM ``getElem! #[none, none, none, none, none, none, ← mkAppM ``Cell.refs #[cE], mkNatLit i]

/-- The unknowns of the equation `lhs = rhs` between a cell or an optional cell of the data and its
layout, assigned. Any other equation: unified. -/
def solveEq (lhs rhs : Expr) (known : Known) : MetaM Known := do
  let strip (e : Expr) : MetaM Expr := do
    let e ← whnfR (← instantiateMVars e)
    return if e.isAppOfArity ``Option.some 2 then e.appArg! else e
  let a ← strip lhs
  let b ← strip rhs
  if (← whnfR (← inferType a)).isConstOf ``Cell then
    let (a, b) := if Exec.isClosed a then (a, b) else (b, a)
    unless Exec.isClosed a do throwError "neither side of an equation of the data is known"
    return ← matchCell (← evalCell a) a b known
  discard <| isDefEq lhs rhs
  return known

/-- Whether `ty` is an equation of cells or optional cells: of the data. -/
def isCellEq (ty : Expr) : MetaM Bool := do
  let some (α, _, _) := ty.eq? | return false
  let α ← whnfR α
  let α ← if α.isAppOfArity ``Option 1 then whnfR α.appArg! else pure α
  return α.isConstOf ``Cell

/-- A proof of `Dict.WF (some c) n` or `Dict.Vals Q (some c) n` for a dictionary written out: its nodes looked at, natively
and then by the kernel. -/
def dictHolds? (ty : Expr) : MetaM (Option Expr) := do
  unless Exec.isClosed ty && (ty.isAppOfArity ``Dict.WF 2 || ty.isAppOfArity ``Dict.Vals 3) do return none
  let args := ty.getAppArgs.reverse
  let root ← whnfR args[1]!
  unless root.isAppOfArity ``Option.some 2 do return none
  let c := root.appArg!
  let n ← Exec.evalNat args[0]!
  let nE := mkNatLit n
  let fuel := mkNatLit (n + 1)
  let P ← withLocalDeclD `v (mkConst ``Cell) fun v => do
    mkLambdaFVars #[v] (← if ty.isAppOfArity ``Dict.WF 2 then pure (mkConst ``Bool.true) else mkDecide (mkApp args[2]! v).headBeta)
  let good := mkApp4 (mkConst ``Dict.check) P fuel c nE
  unless ← Exec.evalBool good do return none
  let h ← Fast.fastRflProof (← mkEq good (mkConst ``Bool.true))
  if ty.isAppOfArity ``Dict.WF 2 then
    return some (← mkExpectedTypeHint (mkApp5 (mkConst ``Dict.WF.of_check) c nE P fuel h) ty)
  let hP ← withLocalDeclD `v (mkConst ``Cell) fun v => do
    withLocalDeclD `h (← mkEq (mkApp P v).headBeta (mkConst ``Bool.true)) fun h => do
      mkLambdaFVars #[v, h] (← mkAppM ``of_decide_eq_true #[h])
  return some (← mkExpectedTypeHint (mkAppN (mkConst ``Dict.Vals.of_check) #[c, nE, args[2]!, P, hP, fuel, h]) ty)

/-- One proof of a condition once the unknowns are assigned: a closed equation or proposition by the
kernel, else the closers of the ends of the paths. -/
def closeHolds (g : MVarId) (args : Array Syntax) : TacticM Bool := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  if let some pf ← dictHolds? ty then
    g.assign pf
    return true
  if let some _ := ty.eq? then
    if Exec.isClosed ty then
      let s ← saveState
      try
        g.assign (← Fast.fastRflProof ty)
        return true
      catch _ => s.restore
  let sargs : Syntax.TSepArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase,
    `Lean.Parser.Tactic.simpLemma] "," := ⟨args⟩
  -- (no `rfl` on an inequality: it compares the two numbers one unit at a time)
  for c in #[← `(tactic| with_reducible rfl), ← `(tactic| decide), ← `(tactic| decide +kernel),
      ← `(tactic| omega), ← `(tactic| trivial), ← `(tactic| (simp only [check_close, $sargs,*]; done)),
      ← `(tactic| (simp [check_close, $sargs,*]; done)),
      ← `(tactic| (simp only [check_close, $sargs,*]; decide +kernel))] do
    if let some [] ← tryTac g c 50000 then return true
  return false

/-- A witness of an `∃` of type `α`: an unknown, or for a structure its constructor on unknowns. -/
def dataWitness (α : Expr) : MetaM Expr := do
  let α ← whnfR α
  let .const n us := α.getAppFn | return ← mkFreshExprMVar α
  if n == ``Nat || n == ``Int || n == ``Cell || n == ``Slice || !isStructure (← getEnv) n then
    return ← mkFreshExprMVar α
  let ctor := mkAppN (mkConst (getStructureCtor (← getEnv) n).name us) α.getAppArgs
  let (xs, _, _) ← forallMetaTelescopeReducing (← inferType ctor)
  return mkAppN ctor xs

/-- Closes the goal `Layout.Starts (some data) fs` or `Layout.Is (some data) fs`: the unknowns of the fields read
from the data, the facts of the layout by the kernel. -/
def solveLayout (g : MVarId) (ty : Expr) : MetaM Unit := g.withContext do
  let whole := ty.isAppOf ``Layout.Is
  let data ← whnfR (ty.getArg! 0)
  unless data.isAppOfArity ``Option.some 2 && Exec.isClosed data do throwError "the data of {ty}"
  let cE := data.appArg!
  let c ← evalCell cE
  let some (_, fs) := (← instantiateMVars (ty.getArg! 1)).listLit? | throwError "the fields of {ty}"
  if c.special then throwError "the data is an exotic cell"
  let ref (i : Nat) : MetaM Expr := do
    if let some (_, refs) ← ordinaryParts? cE then
      if let some xs ← arrayElems? refs then
        if let some x := xs[i]? then return x
    mkAppOptM ``getElem! #[none, none, none, none, none, none, ← mkAppM ``Cell.refs #[cE], mkNatLit i]
  let (pos, refs) ← readFields c ref fs
  let ty ← instantiateMVars ty
  let cell ← mkAppM ``Option.getD #[data, mkConst ``Cell.empty]
  let fsE := ty.getArg! 1
  let prove (a b : Expr) : MetaM Expr := do Fast.fastRflProof (← mkEq a b)
  let h1 ← prove (← mkAppM ``Cell.special #[cell]) (mkConst ``Bool.false)
  let h2 ← prove (← mkAppM ``List.all #[fsE, mkConst ``okField]) (mkConst ``Bool.true)
  let bits ← mkAppM ``Layout.bitsOf #[fsE]
  let refsE ← mkAppM ``Layout.refsOf #[fsE]
  if whole then
    unless pos == c.bits.size && refs == c.refs.size do
      throwError "the data has {c.bits.size} bits and {c.refs.size} references, the layout {pos} and {refs}"
    let h3 ← prove (← mkAppM ``Cell.bits #[cell]) bits
    let h4 ← prove (← mkAppM ``Cell.refs #[cell]) refsE
    g.assign (← mkAppM ``is_of #[h1, h2, h3, h4])
  else
    let rest := toExpr (c.bits.extract pos c.bits.size)
    let restRefs ← mkArrayLit (mkConst ``Cell) (← (List.range (c.refs.size - refs)).mapM fun i => ref (refs + i))
    let h3 ← prove (← mkAppM ``Cell.bits #[cell]) (← mkAppM ``HAppend.hAppend #[bits, rest])
    let h4 ← prove (← mkAppM ``Cell.refs #[cell]) (← mkAppM ``HAppend.hAppend #[refsE, restRefs])
    g.assign (← mkAppM ``starts_of #[rest, restRefs, h1, h2, h3, h4])

/-- The conditions of the goal `g`: `∃` given unknowns as witnesses, `∧` taken apart, the definitions
`names` and the predicates of the invariant's file unfolded; of a disjunction the first case that `solve` shows whole, else the second one. -/
def splitConds (args : Array Syntax) (names : Array Name) (solve : MVarId → TacticM (Array MVarId))
    (g : MVarId) : (depth : Nat := 256) → TacticM (Array MVarId)
  | 0 => return #[g]
  | depth + 1 => g.withContext do
    let ty ← whnfR (← instantiateMVars (← g.getType))
    if ty.isAppOfArity ``Exists 2 then
      let α := ty.getArg! 0
      let p := ty.getArg! 1
      let w ← dataWitness α
      let g' ← mkFreshExprSyntheticOpaqueMVar (← reduceProjCtors (mkApp p w).headBeta)
      g.assign (mkAppN (mkConst ``Exists.intro [← getLevel α]) #[α, p, w, g'])
      return ← splitConds args names solve g'.mvarId! depth
    if ty.isAppOfArity ``And 2 then
      let a ← mkFreshExprSyntheticOpaqueMVar (ty.getArg! 0)
      let b ← mkFreshExprSyntheticOpaqueMVar (ty.getArg! 1)
      g.assign (mkApp4 (mkConst ``And.intro) (ty.getArg! 0) (ty.getArg! 1) a b)
      return (← splitConds args names solve a.mvarId! depth) ++ (← splitConds args names solve b.mvarId! depth)
    if ty.isAppOfArity ``Or 2 then
      -- the first case whose equations of the data the bits satisfy
      let s ← saveState
      try
        let a ← mkFreshExprSyntheticOpaqueMVar (ty.getArg! 0)
        g.assign (mkApp3 (mkConst ``Or.inl) (ty.getArg! 0) (ty.getArg! 1) a)
        unless (← solve a.mvarId!).isEmpty do throwError "a condition left"
        return #[]
      catch _ =>
        s.restore
        let b ← mkFreshExprSyntheticOpaqueMVar (ty.getArg! 1)
        g.assign (mkApp3 (mkConst ``Or.inr) (ty.getArg! 0) (ty.getArg! 1) b)
        return ← splitConds args names solve b.mvarId! depth
    if ty.isAppOfArity ``Layout.Starts 2 || ty.isAppOfArity ``Layout.Is 2 then
      solveLayout g ty
      return #[]
    if let .const n _ := ty.getAppFn then
      if names.contains n || isUserDef (← getEnv) n then
        if let some ty' ← unfoldDefinition? ty then
          return ← splitConds args names solve (← g.replaceTargetDefEq ty'.headBeta) depth
    return #[g]

/-- The conditions of the goal `g` once its unknowns are introduced: the equations of data first
(`solveEq`), then the rest closed; the conditions left. `names`: the definitions among the hints. -/
def dataHolds (g : MVarId) (args : Array Syntax) (names : Array Name) :
    (depth : Nat := 256) → TacticM (Array MVarId)
  | 0 => return #[g]
  | depth + 1 => do
  let conds ← splitConds args names (fun g => dataHolds g args names depth) g
  let mut known : Known := #[]
  let mut why : Array MessageData := #[]
  -- the equations of cells: the data
  for c in conds do
    let ty ← instantiateMVars (← c.getType)
    if ← isCellEq ty then
      if let some (_, a, b) := ty.eq? then known ← solveEq a b known
  -- the other equations: a parameter equal to a field, whichever side is known
  for _ in [0:2] do
    for c in conds do
      let ty ← instantiateMVars (← c.getType)
      if let some (_, a, b) := ty.eq? then
        -- (not the equations of the data: read above, or not of a form that is read; to unify them would
        -- unfold the reads of the bits)
        if ty.hasExprMVar && !(← isCellEq ty) then
          let a' ← reduceCtorProjs a
          let b' ← reduceCtorProjs b
          discard <| isDefEq a' b'
  -- a parameter that only a field bounds (`n ≤ seqno`): the field's value, the strongest invariant
  for c in conds do
    let ty ← reduceCtorProjs (← instantiateMVars (← c.getType))
    if ty.isAppOfArity ``LE.le 4 then
      let (a, b) := (ty.getArg! 2, ty.getArg! 3)
      if (a.isMVar && !b.hasExprMVar) || (b.isMVar && !a.hasExprMVar) then discard <| isDefEq a b
  let mut left := #[]
  for c in conds do
    let ty ← reduceCtorProjs (← instantiateMVars (← c.getType))
    let c ← c.replaceTargetDefEq ty
    unless ← closeHolds c args do
      left := left.push c
      why := why.push m!"{ty}"
  return left

/-- `check_data_holds [hints]`: the goal `∃ params, P params (some data)` for a data cell given as a
literal (see the module docstring). Fails with the conditions it could not prove, or with the place
where the bits of the data contradict the layout. -/
syntax (name := checkDataHolds) "check_data_holds" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic

@[tactic checkDataHolds] def evalCheckDataHolds : Tactic := fun stx => do
  match stx with
  | `(tactic| check_data_holds [$args,*]) => withMainContext do
    let mut names : Array Name := #[]
    for a in args.getElems do
      if let some id := a.raw.find? (·.isIdent) then
        try
          let n ← realizeGlobalConstNoOverload id
          if let some (.defnInfo _) := (← getEnv).find? n then names := names.push n
        catch _ => pure ()
    let g ← getMainGoal
    -- the invariant itself is unfolded, whatever the hints: the head of the body of the `∃`s
    let mut e ← instantiateMVars (← g.getType)
    for _ in [0:64] do
      if e.isAppOfArity ``Exists 2 then
        if let .lam _ _ b _ := e.getArg! 1 then e := b else break
      else break
    if let .const n _ := e.headBeta.getAppFn then names := names.push n
    let left ← dataHolds g args.elemsAndSeps names
    if left.isEmpty then
      -- an unknown that nothing determines (a parameter the data does not fix): any value
      let pf ← instantiateMVars (mkMVar g)
      for m in (← getMVars pf) do
        unless ← m.isAssigned do
          m.withContext do
            let some v ← observing? (mkAppOptM ``Inhabited.default #[← m.getType, none])
              | throwError "check_data_holds: a value the data does not determine: {← m.getType}"
            m.assign v
      setGoals []
    else
      let mut msg := m!"check_data_holds: the data has the layout, but not shown:"
      for c in left do msg := msg ++ m!"\n  {← c.getType}"
      throwError msg
  | _ => throwUnsupportedSyntax

end TvmLean.Check
