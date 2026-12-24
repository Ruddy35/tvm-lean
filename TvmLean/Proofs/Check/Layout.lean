import TvmLean.Proofs.Check.MsgAddr
import TvmLean.Proofs.Check.BuilderNorm
import TvmLean.Proofs.Check.Loops
import TvmLean.Proofs.Layout.MsgAddr
import TvmLean.Proofs.Exec.JoinFuel

/-!
# Checking an invariant over all transactions: the layout of the data found by the run

The data of a contract is a cell `c` the run knows by two hypotheses only, `c.bits = known ++ rest` and
`c.refs = known ++ rest` (at the start, the fields the invariant names, `Layout.Starts`, then
variables; nothing at all is a layout too). The steps here refine them as the code reads:

* **reads of what is known** are computed (simp procedures of every step, `check_run_simp`): the bits
  `i` to `j` of a concatenation of fields, whatever the lengths of the fields (`cut`: the bounds and
  the sums of the lengths compared as linear terms, so that two offsets written differently are the
  same), its size, its references, the address `LDSTDADDR` reads, the slice between two positions,
  the rest of a slice;
* **a read of the unknown rest that succeeds splits it** (`check_layout_split`, a step of
  `check_extra_step`): the field read is a new variable within its width and the rest a new variable;
  `c.bits = known ++ field ++ rest'`. The read that fails (the cell is too short, the bits are no
  address) is the other case, as the instruction's specification has it;
* `CTOS` of such a cell, known to be ordinary, is the slice of that cell (`check_layout_ctos`), not
  any slice.

So the layout is that of the contract's own reads, path by path; what the code writes back is built of
the same variables, and "this field is unchanged" is an equation of terms that are the same. The facts
used are those of TvmLean/Proofs/Layout/Field.lean, theorems about every cell.
-/

namespace TvmLean.Check

open Lean Meta Elab Tactic
open TvmLean.Layout

/-! ## Lengths as linear terms -/

/-- A linear term over `Nat`: a constant and atoms with coefficients. -/
structure Lin where
  const : Nat := 0
  terms : Array (Expr × Nat) := #[]
  deriving Inhabited

def Lin.addTerm (l : Lin) (e : Expr) (k : Nat) : Lin :=
  if k == 0 then l else
  match l.terms.findIdx? (·.1 == e) with
  | some i => { l with terms := l.terms.modify i fun (x, m) => (x, m + k) }
  | none => { l with terms := l.terms.push (e, k) }

def Lin.add (a b : Lin) : Lin :=
  b.terms.foldl (fun l (e, k) => l.addTerm e k) { a with const := a.const + b.const }

def Lin.scale (a : Lin) (k : Nat) : Lin :=
  if k == 0 then {} else { const := a.const * k, terms := a.terms.map fun (e, m) => (e, m * k) }

/-- `a - b` if every coefficient of `b` is at most that of `a` (then `b ≤ a` whatever the atoms). -/
def Lin.sub? (a b : Lin) : Option Lin := do
  guard (b.const ≤ a.const)
  let mut ts := a.terms
  for (e, k) in b.terms do
    let i ← ts.findIdx? (·.1 == e)
    let (_, m) := ts[i]!
    guard (k ≤ m)
    ts := ts.modify i fun (x, _) => (x, m - k)
  return { const := a.const - b.const, terms := ts.filter (·.2 != 0) }

def Lin.isZero (a : Lin) : Bool := a.const == 0 && a.terms.isEmpty

def Lin.beq (a b : Lin) : Bool :=
  match a.sub? b with
  | some d => d.isZero
  | none => false

/-- The linear term of a `Nat` expression: sums, products by a literal, projections of slices written
out; anything else is an atom. -/
def linOf (e : Expr) : (fuel : Nat := 128) → MetaM Lin
  | 0 => return { terms := #[(e, 1)] }
  | fuel + 1 => do
    let e := (← instantiateMVars e).consumeMData
    if let some n := e.rawNatLit? <|> e.nat? then return { const := n }
    if e.isAppOfArity ``HAdd.hAdd 6 then
      return (← linOf (e.getArg! 4) fuel).add (← linOf (e.getArg! 5) fuel)
    if e.isAppOfArity ``HMul.hMul 6 then
      let a ← linOf (e.getArg! 4) fuel
      let b ← linOf (e.getArg! 5) fuel
      if b.terms.isEmpty then return a.scale b.const
      if a.terms.isEmpty then return b.scale a.const
      return { terms := #[(e, 1)] }
    if e.isAppOfArity ``Nat.succ 1 then return (← linOf e.appArg! fuel).add { const := 1 }
    if e.isAppOfArity ``Slice.bitPos 1 || e.isAppOfArity ``Slice.refPos 1 then
      let e' ← projTerm e
      if e' != e then return ← linOf e' fuel
    return { terms := #[(e, 1)] }

/-- A linear term as an expression: the constant first. -/
def Lin.toExpr (l : Lin) : MetaM Expr := do
  let mut r : Option Expr := if l.const == 0 && !l.terms.isEmpty then none else some (mkNatLit l.const)
  for (e, k) in l.terms do
    let t ← if k == 1 then pure e else mkAppM ``HMul.hMul #[e, mkNatLit k]
    r ← match r with
      | none => pure (some t)
      | some s => some <$> mkAppM ``HAdd.hAdd #[s, t]
  return r.getD (mkNatLit 0)

/-- A proof of `p`, a linear fact over `Nat` that holds whatever its atoms (`omega`; closed: by
evaluation), with the hypotheses `facts` if given. -/
def linProof (p : Expr) (facts : List Expr := []) : MetaM Expr := do
  if facts.isEmpty && !p.hasFVar && !p.hasMVar then
    -- (`mkDecideProof` does not look whether `p` holds)
    unless (← withDefault <| whnf (← mkDecide p)).isConstOf ``Bool.true do throwError "linProof: not {p}"
    return ← mkDecideProof p
  let m ← mkFreshExprSyntheticOpaqueMVar p
  let some g ← m.mvarId!.falseOrByContra | instantiateMVars m
  g.withContext do
    let some h := (← getLCtx).lastDecl | throwError "linProof: {p}"
    withReducible <| Lean.Elab.Tactic.Omega.omega (h.toExpr :: facts) g
  instantiateMVars m

/-- `a = b` for two linear terms that are the same (`rfl` when they are syntactically, or closed). -/
def linEq (a b : Expr) : MetaM Expr := do
  if a == b then return ← mkExpectedTypeHint (← mkEqRefl b) (← mkEq a b)
  if !a.hasFVar && !b.hasFVar then
    unless ← withDefault (isDefEq a b) do throwError "linEq: {a} is not {b}"
    return ← mkExpectedTypeHint (← mkEqRefl b) (← mkEq a b)
  linProof (← mkEq a b)

def linLe (a b : Expr) : MetaM Expr := do linProof (← mkAppM ``LE.le #[a, b])

/-! ## The bits and references of a cell the run knows by hypotheses -/

/-- The hypothesis `f x = rhs` of the context (`f` a constant of one explicit argument, the last), the
right side and its proof: the last one (how the run reads the cell now, `check_layout_split`), or with
`first` the first one (what the invariant said of it). -/
def hypOf? (f : Name) (x : Expr) (first : Bool := false) : MetaM (Option (Expr × Expr)) := do
  let ds := (← getLCtx).decls.toArray
  for d in if first then ds else ds.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    let some (_, lhs, rhs) := d.type.eq? | continue
    if lhs.isApp && lhs.appFn!.isAppOf f && lhs.appArg! == x && lhs.getAppFn.isConstOf f then
      return some (← instantiateMVars rhs, d.toExpr)
  return none

/-- The bits (`refs` false) or the references of the cell `c` as the run knows them: those a cell
written out has, or a hypothesis `c.bits = ...` gives (`first`: `hypOf?`). With the proof. -/
def partsOf? (c : Expr) (refs : Bool) (first : Bool := false) : MetaM (Option (Expr × Expr)) := do
  let proj := if refs then ``Cell.refs else ``Cell.bits
  if c.isAppOfArity ``Cell.mkOrdinary 2 then
    let r := if refs then c.appArg! else c.appFn!.appArg!
    return some (r, ← mkExpectedTypeHint (← mkEqRefl r) (← mkEq (mkApp (mkConst proj) c) r))
  if c.isAppOfArity ``Cell.mk 4 then
    let r := c.getArg! (if refs then 1 else 0)
    return some (r, ← mkExpectedTypeHint (← mkEqRefl r) (← mkEq (mkApp (mkConst proj) c) r))
  hypOf? proj c first

/-- The cell and the positions of a slice written out. -/
def slicePartsR? (s : Expr) : (fuel : Nat := 16) → MetaM (Option (Expr × Expr × Expr))
  | 0 => return none
  | fuel + 1 => do
    let s := (← instantiateMVars s).consumeMData
    if s.isAppOfArity ``Slice.mk 3 then return some (s.getArg! 0, s.getArg! 1, s.getArg! 2)
    if s.isAppOfArity ``Slice.ofCell 1 then return some (s.appArg!, mkNatLit 0, mkNatLit 0)
    if s.isAppOfArity ``Slice.advanceBits 2 then
      let some (c, p, r) ← slicePartsR? (s.getArg! 0) fuel | return none
      return some (c, ← mkAppM ``HAdd.hAdd #[p, s.getArg! 1], r)
    return none

/-- The entries of a literal array `#[a, b, ...]`. -/
def litArray? (e : Expr) : Option (List Expr) := do
  guard (e.isAppOfArity ``List.toArray 2)
  return (← e.appArg!.listLit?).2

/-- The type of the entries of an array (`Bool` for a `BitString`). -/
def elemType (e : Expr) : MetaM Expr := do
  let ty ← whnf (← inferType e)
  unless ty.isAppOfArity ``Array 1 do throwError "elemType: not an array"
  return ty.appArg!

/-- The length of an array of bits or cells as the run writes it, and the proof `e.size = n`. -/
def sizeOf (e : Expr) : (fuel : Nat := 256) → MetaM (Expr × Expr)
  | 0 => do
    let n ← mkAppM ``Array.size #[e]
    return (n, ← mkEqRefl n)
  | fuel + 1 => do
    let whole : MetaM (Expr × Expr) := do
      let n ← mkAppM ``Array.size #[e]
      return (n, ← mkEqRefl n)
    if e.isAppOfArity ``HAppend.hAppend 6 then
      let (a, ha) ← sizeOf (e.getArg! 4) fuel
      let (b, hb) ← sizeOf (e.getArg! 5) fuel
      let n ← ((← linOf a).add (← linOf b)).toExpr
      let pf ← mkAppM ``size_append_eq #[ha, hb]
      let s ← mkAppM ``HAdd.hAdd #[a, b]
      return (n, ← mkEqTrans pf (← linEq s n))
    if e.isAppOfArity ``natToBits 2 then return (e.appArg!, ← mkAppM ``natToBits_size #[e.getArg! 0, e.getArg! 1])
    if e.isAppOfArity ``twosBits 2 then return (e.appArg!, ← mkAppM ``twosBits_size #[e.getArg! 0, e.getArg! 1])
    if e.isAppOfArity ``Addr.bits 1 then return (mkNatLit 267, ← mkAppM ``Addr.bits_size #[e.appArg!])
    if e.isAppOfArity ``Field.enc 1 && e.appArg!.isAppOfArity ``Field.dict 1 then
      return (mkNatLit 1, ← mkAppM ``dict_enc_size #[e.appArg!.appArg!])
    if let some l := litArray? e then
      let n := mkNatLit l.length
      let s ← mkAppM ``Array.size #[e]
      return (n, ← mkExpectedTypeHint (← mkEqRefl n) (← mkEq s n))
    -- a cut of bits: inside them by the terms, or the least of the two ends
    if e.isAppOfArity ``Array.extract 4 then
      let i := e.getArg! 2
      let j := e.getArg! 3
      let (n, hn) ← sizeOf (e.getArg! 1) fuel
      let lj ← linOf j
      if ((← linOf n).sub? lj).isSome then
        if let some m := lj.sub? (← linOf i) then
          let m ← m.toExpr
          return (m, ← mkAppM ``size_extract_eq #[hn, ← linLe j n, ← linEq (← mkAppM ``HAdd.hAdd #[m, i]) j])
      let h ← mkAppOptM ``size_extract_min #[none, none, i, j, none, hn]
      return ((← inferType h).appArg!, h)
    if e.isFVar then
      if let some (n, h) ← hypOf? ``Array.size e then return (n, h)
    whole

/-- `e.extract i j` for `e` a concatenation of fields: the parts between `i` and `j`, with the proof.
`none` if the order of the bounds and the ends of the parts is not that of linear terms. -/
def cut (e i j : Expr) : (fuel : Nat := 256) → MetaM (Option (Expr × Expr))
  | 0 => return none
  | fuel + 1 => do
    let li ← linOf i
    let lj ← linOf j
    let α ← elemType e
    if (li.sub? lj).isSome then
      let r ← mkAppOptM ``List.toArray #[α, ← mkAppOptM ``List.nil #[α]]
      return some (r, ← mkAppM ``cut_none #[e, ← linLe j i])
    let (n, hn) ← sizeOf e
    let ln ← linOf n
    -- the whole
    if li.isZero && (lj.sub? ln).isSome then
      let pf ← mkAppM ``cut_all #[hn, ← linLe n j]
      if i.nat? == some 0 || i.rawNatLit? == some 0 then return some (e, pf)
      let z := mkNatLit 0
      return some (e, ← mkEqTrans (← mkAppM ``cut_bounds #[e, ← linEq i z, ← mkEqRefl j]) pf)
    if e.isAppOfArity ``HAppend.hAppend 6 then
      let A := e.getArg! 4
      let B := e.getArg! 5
      let (a, ha) ← sizeOf A
      let la ← linOf a
      if let some li' := li.sub? la then
        let some lj' := lj.sub? la | return none
        let i' ← li'.toExpr
        let j' ← lj'.toExpr
        let some (r, h) ← cut B i' j' fuel | return none
        let hi ← linEq i (← mkAppM ``HAdd.hAdd #[a, i'])
        let hj ← linEq j (← mkAppM ``HAdd.hAdd #[a, j'])
        return some (r, ← mkAppM ``cut_drop #[ha, hi, hj, h])
      if (la.sub? lj).isSome then
        let some (r, h) ← cut A i j fuel | return none
        let hle ← linLe j a
        return some (r, ← mkAppOptM ``cut_take #[none, none, B, none, none, none, none, ha, hle, h])
      if (la.sub? li).isSome then
        let some lj' := lj.sub? la | return none
        let j' ← lj'.toExpr
        let some (r, h1) ← cut A i a fuel | return none
        let some (s, h2) ← cut B (mkNatLit 0) j' fuel | return none
        let hj ← linEq j (← mkAppM ``HAdd.hAdd #[a, j'])
        let hle ← linLe i a
        return some (← mkAppM ``HAppend.hAppend #[r, s], ← mkAppM ``cut_both #[ha, hle, hj, h1, h2])
      return none
    -- a part of one field
    if e.isAppOfArity ``Addr.bits 1 then
      let some e' ← withDefault (unfoldDefinition? e) | return none
      let some (r, h) ← cut e' i j fuel | return none
      return some (r, ← mkAppM ``cut_eq #[← mkExpectedTypeHint (← mkEqRefl e') (← mkEq e e'), h])
    if let some l := litArray? e then
      unless li.terms.isEmpty && lj.terms.isEmpty do return none
      let r ← mkAppOptM ``List.toArray #[α, ← mkListLit α (l.toArray.extract li.const lj.const).toList]
      return some (r, ← mkExpectedTypeHint (← mkEqRefl r) (← mkEq (← mkAppM ``Array.extract #[e, i, j]) r))
    if e.isAppOfArity ``natToBits 2 && li.terms.isEmpty && lj.terms.isEmpty && ln.terms.isEmpty &&
        lj.const ≤ ln.const then
      let x := e.getArg! 0
      let y ← if ln.const == lj.const then pure x
        else mkAppM ``HDiv.hDiv #[x, mkNatLit (2 ^ (ln.const - lj.const))]
      let r ← mkAppM ``natToBits #[y, mkNatLit (lj.const - li.const)]
      if ln.const != lj.const then
        let pf ← mkAppM ``cut_natToBits #[x, e.getArg! 1, ← linLe i j, ← linLe j (e.getArg! 1)]
        return some (r, ← mkExpectedTypeHint pf (← mkEq (← mkAppM ``Array.extract #[e, i, j]) r))
    -- a part of bits the run does not know: the bounds written in one way
    let i' ← li.toExpr
    let j' ← lj.toExpr
    let r ← mkAppM ``Array.extract #[e, i', j']
    return some (r, ← mkAppM ``cut_bounds #[e, ← linEq i i', ← linEq j j'])

/-- `cut` of the bits or references of a cell: the known form, then the cut. -/
def cutCell (c i j : Expr) (refs : Bool) : MetaM (Option (Expr × Expr)) := do
  let some (b, hb) ← partsOf? c refs | return none
  let some (r, h) ← cut b i j | return none
  return some (r, ← mkAppM ``cut_eq #[hb, h])

/-- The length of the bits or references of a cell. -/
def sizeCell (c : Expr) (refs : Bool) : MetaM (Option (Expr × Expr)) := do
  let some (b, hb) ← partsOf? c refs | return none
  let (n, hn) ← sizeOf b
  let e ← mkCongrArg (← withLocalDeclD `x (← inferType b) fun x => do
    mkLambdaFVars #[x] (← mkAppM ``Array.size #[x])) hb
  return some (n, ← mkEqTrans e hn)

/-- Entry `k` of a concatenation, with the proof. -/
def getAt (e k : Expr) : (fuel : Nat := 64) → MetaM (Option (Expr × Expr))
  | 0 => return none
  | fuel + 1 => do
    let lk ← linOf k
    if e.isAppOfArity ``HAppend.hAppend 6 then
      let A := e.getArg! 4
      let B := e.getArg! 5
      let (a, ha) ← sizeOf A
      let la ← linOf a
      if let some lk' := lk.sub? la then
        let k' ← lk'.toExpr
        let some (r, h) ← getAt B k' fuel | return none
        return some (r, ← mkAppM ``get_drop #[ha, ← linEq k (← mkAppM ``HAdd.hAdd #[a, k']), h])
      if (la.sub? (lk.add { const := 1 })).isSome then
        let some (r, h) ← getAt A k fuel | return none
        let hlt ← linProof (← mkAppM ``LT.lt #[k, a])
        return some (r, ← mkAppOptM ``get_take #[none, none, none, B, none, none, none, ha, hlt, h])
      return none
    let get ← mkAppM ``getElem! #[e, k]
    if let some l := litArray? e then
      unless lk.terms.isEmpty do return none
      let some r := l[lk.const]? | return none
      return some (r, ← mkExpectedTypeHint (← mkEqRefl r) (← mkEq get r))
    return some (get, ← mkEqRefl get)

/-! ## Reads of what is known, computed -/

/-- The result of a simp procedure: nothing if the term does not change. -/
def stepOf (e : Expr) (r : Option (Expr × Expr)) : SimpM Simp.Step := do
  let some (x, pf) := r | return .continue
  if x == e then return .continue
  return .visit { expr := x, proof? := some (← mkExpectedTypeHint pf (← mkEq e x)) }

/-- A simp procedure that fails (a proof it does not find) leaves the term as it is, instead of failing
the whole step. -/
def orLeave (x : SimpM Simp.Step) : SimpM Simp.Step := do
  try x catch _ => return .continue

/-- The bits a read takes from a slice of a cell the run knows (`Slice.readBits`). -/
simproc ↓ [check_run_simp, check_close] layoutReadBits (Slice.readBits _ _) := fun e => orLeave do
  if Exec.isClosed e then return .continue
  let some (c, p, _) ← slicePartsR? (e.getArg! 0) | return .continue
  stepOf e (← cutCell c p (← mkAppM ``HAdd.hAdd #[p, e.getArg! 1]) false)

/-- `Array.extract` of the bits or references of a cell the run knows, or of a concatenation. -/
simproc ↓ [check_run_simp, check_close] layoutExtract (Array.extract _ _ _) := fun e => orLeave do
  if Exec.isClosed e then return .continue
  let_expr Array.extract _ a i j := e | return .continue
  let a ← instantiateMVars a
  if a.isAppOfArity ``Cell.bits 1 then return ← stepOf e (← cutCell a.appArg! i j false)
  if a.isAppOfArity ``Cell.refs 1 then return ← stepOf e (← cutCell a.appArg! i j true)
  -- (all the bits of a field whose length a hypothesis says)
  let whole ← if a.isFVar then
      pure ((← linOf i).isZero && ((← linOf j).sub? (← linOf (← sizeOf a).1)).isSome)
    else pure false
  unless whole || a.isAppOfArity ``HAppend.hAppend 6 || a.isAppOfArity ``Addr.bits 1 || a.isAppOfArity ``natToBits 2 do
    return .continue
  stepOf e (← cut a i j)

/-- The length of the bits or references of a cell the run knows, of a concatenation, of bits whose
length a hypothesis gives, and of a closed array (`#[...]`, the prefix `SDBEGINS` compares), as a
literal or a linear term: one form however the run wrote it. -/
simproc ↓ [check_run_simp, check_close] layoutSize (Array.size _) := fun e => orLeave do
  let_expr Array.size _ a := e | return .continue
  let a ← instantiateMVars a
  if Exec.isClosed a then
    if let some l := litArray? a then
      let n := mkNatLit l.length
      return .done { expr := n, proof? := some (← mkExpectedTypeHint (← mkEqRefl n) (← mkEq e n)) }
    if a.isAppOfArity ``Slice.readBits 2 then return ← Exec.groundNat e
    return .continue
  if a.isAppOfArity ``Cell.bits 1 then return ← stepOf e (← sizeCell a.appArg! false)
  if a.isAppOfArity ``Cell.refs 1 then return ← stepOf e (← sizeCell a.appArg! true)
  unless a.isAppOfArity ``HAppend.hAppend 6 || a.isAppOfArity ``Addr.bits 1 || a.isAppOfArity ``Array.extract 4 ||
    a.isFVar do return .continue
  stepOf e (some (← sizeOf a))

theorem bitsRemaining_eq {c : Cell} {p r n m : Nat} (h : c.bits.size = n) (hm : n - p = m) :
    (⟨c, p, r⟩ : Slice).bitsRemaining = m := by subst h hm; rfl

theorem refsRemaining_eq {c : Cell} {p r n m : Nat} (h : c.refs.size = n) (hm : n - r = m) :
    (⟨c, p, r⟩ : Slice).refsRemaining = m := by subst h hm; rfl

/-- `n - p` for linear terms, when every coefficient of `p` is at most that of `n`: `m` and the proof. -/
def linSub? (n p : Expr) : MetaM (Option (Expr × Expr)) := do
  let some d := (← linOf n).sub? (← linOf p) | return none
  let m ← d.toExpr
  return some (m, ← linEq (← mkAppM ``HSub.hSub #[n, p]) m)

/-- The bits a slice of a cell the run knows has left (`ENDS`, `SEMPTY`, `SBITS`). -/
simproc ↓ [check_run_simp, check_close] layoutBitsLeft (Slice.bitsRemaining _) := fun e => orLeave do
  if Exec.isClosed e then return .continue
  let some (c, p, r) ← slicePartsR? e.appArg! | return .continue
  let some (n, hn) ← sizeCell c false | return .continue
  let some (m, hm) ← linSub? n p | return .continue
  stepOf e (some (m, ← mkAppOptM ``bitsRemaining_eq #[c, p, r, n, m, hn, hm]))

/-- The references a slice of a cell the run knows has left. -/
simproc ↓ [check_run_simp, check_close] layoutRefsLeft (Slice.refsRemaining _) := fun e => orLeave do
  if Exec.isClosed e then return .continue
  let some (c, p, r) ← slicePartsR? e.appArg! | return .continue
  let some (n, hn) ← sizeCell c true | return .continue
  let some (m, hm) ← linSub? n r | return .continue
  stepOf e (some (m, ← mkAppOptM ``refsRemaining_eq #[c, p, r, n, m, hn, hm]))

/-- `a - b` of linear terms (positions, lengths). -/
simproc [check_run_simp, check_close] layoutSub (@HSub.hSub Nat Nat Nat _ _ _) := fun e => orLeave do
  if Exec.isClosed e then return .continue
  let r ← linSub? (e.getArg! 4) (e.getArg! 5)
  stepOf e r

theorem le_cancel {a b a' b' k : Nat} (ha : a = k + a') (hb : b = k + b') : (a ≤ b) = (a' ≤ b') := by
  subst ha hb; exact propext ⟨fun h => by omega, fun h => by omega⟩

theorem eq_cancel {a b a' b' k : Nat} (ha : a = k + a') (hb : b = k + b') : (a = b) = (a' = b') := by
  subst ha hb; exact propext ⟨fun h => by omega, fun h => by omega⟩

/-- The common part of two linear terms. -/
def Lin.common (a b : Lin) : Lin :=
  { const := min a.const b.const
    terms := a.terms.filterMap fun (e, k) =>
      match b.terms.find? (·.1 == e) with
      | some (_, m) => some (e, min k m)
      | none => none }

/-- `a ≤ b` or `a = b` over `Nat` with the common part of both sides taken away (`cancel` the lemma): the
bounds of the reads of a cell however the positions were written (`267 + 64 ≤ 267 + rest.size` as
`64 ≤ rest.size`). -/
def cancelNat (e a b : Expr) (cancel : Name) (mk : Expr → Expr → MetaM Expr) : SimpM Simp.Step := do
  if Exec.isClosed e then return .continue
  let la ← linOf a
  let lb ← linOf b
  if cancel == ``le_cancel && (lb.sub? la).isSome then
    return .done { expr := mkConst ``True, proof? := some (← mkAppM ``eq_true #[← linLe a b]) }
  let k := la.common lb
  if k.isZero then return .continue
  let some a' := la.sub? k | return .continue
  let some b' := lb.sub? k | return .continue
  let kE ← k.toExpr
  let aE ← a'.toExpr
  let bE ← b'.toExpr
  let ha ← linEq a (← mkAppM ``HAdd.hAdd #[kE, aE])
  let hb ← linEq b (← mkAppM ``HAdd.hAdd #[kE, bE])
  let r ← mk aE bE
  if r == e then return .continue
  return .visit { expr := r, proof? := some (← mkExpectedTypeHint (← mkAppM cancel #[ha, hb]) (← mkEq e r)) }

simproc [check_run_simp, check_close] layoutLe (@LE.le Nat _ _ _) := fun e => orLeave do
  cancelNat e (e.getArg! 2) (e.getArg! 3) ``le_cancel fun a b => mkAppM ``LE.le #[a, b]

simproc [check_run_simp, check_close] layoutEq (@Eq Nat _ _) := fun e => orLeave do
  cancelNat e (e.getArg! 1) (e.getArg! 2) ``eq_cancel mkEq

/-- `a[k]!` for the references of a cell the run knows or a concatenation. -/
simproc ↓ [check_run_simp, check_close] layoutGet (@GetElem?.getElem! (Array _) Nat _ _ _ _ _ _) := fun e => orLeave do
  if Exec.isClosed e then return .continue
  unless e.isAppOfArity ``GetElem?.getElem! 8 do return .continue
  let a ← instantiateMVars (e.getArg! 6)
  let k := e.getArg! 7
  if a.isAppOfArity ``Cell.refs 1 then
    let some (b, hb) ← partsOf? a.appArg! true | return .continue
    let some (x, h) ← getAt b k | return .continue
    let f ← withLocalDeclD `x (← inferType b) fun x => do mkLambdaFVars #[x] (← mkAppM ``getElem! #[x, k])
    return ← stepOf e (some (x, ← mkEqTrans (← mkCongrArg f hb) h))
  unless a.isAppOfArity ``HAppend.hAppend 6 do return .continue
  stepOf e (← getAt a k)

/-- `n % k` with `n < k` known: a number read back from the bits it was stored in (`Spec.bitsToNat_natToBits`). -/
simproc [check_close] layoutMod (@HMod.hMod Nat Nat Nat _ _ _) := fun e => orLeave do
  if Exec.isClosed e then return .continue
  let p ← mkAppM ``LT.lt #[e.getArg! 4, e.getArg! 5]
  let h? ← match ← decideByHyps p with
    | some (b, h) => pure (if b then some h else none)
    | none => omegaLinked? p
  let some h := h? | return .continue
  return .visit { expr := e.getArg! 4, proof? := some (← mkAppM ``Nat.mod_eq_of_lt #[h]) }

/-- `bitsToNat` of literal bits. -/
simproc [check_run_simp, check_close] layoutBitsToNat (bitsToNat _) := fun e => orLeave do
  unless (litArray? e.appArg!).isSome && Exec.isClosed e do return .continue
  Exec.groundNat e

theorem loadIntValue_unsigned (b : BitString) : Spec.loadIntValue true b = (bitsToNat b : Int) := rfl
theorem loadIntValue_signed (b : BitString) : Spec.loadIntValue false b = bitsToIntSignedTwos b := rfl

/-- The number `LDUX`, `PLDU`, `LDI` read (`Spec.loadIntValue`), in the forms the splits know: unsigned, always;
signed, of a read of an unknown part. -/
simproc [check_run_simp, check_close] layoutLoadInt (Spec.loadIntValue _ _) := fun e => orLeave do
  let b := (← instantiateMVars e.appArg!).consumeMData
  if (e.getArg! 0).isConstOf ``Bool.true then
    return .visit { expr := (← inferType (← mkAppM ``loadIntValue_unsigned #[b])).appArg!,
                    proof? := some (← mkAppM ``loadIntValue_unsigned #[b]) }
  if (e.getArg! 0).isConstOf ``Bool.false && (b.isAppOfArity ``twosBits 2 ||
      (b.isAppOfArity ``Array.extract 4 && (b.getArg! 1).isFVar)) then
    return .visit { expr := mkApp (mkConst ``bitsToIntSignedTwos) b,
                    proof? := some (← mkAppM ``loadIntValue_signed #[b]) }
  return .continue

/-- Whether bits `p`, `p + 1`, `p + 2` of the cell are `100` (with the proof), and 267 bits from `p` on
are there (with the proof). -/
def stdTag? (c p : Expr) : MetaM (Option (Expr × Expr × Lin)) := do
  let some (r, h) ← cutCell c p (← mkAppM ``HAdd.hAdd #[p, mkNatLit 3]) false | return none
  let some [x, y, z] := litArray? r | return none
  unless x.isConstOf ``Bool.true && y.isConstOf ``Bool.false && z.isConstOf ``Bool.false do return none
  let some (n, hn) ← sizeCell c false | return none
  let some more := (← linOf n).sub? ((← linOf p).add { const := 267 }) | return none
  return some (h, hn, more)

/-- `LDSTDADDR` where the bits of the slice are known to start with `100` and to be long enough. -/
simproc ↓ [check_run_simp] layoutSkipStd (Slice.skipStdMessageAddr _) := fun e => orLeave do
  if Exec.isClosed e then return .continue
  let some (c, p, r) ← slicePartsR? e.appArg! | return .continue
  let some (h, hn, _) ← stdTag? c p | return .continue
  let q ← ((← linOf p).add { const := 267 }).toExpr
  let q0 ← mkAppM ``HAdd.hAdd #[p, mkNatLit 267]
  let hle ← mkEqMPR (← mkCongrArg (← mkAppM ``LE.le #[q0]) hn) (← linLe q0 (← inferType hn).appArg!)
  let pf ← mkAppOptM ``skipStd_ok #[c, p, r, h, hle]
  let okOf (q : Expr) : MetaM Expr := mkAppOptM ``Except.ok #[mkConst ``Excno, none, mkApp3 (mkConst ``Slice.mk) c q r]
  let f ← withLocalDeclD `x (mkConst ``Nat) fun x => do mkLambdaFVars #[x] (← okOf x)
  let x ← okOf q
  stepOf e (some (x, ← mkEqTrans pf (← mkCongrArg f (← linEq q0 q))))

/-- The field of the known bits `e` that starts at `lp`. -/
def fieldAt? (e : Expr) (lp : Lin) : (fuel : Nat := 64) → MetaM (Option Expr)
  | 0 => return none
  | fuel + 1 => do
    if e.isAppOfArity ``HAppend.hAppend 6 then
      let (a, _) ← sizeOf (e.getArg! 4)
      if let some lp' := lp.sub? (← linOf a) then return ← fieldAt? (e.getArg! 5) lp' fuel
      return ← fieldAt? (e.getArg! 4) lp fuel
    return if lp.isZero then some e else none

/-- A proof of `MsgAddrOk gv a` for a field `a`: an address the run read (a hypothesis), one an
invariant states (`MsgAddr.Valid`), a standard address. -/
def msgAddrOk? (gv a : Expr) : MetaM (Option Expr) := do
  if a.isAppOfArity ``Addr.bits 1 then return some (← mkAppM ``Addr.msgAddrOk #[a.appArg!, gv])
  -- `addr_none$00`
  if let some [x, y] := litArray? a then
    if x.isConstOf ``Bool.false && y.isConstOf ``Bool.false then return some (← mkAppM ``MsgAddrOk.none #[gv])
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``MsgAddrOk 2 && ty.appArg! == a && ty.appFn!.appArg! == gv then return some d.toExpr
    if ty.isAppOfArity ``Contracts.Storage.MsgAddr.Valid 1 && ty.appArg! == a then
      return some (← mkAppM ``MsgAddrOk.of_valid #[d.toExpr, gv])
  return none

/-- `q ≤ n` for the size `n` of the bits of a cell (`hn : c.bits.size = n`). -/
def leSizeCell (q n hn : Expr) : MetaM Expr := do
  mkEqMPR (← mkCongrArg (← mkAppM ``LE.le #[q]) hn) (← linLe q n)

/-- `LDMSGADDR` where the bits of the slice are known to be an address: a field the run read as one or
an invariant states as one, or bits that start with `100`. -/
simproc ↓ [check_run_simp] layoutSkipMsg (Slice.skipMessageAddr _ _) := fun e => orLeave do
  if Exec.isClosed e then return .continue
  let gv := e.appArg!
  let some (c, p, r) ← slicePartsR? (e.getArg! 0) | return .continue
  let some (bs, _) ← partsOf? c false | return .continue
  let some (n, hn) ← sizeCell c false | return .continue
  let lp ← linOf p
  if let some a ← fieldAt? bs lp then
    if let some ha ← msgAddrOk? gv a then
      let (s, hs) ← sizeOf a
      let q ← (lp.add (← linOf s)).toExpr
      let some (a', h) ← cutCell c p q false | return .continue
      if a' == a then
        let q0 ← mkAppM ``HAdd.hAdd #[p, s]
        let f ← withLocalDeclD `x (mkConst ``Nat) fun x => do mkLambdaFVars #[x] (← mkAppM ``HAdd.hAdd #[p, x])
        let hq ← mkEqTrans (← linEq q q0) (← mkEqSymm (← mkCongrArg f hs))
        let pf ← mkAppOptM ``skipMsg_ok #[c, a, gv, p, q, r, ha, h, hq, ← leSizeCell q n hn]
        let x ← mkAppOptM ``Except.ok #[mkConst ``Excno, none, mkApp3 (mkConst ``Slice.mk) c q r]
        return ← stepOf e (some (x, pf))
  let some (h, hn, _) ← stdTag? c p | return .continue
  let q ← (lp.add { const := 267 }).toExpr
  let q0 ← mkAppM ``HAdd.hAdd #[p, mkNatLit 267]
  let pf ← mkAppOptM ``skipMsg_std #[c, p, r, gv, h, ← leSizeCell q0 (← inferType hn).appArg! hn]
  let okOf (q : Expr) : MetaM Expr := mkAppOptM ``Except.ok #[mkConst ``Excno, none, mkApp3 (mkConst ``Slice.mk) c q r]
  let f ← withLocalDeclD `x (mkConst ``Nat) fun x => do mkLambdaFVars #[x] (← okOf x)
  stepOf e (some (← okOf q, ← mkEqTrans pf (← mkCongrArg f (← linEq q0 q))))

/-- `STSTDADDR` of such an address: valid. -/
simproc ↓ [check_run_simp] layoutValidStd (isValidStdMsgAddr _) := fun e => orLeave do
  if Exec.isClosed e then return .continue
  let some (c, p, r) ← slicePartsR? e.appArg! | return .continue
  let some (h, hn, more) ← stdTag? c p | return .continue
  unless more.isZero do return .continue
  let some (m, hm) ← sizeCell c true | return .continue
  unless ((← linOf r).sub? (← linOf m)).isSome do return .continue
  let q0 ← mkAppM ``HAdd.hAdd #[p, mkNatLit 267]
  let hs ← mkEqTrans hn (← linEq (← inferType hn).appArg! q0)
  let hr ← mkEqMPR (← mkCongrArg (← withLocalDeclD `x (mkConst ``Nat) fun x => do
    mkLambdaFVars #[x] (← mkAppM ``LE.le #[x, r])) hm) (← linLe m r)
  stepOf e (some (mkConst ``Bool.true, ← mkAppOptM ``isValidStd #[c, p, r, h, hs, hr]))

/-- `Cell.mkOrdinary` of cut bits and references. -/
def mkOrdinaryCut (c p q r s : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (b, hb) ← cutCell c p q false | return none
  -- (no reference between two equal positions, whether the run knows the references or not)
  let some (rs, hr) ← if r == s then do
      let refs := mkApp (mkConst ``Cell.refs) c
      let z ← mkAppOptM ``List.toArray #[mkConst ``Cell, ← mkAppOptM ``List.nil #[mkConst ``Cell]]
      pure (some (z, ← mkAppM ``cut_none #[refs, ← mkAppM ``Nat.le_refl #[r]]))
    else cutCell c r s true | return none
  let pf ← mkAppM ``congr #[← mkCongrArg (mkConst ``Cell.mkOrdinary) hb, hr]
  return some (mkApp2 (mkConst ``Cell.mkOrdinary) b rs, pf)

/-- The slice between two positions of a cell the run knows (the address `LDSTDADDR` pushes). -/
simproc ↓ [check_run_simp, check_close] layoutPrefix (Slice.prefixCell _ _) := fun e => orLeave do
  if Exec.isClosed e then return .continue
  let some (c, p, r) ← slicePartsR? (e.getArg! 0) | return .continue
  let some (c', q, s) ← slicePartsR? (e.getArg! 1) | return .continue
  unless c == c' do return .continue
  stepOf e (← mkOrdinaryCut c p q r s)

/-- What a slice of a cell the run knows leaves (`STSLICE` of it). -/
simproc ↓ [check_run_simp, check_close] layoutRest (Slice.toCellRemaining _) := fun e => orLeave do
  if Exec.isClosed e then return .continue
  let some (c, p, r) ← slicePartsR? e.appArg! | return .continue
  unless (← partsOf? c false).isSome && (← partsOf? c true).isSome do return .continue
  -- the ends as the sizes of the known parts
  let some (n, hn) ← sizeCell c false | return .continue
  let some (m, hm) ← sizeCell c true | return .continue
  let some (b, hb) ← cutCell c p n false | return .continue
  let some (rs, hr) ← cutCell c r m true | return .continue
  let toEnd (proj : Name) (i h : Expr) : MetaM Expr := do
    let f ← withLocalDeclD `x (mkConst ``Nat) fun x => do
      mkLambdaFVars #[x] (← mkAppM ``Array.extract #[mkApp (mkConst proj) c, i, x])
    mkCongrArg f h
  let hb ← mkEqTrans (← toEnd ``Cell.bits p hn) hb
  let hr ← mkEqTrans (← toEnd ``Cell.refs r hm) hr
  let pf ← mkAppM ``congr #[← mkCongrArg (mkConst ``Cell.mkOrdinary) hb, hr]
  stepOf e (some (mkApp2 (mkConst ``Cell.mkOrdinary) b rs, pf))

/-- The bits of a cell written out. -/
@[check_run_simp, check_close] theorem mkOrdinary_bits (b : BitString) (r : Array Cell) :
    (Cell.mkOrdinary b r).bits = b := id rfl

/-- `addr_none$00` as `STOPTSTDADDR` stores it. -/
@[check_run_simp, check_close] theorem replicate_two_false : Array.replicate 2 false = #[false, false] := id rfl

/-- Its references. -/
@[check_run_simp, check_close] theorem mkOrdinary_refs (b : BitString) (r : Array Cell) :
    (Cell.mkOrdinary b r).refs = r := id rfl

/-- The bits of a cell the run knows by a hypothesis, at the end of a path (the data left as it was): as
the invariant said them, not as the run read them. -/
simproc [check_close] layoutBits (Cell.bits _) := fun e => orLeave do
  unless e.appArg!.isFVar do return .continue
  stepOf e (← partsOf? e.appArg! false (first := true))

/-- Its references. -/
simproc [check_close] layoutRefs (Cell.refs _) := fun e => orLeave do
  unless e.appArg!.isFVar do return .continue
  stepOf e (← partsOf? e.appArg! true (first := true))

theorem mkOrdinary_special (b : BitString) (r : Array Cell) : (Cell.mkOrdinary b r).special = false := id rfl

attribute [check_close] Layout.Starts Layout.Is Layout.At Layout.Exactly Layout.bitsOf Layout.refsOf Layout.OkAll
  Option.getD_some mkOrdinary_special and_true true_and
  Layout.enc_uint Layout.enc_int Layout.enc_stdAddr Layout.enc_optStdAddr_some Layout.enc_optStdAddr_none
  Layout.enc_msgAddr Layout.enc_coins Layout.enc_raw Layout.enc_ref Layout.enc_dict_some Layout.enc_dict_none
  Layout.refs_uint Layout.refs_int Layout.refs_stdAddr Layout.refs_optStdAddr Layout.refs_msgAddr Layout.refs_coins
  Layout.refs_raw Layout.refs_ref Layout.refs_dict_some Layout.refs_dict_none
  Layout.ok_uint Layout.ok_int Layout.ok_stdAddr Layout.ok_optStdAddr_some Layout.ok_optStdAddr_none
  Layout.ok_msgAddr Layout.ok_coins Layout.ok_raw Layout.ok_ref Layout.ok_dict

/-! ## A read of the rest that succeeds splits it -/

/-- The last goal `goalReads` looked at, and its answer. -/
initialize goalReadsLast : IO.Ref (Expr × Bool) ← IO.mkRef (default, false)

/-- Whether a step of the layouts may have something to do at the goal `t`: it holds a read of a cell or of bits
the run has as variables, or a field that may be there or not. One look for all these steps: most goals, a
run between two reads, hold none. -/
def goalReads (t : Expr) : MetaM Bool := do
  let (t0, r) ← goalReadsLast.get
  if ptrEq t0 t then return r
  let r := (t.find? fun x =>
    if !x.isApp then false else
    match x.getAppFn with
    | .const n _ =>
      if n == ``Slice.readBits then x.getAppNumArgs == 2
      else if n == ``Array.extract then x.getAppNumArgs == 4 && !(x.getArg! 1).isAppOf ``Array.push
      else if n == ``Slice.skipMessageAddr || n == ``Slice.skipStdMessageAddr then true
      else if n == ``GetElem?.getElem! then x.getAppNumArgs == 8 && ((x.getArg! 6).isFVar ||
        ((x.getArg! 6).isAppOfArity ``Cell.refs 1 && (x.getArg! 6).appArg!.isFVar))
      else (n == ``Field.enc || n == ``Field.refs) && x.getAppNumArgs == 1
    | _ => false).isSome
  goalReadsLast.set (t, r)
  return r
where
  ptrEq (a b : Expr) : Bool := unsafe (ptrAddrUnsafe a == ptrAddrUnsafe b)

/-- The tail `b` of the known bits `e = A ++ b` when it starts at `p`: `A`, `b` and the proof. -/
def tailAt? (e : Expr) (lp : Lin) : (fuel : Nat := 64) → MetaM (Option (Expr × Expr × Expr))
  | 0 => return none
  | fuel + 1 => do
    if e.isFVar then
      unless lp.isZero do return none
      let α ← elemType e
      let z ← mkAppOptM ``List.toArray #[α, ← mkAppOptM ``List.nil #[α]]
      return some (z, e, ← mkAppM ``tail_self #[e])
    if e.isAppOfArity ``HAppend.hAppend 6 then
      let S := e.getArg! 4
      let (a, _) ← sizeOf S
      let some lp' := lp.sub? (← linOf a) | return none
      let some (A, b, h) ← tailAt? (e.getArg! 5) lp' fuel | return none
      return some (← mkAppM ``HAppend.hAppend #[S, A], b, ← mkAppOptM ``tail_cons #[none, S, none, none, none, h])
    return none

/-- The known bits `e = A ++ B` cut at `lp`, the start of a part (not the end of all): `A`, `B` and the proof. -/
def splitAt? (e : Expr) (lp : Lin) : (fuel : Nat := 64) → MetaM (Option (Expr × Expr × Expr))
  | 0 => return none
  | fuel + 1 => do
    if lp.isZero then
      let α ← elemType e
      let z ← mkAppOptM ``List.toArray #[α, ← mkAppOptM ``List.nil #[α]]
      return some (z, e, ← mkAppM ``tail_self #[e])
    if e.isAppOfArity ``HAppend.hAppend 6 then
      let S := e.getArg! 4
      let (a, _) ← sizeOf S
      let some lp' := lp.sub? (← linOf a) | return none
      let some (A, b, h) ← splitAt? (e.getArg! 5) lp' fuel | return none
      return some (← mkAppM ``HAppend.hAppend #[S, A], b, ← mkAppOptM ``tail_cons #[none, S, none, none, none, h])
    return none

/-- The variable of the known bits `e` that `lp` is inside of, and the offset in it (not 0): a part the
code passed without reading (`SDSKIPFIRST`). -/
def insideTail? (e : Expr) (lp : Lin) : (fuel : Nat := 64) → MetaM (Option (Expr × Expr))
  | 0 => return none
  | fuel + 1 => do
    if e.isFVar then
      if lp.isZero then return none
      return some (e, ← lp.toExpr)
    if e.isAppOfArity ``HAppend.hAppend 6 then
      let (a, _) ← sizeOf (e.getArg! 4)
      let some lp' := lp.sub? (← linOf a) | return none
      return ← insideTail? (e.getArg! 5) lp' fuel
    return none

/-- The hypotheses that mention `x`, as facts for `omega`. -/
def factsAbout (x : Expr) : MetaM (List Expr) := do
  let mut facts := []
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if (ty.find? (· == x)).isNone then continue
    unless ← isProp ty do continue
    facts := d.toExpr :: facts
  return facts

/-- `n ≤ b.size` from the hypotheses. -/
def leSize? (n b : Expr) : MetaM (Option Expr) := do
  let s ← mkAppM ``Array.size #[b]
  let p ← mkAppM ``LE.le #[n, s]
  let facts ← factsAbout s
  if facts.isEmpty then return none
  try return some (← linProof p facts)
  catch _ => return none

/-- The simp set of the clean-up after a split: the reads of the new parts computed. -/
syntax "layout_simp" " [" Lean.Parser.Tactic.simpArg,* "]" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| layout_simp [$args,*] $[$loc]?) => `(tactic| simp only [layoutReadBits, layoutExtract, layoutSize,
      layoutGet, layoutBitsLeft, layoutRefsLeft, layoutSub, layoutLe, layoutEq, arrayLitGetElem,
      layoutBitsToNat, layoutMod, layoutLoadInt, layoutSkipStd, layoutSkipMsg, layoutPrefix, layoutRest, Spec.bitsToNat_natToBits,
      Nat.reducePow, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLeDiff, Nat.zero_add, Nat.add_zero,
      Array.empty_append, Array.append_empty, Array.append_assoc, if_true, if_false, reduceIte, true_and,
      and_true, Bool.false_eq_true, $args,*] $[$loc]?)

/-- After `b` was split: the hypotheses that mention the new parts and are not the equations of a
cell's bits or references, simplified (a bound that says nothing any more goes away). -/
def cleanHyps (g : MVarId) (vars : Array FVarId) (reads : Array Expr := #[]) : TacticM MVarId := do
  let mut g := g
  let names ← g.withContext do
    let mut r : Array FVarId := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      unless ← isProp ty do continue
      unless vars.any ty.containsFVar do continue
      unless (ty.find? fun x => x.isAppOf ``Array.size || x.isAppOf ``Array.extract).isSome do continue
      if let some (_, lhs, _) := ty.eq? then
        if lhs.isAppOf ``Cell.bits || lhs.isAppOf ``Cell.refs then continue
        -- (the length of a part, which the reads use: simplified by itself it would say nothing)
        if lhs.isAppOfArity ``Array.size 2 && lhs.appArg!.isFVar then continue
      r := r.push d.fvarId
    pure r
  for h in names do
    let gs ← g.withContext do
      let some d := (← getLCtx).find? h | return [g]
      -- (under a name of its own while it is simplified: another may have the same)
      let name := d.userName
      let id := mkIdent `hcleaned
      let g ← g.rename h `hcleaned
      Tactic.run g do
        let args ← reads.mapM fun r => do
          `(Lean.Parser.Tactic.simpLemma| $(← Term.exprToSyntax r):term)
        evalTactic (← `(tactic| try layout_simp [$args,*] at $id:ident))
        -- nothing left of it
        withMainContext do
          if let some d := (← getLCtx).findFromUserName? id.getId then
            if (← instantiateMVars d.type).isConstOf ``True then replaceMainGoal [← (← getMainGoal).tryClear d.fvarId]
            else replaceMainGoal [← (← getMainGoal).rename d.fvarId name]
    match gs with
    | [g'] => g := g'
    | _ => return g
  return g

/-- A term `t` rewritten to `t'` in the goal, by the proof `h : t = t'`. -/
def replaceTerm (g : MVarId) (h : Expr) : MetaM MVarId := g.withContext do
  let r ← g.rewrite (← g.getType) h
  g.replaceTargetEq r.eNew r.eqProof

/-- An upper bound of a linear term from hypotheses `atom < k` with literals: `2 ^ ...` of a width that
is not a literal (`LDGRAMS`) is below a literal power. -/
def upperBound? (l : Lin) : MetaM (Option Nat) := do
  let mut r := l.const
  for (e, k) in l.terms do
    let mut best : Option Nat := none
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOfArity ``LT.lt 4 && ty.getArg! 2 == e then
        if let some m := (ty.getArg! 3).nat? <|> (ty.getArg! 3).rawNatLit? then
          best := some (min (best.getD (m - 1)) (m - 1))
    let some b := best | return none
    r := r + k * b
  return some r

/-- The simplification of the goal after a split, with the equation of the read. -/
def cleanGoal (reads : Array Expr) : TacticM Unit := withMainContext do
  let args ← reads.mapM fun r => do `(Lean.Parser.Tactic.simpLemma| $(← Term.exprToSyntax r):term)
  evalTactic (← `(tactic| try layout_simp [$args,*]))

theorem lt_pow_of_le {x n m : Nat} (h : x < 2 ^ n) (hn : n ≤ m) : x < 2 ^ m :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hn)

/-- How a read uses the first `n` bits of the rest. -/
inductive ReadKind where
  | uint | int | flag | raw
  deriving BEq

/-- Splits `b` (a variable) by `pf : ∃ x b', b = x ++ b' ∧ ...`: the new goal, the parts, and the facts
after the equation. -/
def splitBy (g : MVarId) (pf : Expr) (names : List Name) : MetaM (MVarId × Array FVarId × Array FVarId) := do
  let (h, g1) ← g.withContext do
    let (h, g1) ← (← g.assert `hsplit (← inferType pf) pf).intro1P
    -- (a hypothesis itself is replaced)
    return (h, ← if pf.isFVar then g1.tryClear pf.fvarId! else pure g1)
  let #[s1] ← g1.cases h #[{ varNames := [names[0]!, `h] }] | throwError "splitBy"
  let #[s2] ← s1.mvarId.cases s1.fields[1]!.fvarId! #[{ varNames := [names[1]!, `h] }] | throwError "splitBy"
  let mut g := s2.mvarId
  let mut h := s2.fields[1]!.fvarId!
  let x := (s1.fields[0]!.applyFVarSubst s2.subst).fvarId!
  let b' := s2.fields[0]!.fvarId!
  let mut facts := #[]
  for _ in [0:8] do
    let ty ← g.withContext do whnfR (← instantiateMVars (← h.getType))
    unless ty.isAppOfArity ``And 2 do break
    let #[s] ← g.cases h #[{ varNames := [`h, `h] }] | throwError "splitBy"
    g := s.mvarId
    facts := facts.push s.fields[0]!.fvarId!
    h := s.fields[1]!.fvarId!
  facts := facts.push h
  return (g, #[x, b'], facts)

/-- The bounds of the atoms of a linear term. -/
def atomFacts (l : Lin) : MetaM (List Expr) := do
  let mut r := []
  for (e, _) in l.terms do r := r ++ (← factsAbout e)
  return r

/-- `b` split after its first `n` bits, which the code passes without reading them. -/
def splitRaw (g : MVarId) (b n hle : Expr) : TacticM Unit := g.withContext do
  let pf ← mkAppM ``split_raw #[b, n, hle]
  let (g', vs, facts) ← splitBy g pf [`field, `rest]
  let g' ← subst g' facts[0]!
  replaceMainGoal [← cleanHyps g' vs]
  cleanGoal #[]

/-- The conditions of the path that say what bits read are: the read, the literal bits and the proof, those
of a conjunction too. -/
def litHyps : MetaM (Array (Expr × Expr × Expr)) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let mut todo := [(d.toExpr, ← instantiateMVars d.type, 8)]
    while !todo.isEmpty do
      let (h, ty, fuel) := todo.head!
      todo := todo.tail!
      if fuel > 0 && ty.isAppOfArity ``And 2 then
        todo := (← mkAppM ``And.left #[h], ty.getArg! 0, fuel - 1) :: (← mkAppM ``And.right #[h], ty.getArg! 1, fuel - 1) :: todo
      else if let some (_, a, b) := ty.eq? then
        if (litArray? b).isSome && (a.isAppOfArity ``Array.extract 4 || a.isAppOfArity ``Slice.readBits 2) then
          out := out.push (a, b, h)
  return out

/-- Whether the literal bits `l` are the tag `100` of a standard address without anycast. -/
def isStdTag (l : Expr) : Bool :=
  match litArray? l with
  | some [x, y, z] => x.isConstOf ``Bool.true && y.isConstOf ``Bool.false && z.isConstOf ``Bool.false
  | _ => false

/-- A read that a condition of the path says the first bits of: 267 bits of a rest that starts with `100`, or
of any other slice (of a message), are an address (`LDSTDADDR`); a rest whose first bits are known starts
with them. `true` if the goal was changed. -/
def splitKnownTag : TacticM Bool := withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let hyps ← litHyps
  for (r, l, h) in hyps do
    unless isStdTag l do continue
    if r.isAppOfArity ``Array.extract 4 then
      let b := r.getArg! 1
      unless b.isFVar && (r.getArg! 2).nat? == some 0 && (← hypOf? ``Array.size b).isNone do continue
      let some hle ← leSize? (mkNatLit 267) b | continue
      let (g', vs, facts) ← splitBy g (← mkAppM ``split_addr #[b, h, hle]) [`addr, `rest]
      let g' ← subst g' facts[0]!
      replaceMainGoal [← cleanHyps g' vs]
      cleanGoal #[]
      return true
    else
      let s := r.getArg! 0
      let some e := t.find? (fun x => x.isAppOfArity ``Slice.readBits 2 && x.getArg! 0 == s && (x.getArg! 1).nat? == some 267)
        | continue
      let some (c, p, _) ← slicePartsR? s | continue
      let size ← mkAppM ``Array.size #[mkApp (mkConst ``Cell.bits) c]
      let hle ← try linProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[p, mkNatLit 267], size]) (← factsAbout size)
        catch _ => continue
      let pf ← mkAppM ``readBits_addr #[s, h, ← mkExpectedTypeHint hle (← mkAppM ``LE.le
        #[← mkAppM ``HAdd.hAdd #[mkApp (mkConst ``Slice.bitPos) s, mkNatLit 267],
          ← mkAppM ``Array.size #[mkApp (mkConst ``Cell.bits) (mkApp (mkConst ``Slice.cell) s)]])]
      let (h, g1) ← (← g.assert `hstd (← inferType pf) pf).intro1P
      let #[s1] ← g1.cases h #[{ varNames := [`addr, `haddr] }] | throwError "check_layout_split: cases"
      let #[s2] ← s1.mvarId.cases s1.fields[1]!.fvarId! #[{ varNames := [`haddrBits, `haddrOk] }]
        | throwError "check_layout_split: cases"
      discard <| pure e
      replaceMainGoal [← replaceTerm s2.mvarId s2.fields[0]!]
      return true
  for (r, l, h) in hyps do
    if isStdTag l || !r.isAppOfArity ``Array.extract 4 then continue
    let b := r.getArg! 1
    unless b.isFVar && (r.getArg! 2).nat? == some 0 && (← hypOf? ``Array.size b).isNone do continue
    let some hle ← leSize? (r.getArg! 3) b | continue
    let (g', vs, facts) ← splitBy1 g (← mkAppM ``split_lit #[h, hle]) `rest
    let g' ← subst g' facts
    replaceMainGoal [← cleanHyps g' #[vs]]
    cleanGoal #[]
    return true
  return false
where
  /-- `∃ b', b = l ++ b'` taken apart. -/
  splitBy1 (g : MVarId) (pf : Expr) (n : Name) : MetaM (MVarId × FVarId × FVarId) := do
    let (h, g1) ← (← g.assert `hsplit (← inferType pf) pf).intro1P
    let #[s] ← g1.cases h #[{ varNames := [n, `h] }] | throwError "splitBy1"
    return (s.mvarId, s.fields[0]!.fvarId!, s.fields[1]!.fvarId!)

/-- A read inside a part of known length the code passed without reading (`splitRaw`), or read as bits: the part
split where the read starts, or after it; as a number if the read is of one. `true` if the goal was changed. -/
def splitField : TacticM Bool := withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let parts ← IO.mkRef (#[] : Array Expr)
  let isRead (x : Expr) := x.isAppOfArity ``Array.extract 4 && (x.getArg! 1).isFVar && (x.getArg! 0).isConstOf ``Bool
  t.forEach fun x => do
    if isRead x && !x.hasLooseBVars then parts.modify fun a => if a.contains x then a else a.push x
  for e in ← parts.get do
    let b := e.getArg! 1
    let some (n, hn) ← hypOf? ``Array.size b | continue
    -- (its bounds free of other reads)
    if ((e.getArg! 2).find? isRead).isSome || ((e.getArg! 3).find? isRead).isSome then continue
    -- where the part is cut: before the read, or at its end
    let start := (← linOf (e.getArg! 2))
    let k := if start.isZero then e.getArg! 3 else e.getArg! 2
    let some m := (← linOf n).sub? (← linOf k) | continue
    if m.isZero then continue
    let hle ← mkEqMPR (← mkCongrArg (← mkAppM ``LE.le #[k]) hn) (← linLe k n)
    let isNat := start.isZero && (t.find? fun x => x.isAppOfArity ``bitsToNat 1 && x.appArg! == e).isSome
    let pf ← mkAppM (if isNat then ``split_uint else ``split_raw) #[b, k, hle]
    let (g1, vs, facts) ← splitBy g pf [if isNat then `x else `field, `field]
    -- the length of what is left
    let sizeOfB ← g1.withContext do
      let some (_, _, rhs) := (← instantiateMVars (← facts[0]!.getType)).eq? | throwError "splitField"
      let (s, hs) ← sizeOf rhs
      -- `b.size = n` with `b` the two parts
      let e1 ← mkAppM ``congrArg #[← withLocalDeclD `x (← inferType b) fun x => do
        mkLambdaFVars #[x] (← mkAppM ``Array.size #[x]), mkFVar facts[0]!]
      let h ← mkEqTrans (← mkEqSymm (← mkEqTrans e1 hs)) hn
      let ty ← mkEq (← mkAppM ``Array.size #[mkFVar vs[1]!]) (← m.toExpr)
      let _ := s
      return (← linProof ty [h], ty)
    let (_, g2) ← (← g1.assert `hsize sizeOfB.2 sizeOfB.1).intro1P
    let g3 ← g2.withContext do
      -- the equation of the length of the whole goes, then the whole is its parts
      let g2 ← match hn with
        | .fvar h => g2.tryClear h
        | _ => pure g2
      subst g2 facts[0]!
    let hread? ← if isNat then g3.withContext do
        some <$> mkAppM ``bitsToNat_natToBits_of_lt #[mkFVar facts[1]!]
      else pure none
    let g3 ← if isNat then g3.withContext do
        let some u ← upperBound? (← linOf k) | return g3
        if u > 1100 then return g3
        let ty ← mkAppM ``LT.lt #[mkFVar vs[0]!, mkNatLit (2 ^ u)]
        let pf ← mkAppM ``lt_pow_of_le #[mkFVar facts[1]!,
          ← linProof (← mkAppM ``LE.le #[k, mkNatLit u]) (← atomFacts (← linOf k))]
        return (← (← g3.assert `hx ty (← mkExpectedTypeHint pf ty)).intro1P).2
      else pure g3
    replaceMainGoal [← cleanHyps g3 vs hread?.toArray]
    cleanGoal hread?.toArray
    return true
  return false

/-- Other fields at `lp` than those known (an invariant that names the bits only, `.raw b`, where the code reads an
address of whatever length): the bits `bs` (`hb : c.bits = bs`) from there on read anew, as a rest. The hypothesis of
the invariant stays, for the end of a path that leaves the cell as it was. Whether it was so. -/
def viewAnew (g : MVarId) (bs hb : Expr) (lp : Lin) : TacticM Bool := do
  let some (A, B, ht) ← splitAt? bs lp | return false
  if B.isFVar then return false
  let hc ← mkEqTrans hb ht
  let ty ← inferType hc
  let some (α, l, _) := ty.eq? | throwError "check_layout_split: view"
  -- (of a cell written out the bits are always those: `partsOf?` would not find the new view)
  if l.isApp && l.appArg!.isAppOfArity ``Cell.mkOrdinary 2 then return false
  let q ← withLocalDeclD `rest α fun x => do mkLambdaFVars #[x] (← mkEq l (← mkAppM ``HAppend.hAppend #[A, x]))
  let pf := mkApp4 (mkConst ``Exists.intro [1]) α q B hc
  let (h, g1) ← (← g.assert `hview (mkApp2 (mkConst ``Exists [1]) α q) pf).intro1P
  let #[s] ← g1.cases h #[{ varNames := [`rest, `hview] }] | throwError "check_layout_split: view"
  replaceMainGoal [s.mvarId]
  evalTactic (← `(tactic| simp only [Array.append_assoc, Array.empty_append] at $(mkIdent `hview):ident))
  return true

/-- `check_layout_addr`: the rest `t` after an address read, known by a hypothesis `Slice.skipMessageAddr s gv = .ok t`
(the fast step of `LDMSGADDR`), as a position in the cell of `s`, the unknown rest of its bits split after the
address. Fails if there is no such hypothesis, or nothing is known of the cell. -/
elab "check_layout_addr" : tactic => withMainContext do
  let g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, lhs, rhs) := (← instantiateMVars d.type).eq? | continue
    unless lhs.isAppOfArity ``Slice.skipMessageAddr 2 && rhs.isAppOfArity ``Except.ok 3 && rhs.appArg!.isFVar do continue
    let t := rhs.appArg!
    let some (c, p, r) ← slicePartsR? (lhs.getArg! 0) | continue
    let some (bs, hb) ← partsOf? c false | continue
    if let some (A, b, ht) ← tailAt? bs (← linOf p) then
      if (← hypOf? ``Array.size b).isSome then continue
      let (a, ha) ← sizeOf A
      let pf ← mkAppOptM ``skipMsg_ok_cases #[c, b, A, p, a, r, lhs.appArg!, t, ← mkEqTrans hb ht, ha, ← linEq p a, d.toExpr]
      let (g', vs, facts) ← splitBy g pf [`addr, `rest]
      let g' ← g'.tryClear d.fvarId
      let g' ← subst g' facts[2]!
      let g' ← subst g' facts[0]!
      replaceMainGoal [← cleanHyps g' vs]
      cleanGoal #[]
      return
    -- past bits the code did not read
    if let some (b, n) ← insideTail? bs (← linOf p) then
      if (← hypOf? ``Array.size b).isSome then continue
      if let some hle ← leSize? n b then
        splitRaw g b n hle
        return
      continue
    if ← viewAnew g bs hb (← linOf p) then return
  throwError "check_layout_addr: no address read"

/-- `check_layout_split`: a read of an unknown rest in the goal, of a cell the run knows by
hypotheses, splits the rest (the module's docstring). Fails if there is none. -/
elab "check_layout_split" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless ← goalReads t do throwError "check_layout_split: no read"
  -- an address read at the start of a rest
  let isStd (x : Expr) := (x.isAppOfArity ``Slice.skipStdMessageAddr 1 || x.isAppOfArity ``Slice.skipMessageAddr 2) &&
    !x.hasLooseBVars
  if let some e := t.find? isStd then
    let std := e.isAppOfArity ``Slice.skipStdMessageAddr 1
    if let some (c, p, r) ← slicePartsR? (e.getArg! 0) then
      if let some (bs, hb) ← partsOf? c false then
        if let some (A, b, ht) ← tailAt? bs (← linOf p) then
          if (← hypOf? ``Array.size b).isNone then
            let (a, ha) ← sizeOf A
            let hc ← mkEqTrans hb ht
            let hp ← linEq p a
            let pf ← if std then mkAppOptM ``skipStd_cases #[c, b, A, p, a, r, hc, ha, hp]
              else mkAppOptM ``skipMsg_cases #[c, b, A, p, a, r, e.appArg!, hc, ha, hp]
            let (h, g1) ← (← g.assert `hstd (← inferType pf) pf).intro1P
            let #[s1, s2] ← g1.cases h | throwError "check_layout_split: cases"
            -- no address there
            let gErr ← do
              let #[s] ← s1.mvarId.cases s1.fields[0]!.fvarId! #[{ varNames := [`e, `h] }] | throwError "check_layout_split"
              let h := s.fields[1]!.fvarId!
              let g' ← replaceTerm s.mvarId (mkFVar h)
              g'.tryClear h
            -- an address
            let gOk ← do
              let (g', vs, facts) ← splitBy s2.mvarId s2.fields[0]! [`addr, `rest]
              let g' ← replaceTerm g' (mkFVar facts[2]!)
              let g' ← g'.tryClear facts[2]!
              let g' ← subst g' facts[0]!
              cleanHyps g' vs
            replaceMainGoal [gOk, gErr]
            evalTactic (← `(tactic| all_goals dsimp only))
            return
        -- past bits the code did not read
        if let some (b, n) ← insideTail? bs (← linOf p) then
          if (← hypOf? ``Array.size b).isNone then
            if let some hle ← leSize? n b then
              splitRaw g b n hle
              return
        if ← viewAnew g bs hb (← linOf p) then return
    -- a standard address read from any other slice (of a message): the address a variable
    if std then
      let pf ← mkAppM ``skipStd_any #[e.appArg!]
      let (h, g1) ← (← g.assert `hstd (← inferType pf) pf).intro1P
      let #[s1, s2] ← g1.cases h | throwError "check_layout_split: cases"
      let gErr ← do
        let #[s] ← s1.mvarId.cases s1.fields[0]!.fvarId! #[{ varNames := [`e, `h] }] | throwError "check_layout_split"
        let h := s.fields[1]!.fvarId!
        let g' ← replaceTerm s.mvarId (mkFVar h)
        g'.tryClear h
      let #[s] ← s2.mvarId.cases s2.fields[0]!.fvarId! #[{ varNames := [`addr, `haddr] }] | throwError "check_layout_split"
      setGoals [s.mvarId]
      let h1 := mkIdent `haddrOk
      let h2 := mkIdent `haddrBits
      let h3 := mkIdent `haddrCell
      let h4 := mkIdent `haddrRead
      evalTactic (← `(tactic| obtain ⟨$h1, $h2, $h3, $h4⟩ := $(mkIdent `haddr)))
      evalTactic (← `(tactic| (try dsimp only at $h2:ident $h3:ident $h4:ident)))
      evalTactic (← `(tactic| (rw [$h4:ident]; clear $h4)))
      evalTactic (← `(tactic| (try dsimp only)))
      evalTactic (← `(tactic| (try simp only [$h3:ident])))
      evalTactic (← `(tactic| clear $h3))
      let gOk ← getGoals
      setGoals [gErr]
      evalTactic (← `(tactic| dsimp only))
      setGoals (gOk ++ (← getGoals))
      return
  -- bits whose first ones a condition of the path says
  if ← splitKnownTag then return
  if ← splitField then return
  -- bits read at the start of a rest
  let isPart (x : Expr) := x.isAppOfArity ``Array.extract 4 && (x.getArg! 1).isFVar &&
    (x.getArg! 0).isConstOf ``Bool && !x.hasLooseBVars
  let isCut (x : Expr) := isPart x && (x.getArg! 2).nat? == some 0
  let mut cuts : Array Expr := #[]
  let seen ← IO.mkRef (#[] : Array Expr)
  t.forEach fun x => do
    if isCut x then seen.modify fun a => if a.contains x then a else a.push x
  cuts := ← seen.get
  -- (bits compared with a literal in a condition not decided yet are not split: `splitKnownTag` after it)
  cuts := cuts.filter fun e => (t.find? fun x => match x.eq? with
    | some (_, l, r) => l == e && (litArray? r).isSome
    | none => false).isNone
  for e in cuts do
    let b := e.getArg! 1
    let n := e.getArg! 3
    -- a cut inside another's bound comes first
    if cuts.any (fun e' => e' != e && (n.find? (· == e')).isSome) then continue
    let isFlag := n.nat? == some 1 && (t.find? fun x => x.isAppOfArity ``GetElem?.getElem! 8 && x.getArg! 6 == e).isSome
    let hle? ← leSize? n b
    if hle?.isNone && isFlag then
      -- `LDDICT` reads its bit in the condition that asks for the reference
      let s ← mkAppM ``Array.size #[b]
      let facts ← factsAbout s
      let noBit ← mkAppM ``LT.lt #[s, mkNatLit 1]
      let known ← if facts.isEmpty then pure false else
        try discard <| linProof noBit facts; pure true catch _ => pure false
      if known then continue
      let (pos, neg) ← g.byCases (← mkAppM ``LE.le #[mkNatLit 1, s]) `hbit
      replaceMainGoal [pos.mvarId, neg.mvarId]
      return
    let some hle := hle? | continue
    -- the tag of an optional address (`LDOPTSTDADDR`): `addr_none$00` or not
    if n.nat? == some 2 && (t.find? fun x => match x.eq? with
        | some (_, l, r) => l.isAppOfArity ``bitsToNat 1 && l.appArg! == e && r.nat? == some 0
        | none => false).isSome then
      let pf ← mkAppM ``split_none #[b, hle]
      let (h, g1) ← (← g.assert `htag (← inferType pf) pf).intro1P
      let #[s1, s2] ← g1.cases h #[{ varNames := [`htag] }, { varNames := [`htag] }]
        | throwError "check_layout_split: cases"
      let #[s] ← s1.mvarId.cases s1.fields[0]!.fvarId! #[{ varNames := [`rest, `htag] }] | throwError "check_layout_split"
      let g' ← subst s.mvarId s.fields[1]!.fvarId!
      setGoals [← cleanHyps g' #[s.fields[0]!.fvarId!]]
      cleanGoal #[]
      let gs ← getGoals
      setGoals [s2.mvarId]
      withMainContext do cleanGoal #[s2.fields[0]!]
      setGoals (gs ++ (← getGoals))
      return
    let used (f : Name) := (t.find? fun x => x.isAppOfArity f 1 && x.appArg! == e).isSome
    -- (a signed read of a width that may be 0, `LDVARINT16`: the bits as they are)
    let hn? ← if used ``bitsToIntSignedTwos then
        observing? do linProof (← mkAppM ``LT.lt #[mkNatLit 0, n]) (← atomFacts (← linOf n))
      else pure none
    let kind : ReadKind :=
      if isFlag then .flag else if used ``bitsToNat then .uint else if hn?.isSome then .int else .raw
    match kind with
    | .flag =>
      let pf ← mkAppM ``split_bit #[b, hle]
      let (g', vs, facts) ← splitBy g pf [`bit, `rest]
      let g' ← subst g' facts[0]!
      let cs ← g'.cases vs[0]!
      let mut out := []
      for s in cs do out := out ++ [← cleanHyps s.mvarId (vs.map fun v => (s.subst.apply (mkFVar v)).fvarId?.getD v)]
      setGoals out
      evalTactic (← `(tactic| all_goals try layout_simp []))
    | .uint =>
      let pf ← mkAppM ``split_uint #[b, n, hle]
      let ln ← linOf n
      let (g', vs, facts) ← splitBy g pf [`x, `rest]
      let g' ← subst g' facts[0]!
      let hread ← g'.withContext do mkAppM ``bitsToNat_natToBits_of_lt #[mkFVar facts[1]!]
      -- the bound with its power computed, or below a literal power
      let g' ← g'.withContext do
        let some m ← upperBound? ln | return g'
        if m > 1100 then return g'
        let h := mkFVar facts[1]!
        let ty ← mkAppM ``LT.lt #[mkFVar vs[0]!, mkNatLit (2 ^ m)]
        if ln.terms.isEmpty then
          return (← (← g'.assert `hx ty (← mkExpectedTypeHint h ty)).intro1P).2
        let pf ← mkAppM ``lt_pow_of_le #[h, ← linProof (← mkAppM ``LE.le #[n, mkNatLit m]) (← atomFacts ln)]
        return (← (← g'.assert `hx ty (← mkExpectedTypeHint pf ty)).intro1P).2
      replaceMainGoal [← cleanHyps g' vs #[hread]]
      cleanGoal #[hread]
      if ln.terms.isEmpty then replaceMainGoal [← (← getMainGoal).tryClear facts[1]!]
    | .int =>
      let some hn := hn? | throwError "check_layout_split: int"
      let pf ← mkAppM ``split_int #[b, n, hn, hle]
      let (g', vs, facts) ← splitBy g pf [`x, `rest]
      let g' ← subst g' facts[0]!
      let hread ← g'.withContext do
        mkAppM ``bitsToIntSignedTwos_twosBits #[mkFVar vs[0]!, n, hn, mkFVar facts[1]!, mkFVar facts[2]!]
      -- the bounds with their powers computed
      let g' ← g'.withContext do
        let some k := n.nat? | return g'
        let lo ← mkAppM ``LE.le #[toExpr (-(2 ^ (k - 1) : Int)), mkFVar vs[0]!]
        let hi ← mkAppM ``LT.lt #[mkFVar vs[0]!, toExpr (2 ^ (k - 1) : Int)]
        let (_, g1) ← (← g'.assert `hx lo (← mkExpectedTypeHint (mkFVar facts[1]!) lo)).intro1P
        return (← (← g1.assert `hx hi (← mkExpectedTypeHint (mkFVar facts[2]!) hi)).intro1P).2
      replaceMainGoal [← cleanHyps g' vs #[hread]]
      cleanGoal #[hread]
      if n.nat?.isSome then
        replaceMainGoal [← (← (← getMainGoal).tryClear facts[1]!).tryClear facts[2]!]
    | .raw => splitRaw g b n hle
    return
  -- a read past bits the code did not read (`SDSKIPFIRST`): those split off first
  let parts ← IO.mkRef (#[] : Array Expr)
  t.forEach fun x => do
    if isPart x && !isCut x then parts.modify fun a => if a.contains x then a else a.push x
  for e in ← parts.get do
    let b := e.getArg! 1
    let n := e.getArg! 2
    -- (its bounds free of other reads of a rest)
    if ((e.getArg! 2).find? isPart).isSome || (← hypOf? ``Array.size b).isSome then continue
    if let some hle ← leSize? n b then
      splitRaw g b n hle
      return
  -- a reference read at the start of a rest
  let isGet (x : Expr) := x.isAppOfArity ``GetElem?.getElem! 8 && (x.getArg! 6).isFVar && !x.hasLooseBVars &&
    (x.getArg! 0).isAppOfArity ``Array 1 && (x.getArg! 0).appArg!.isConstOf ``Cell
  if let some e := t.find? isGet then
    let b := e.getArg! 6
    if let some hle ← leSize? (mkNatLit 1) b then
      let pf ← mkAppM ``split_ref #[b, hle]
      let (g', vs, facts) ← splitBy g pf [`ref, `restRefs]
      let g' ← subst g' facts[0]!
      replaceMainGoal [← cleanHyps g' vs]
      evalTactic (← `(tactic| all_goals try layout_simp []))
      return
  throwError "check_layout_split: no read of an unknown rest"

/-- Every cell has some bits and references. -/
theorem parts_any (c : Cell) : (∃ rest, c.bits = rest) ∧ ∃ restRefs, c.refs = restRefs := ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- The variable of a field that may be there or not (`Field.dict r`, `Field.optStdAddr a`), if `e` is the
bits or references of one. -/
def optField? (e : Expr) : Option FVarId := do
  guard (e.isAppOfArity ``Field.enc 1 || e.isAppOfArity ``Field.refs 1)
  let f := e.appArg!
  guard (f.isAppOfArity ``Field.dict 1 || f.isAppOfArity ``Field.optStdAddr 1)
  guard f.appArg!.isFVar
  return f.appArg!.fvarId!

/-- What the path said of the bits read (`litHyps`), asked again now that a field is known to be there or
not: no goal if one of them is false (the tag of an optional address taken before its case), else `g`. -/
def closeByReads (g : MVarId) : TacticM (List MVarId) := g.withContext do
  for (a, b, h) in ← litHyps do
    let s ← saveState
    let (_, g') ← (← g.assert `hread (← mkEq a b) h).intro1P
    let id := mkIdent `hread
    let gs ← try
        Tactic.run g' do
          evalTactic (← `(tactic| layout_simp [] at $id:ident))
          unless (← getGoals).isEmpty do evalTactic (← `(tactic| exact absurd $id (by decide)))
      catch _ => pure [g']
    if gs.isEmpty then return []
    s.restore
  return [g]

/-- `check_layout_cases`: the goal depends on a field of the data that may be there or not (`LDDICT` of
`Field.dict r`, a read past an optional address): its two cases. Fails if there is none. -/
elab "check_layout_cases" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless ← goalReads t do throwError "check_layout_cases: no read"
  let mut found : Option FVarId := (t.find? fun x => (optField? x).isSome).bind optField?
  if found.isNone then
    -- a read of a cell the run knows that the simp procedures left: past such a field
    let reads ← IO.mkRef (#[] : Array (Expr × Bool))
    t.forEach fun x => do
      if x.hasLooseBVars then return
      if x.isAppOfArity ``Array.extract 4 && ((x.getArg! 1).isAppOfArity ``Cell.bits 1 ||
          (x.getArg! 1).isAppOfArity ``Cell.refs 1) then
        reads.modify (·.push ((x.getArg! 1).appArg!, (x.getArg! 1).isAppOfArity ``Cell.refs 1))
      if x.isAppOfArity ``Slice.readBits 2 || x.isAppOfArity ``Slice.skipStdMessageAddr 1 ||
          x.isAppOfArity ``Slice.skipMessageAddr 2 then
        if let some (c, _, _) ← slicePartsR? (x.getArg! 0) then reads.modify (·.push (c, false))
      if x.isAppOfArity ``GetElem?.getElem! 8 && (x.getArg! 6).isAppOfArity ``Cell.refs 1 then
        reads.modify (·.push ((x.getArg! 6).appArg!, true))
    for (c, refs) in ← reads.get do
      if found.isSome then break
      unless c.isFVar do continue
      let some (b, _) ← partsOf? c refs | continue
      found := (b.find? fun x => (optField? x).isSome).bind optField?
  let some r := found | throwError "check_layout_cases: no field that may be there or not"
  let cs ← g.cases r
  replaceMainGoal (cs.map (·.mvarId)).toList
  evalTactic (← `(tactic| all_goals simp only [layout_fields, Array.append_assoc, Array.append_empty, Array.empty_append] at *))
  setGoals (← (← getGoals).mapM closeByReads).flatten
  evalTactic (← `(tactic| all_goals try layout_simp []))

/-- `check_layout_subcell`: `CTOS` of a cell read from the references of a cell the run knows, of which it
does not know whether it is ordinary: the two cases, and in the ordinary one its bits and references
as variables (`check_layout_ctos` then loads it). Fails for any other instruction or cell. -/
elab "check_layout_subcell" : tactic => withMainContext do
  let (g, i, S) ← mainNextInstr "check_layout_subcell"
  unless i matches .ctos do throwError "check_layout_subcell: not CTOS"
  let some top ← stackEntry? S 0 | throwError "check_layout_subcell: the stack"
  unless top.isAppOfArity ``Value.cell 1 && top.appArg!.isFVar do throwError "check_layout_subcell: no unknown cell"
  let c := top.appArg!
  let mut part := false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if (ty.find? fun x => x.isAppOfArity ``Cell.special 1 && x.appArg! == c).isSome then
      throwError "check_layout_subcell: known already"
    if let some (_, lhs, rhs) := ty.eq? then
      if lhs.isAppOfArity ``Cell.refs 1 && rhs.containsFVar c.fvarId! then part := true
  unless part do throwError "check_layout_subcell: not a reference of a cell the run knows"
  let p ← mkEq (mkApp (mkConst ``Cell.special) c) (mkConst ``Bool.false)
  let (pos, neg) ← g.byCases p `hspecial
  let gPos ← pos.mvarId.withContext do
    let pf ← mkAppM ``parts_any #[c]
    let (_, g') ← (← pos.mvarId.assert `hparts (← inferType pf) pf).intro1P
    return g'
  setGoals [gPos]
  let h := mkIdent `hparts
  evalTactic (← `(tactic| obtain ⟨⟨rest, hbits⟩, ⟨restRefs, hrefs⟩⟩ := $h))
  setGoals ((← getGoals) ++ [neg.mvarId])

/-- A bit string or an array of cells of length 0 is empty. -/
theorem eq_nil_of_size {α : Type} {b : Array α} (h : b.size = 0) : b = #[] := Array.eq_empty_of_size_eq_zero h

/-- `check_layout_empty`: a condition of the path (`ENDS`, `SEMPTY`: `… = 0`) says that an unknown rest
is empty: the rest replaced by `#[]`. Fails if there is none. -/
elab "check_layout_empty" : tactic => onceFor `check_layout_empty <| withMainContext do
  let g ← getMainGoal
  let mut cand : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let isZ (x : Expr) := match x.eq? with
      | some (_, _, r) => r.nat? == some 0
      | none => false
    let parts := if ty.isAppOfArity ``And 2 then #[ty.getArg! 0, ty.getArg! 1] else #[ty]
    for q in parts do
      unless isZ q do continue
      let r ← IO.mkRef (#[] : Array Expr)
      q.forEach fun x => do
        if x.isAppOfArity ``Array.size 2 && x.appArg!.isFVar then r.modify (·.push x.appArg!)
      for b in ← r.get do
        unless cand.contains b do cand := cand.push b
  for b in cand do
    let s ← mkAppM ``Array.size #[b]
    let p ← mkEq s (mkNatLit 0)
    let pf? ← try some <$> linProof p (← factsAbout s) catch _ => pure none
    if let some pf := pf? then
      let e ← mkAppM ``eq_nil_of_size #[pf]
      let α ← elemType b
      let z ← mkAppOptM ``List.toArray #[α, ← mkAppOptM ``List.nil #[α]]
      let (h, g') ← (← g.assert `hempty (← mkEq b z) e).intro1P
      let g' ← subst g' h
      let gs ← Tactic.run g' (evalTactic (← `(tactic| try simp only [Array.append_empty, Array.empty_append,
        List.size_toArray, List.length_nil, Nat.add_zero, Nat.sub_self, and_self, Nat.le_refl, true_and,
        and_true] at *)))
      replaceMainGoal gs
      return
  throwError "check_layout_empty: no rest known to be empty"

/-! ## What of the context a framed instruction leaves -/

/-- The variables of `t` and those the context defines by them: the parts of the bits and references of
a cell among them (`c.bits = ...`), and so on. -/
def usedVars (t : Expr) : MetaM FVarIdSet := do
  let mut used := (collectFVars {} t).fvarSet
  let lctx ← getLCtx
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if (← isProp ty) && (ty.find? (·.isAppOf ``VmState.runWith)).isSome then
      used := (collectFVars {} ty).fvarSet.foldl (·.insert ·) used
  for _ in [0:16] do
    let mut more := false
    for d in lctx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      let some (_, lhs, rhs) := ty.eq? | continue
      unless lhs.isAppOfArity ``Cell.bits 1 || lhs.isAppOfArity ``Cell.refs 1 do continue
      unless lhs.appArg!.isFVar && used.contains lhs.appArg!.fvarId! do continue
      for v in (collectFVars {} rhs).fvarIds do
        unless used.contains v do
          used := used.insert v
          more := true
    unless more do break
  return used

/-- `vm_clear_unused` (TvmLean/Proofs/Exec/Framed.lean) with the parts of a cell the goal mentions counted
as mentioned: what the run knows of the data stays (`usedVars`). -/
elab_rules : tactic
  | `(tactic| vm_clear_unused) => withMainContext do
    let g ← Exec.joinFuel (← getMainGoal)
    replaceMainGoal [g]
    g.withContext do
    let used ← usedVars (← instantiateMVars (← g.getType))
    let mut toClear : Array FVarId := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      unless ← isProp ty do continue
      if (ty.find? (·.isAppOf ``VmState.runWith)).isSome then continue
      if (collectFVars {} ty).fvarIds.any (fun v => !used.contains v) then toClear := toClear.push d.fvarId
    let g ← g.tryClearMany toClear
    -- then the variables nothing mentions but those with a value (`loopInv0`)
    let g ← g.withContext do
      let mut used := (collectFVars {} (← instantiateMVars (← g.getType))).fvarSet
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        used := (collectFVars {} (← instantiateMVars d.type)).fvarSet.foldl (·.insert ·) used
      let mut unused : Array FVarId := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail || d.isLet then continue
        if ← isProp (← instantiateMVars d.type) then continue
        unless used.contains d.fvarId do unused := unused.push d.fvarId
      g.tryClearMany unused
    replaceMainGoal [g]

/-! ## `CTOS` of the data -/

/-- `check_layout_ctos [hints]`: `CTOS`/`XCTOS` of a cell known to be ordinary (`c.special = false`) whose
bits the run knows by a hypothesis: the step of the instruction (`Spec.ctos`: the slice of that
cell), instead of any slice (`ctosAny`). Fails for any other instruction or cell. -/
syntax (name := checkLayoutCtos) "check_layout_ctos" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic

@[tactic checkLayoutCtos] def evalCheckLayoutCtos : Tactic := fun stx => withMainContext do
  match stx with
  | `(tactic| check_layout_ctos [$args,*]) =>
    let (_, i, S) ← mainNextInstr "check_layout_ctos"
    unless i matches .ctos || i matches .xctos do throwError "check_layout_ctos: not CTOS"
    let some top ← stackEntry? S 0 | throwError "check_layout_ctos: the stack"
    unless top.isAppOfArity ``Value.cell 1 do throwError "check_layout_ctos: no cell"
    let c := top.appArg!
    let some (sp, _) ← hypOf? ``Cell.special c | throwError "check_layout_ctos: not known to be ordinary"
    unless sp.isConstOf ``Bool.false do throwError "check_layout_ctos: not ordinary"
    unless (← hypOf? ``Cell.bits c).isSome do throwError "check_layout_ctos: a cell the run does not know"
    let s ← saveState
    try
      evalTactic (← `(tactic| (check_mark_pos; check_fast_step [$args,*])))
      return
    catch _ => s.restore
    -- a fuel that is a variable is split first, as `check_one_step` does
    if (Exec.runFuelVar? (← instantiateMVars (← (← getMainGoal).getType))).isSome then
      evalTactic (← `(tactic| (vm_fuel <;> try simp only [VmState.runWith_zero, ↓ excnoToIntStop, Excno.toInt])))
      return
    evalTactic (← `(tactic| (check_mark_pos; check_step [$args,*])))
  | _ => throwUnsupportedSyntax

/-! ## The start of a run -/

/-- `check_layout_trivial`: for the data of the run (`c4` of its state) known to be ordinary
(`c.special = false`): its bits and its references as variables, if no hypothesis says anything of them
(taking the invariant apart puts `c.refs` for a rest that is all of them). -/
elab "check_layout_trivial" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some st := Exec.runState? t | return
  let c4 ← projTerm (← mkAppM ``Regs.c4 #[← mkAppM ``VmState.regs #[st]])
  unless c4.isFVar do return
  unless (← hypOf? ``Cell.special c4).isSome do return
  let mut g := g
  for (f, n, h) in [(``Cell.bits, `rest, `hbits), (``Cell.refs, `restRefs, `hrefs)] do
    g ← g.withContext do
      if (← hypOf? f c4).isSome then return g
      let e := mkApp (mkConst f) c4
      let α ← inferType e
      let p := mkLambda n .default α (mkApp3 (mkConst ``Eq [← getLevel α]) α e (.bvar 0))
      let pf := mkApp4 (mkConst ``Exists.intro [← getLevel α]) α p e (← mkEqRefl e)
      let (hv, g1) ← (← g.assert h (mkApp2 (mkConst ``Exists [← getLevel α]) α p) pf).intro1P
      let #[s] ← g1.cases hv #[{ varNames := [n, h] }] | return g
      return s.mvarId
  replaceMainGoal [g]

/-- `check_layout_init`: the data as a run starts from it: `data.getD Cell.empty` a variable `c`, the
layout an invariant states of it (`Layout.Starts`, `Layout.Is`, `Layout.At`, `Layout.Exactly`) written out as
`c.special = false`, `c.bits = ...`, `c.refs = ...` and the widths of the fields; a data cell known to
be ordinary only, as bits and references that are variables. -/
elab "check_layout_init" : tactic => withMainContext do
  let isLayout (x : Expr) := [``Layout.Starts, ``Layout.Is, ``Layout.At, ``Layout.Exactly].any (x.isAppOf ·)
  -- (each under a name of its own: an invariant that speaks of several cells gives several)
  let mut hs : Array Ident := #[]
  let mut g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ((← instantiateMVars d.type).find? isLayout).isSome then
      let n := Name.mkSimple s!"hlayout{hs.size}"
      g ← g.rename d.fvarId n
      hs := hs.push (mkIdent n)
  replaceMainGoal [g]
  for h in hs do
    evalTactic (← `(tactic| simp only [Layout.Starts, Layout.Is, Layout.At, Layout.Exactly, Layout.bitsOf,
      Layout.refsOf, Layout.OkAll, layout_fields, Option.getD_some,
      Array.append_assoc, Array.append_empty, Array.empty_append, Nat.reducePow, Nat.reduceSub, and_true,
      true_and] at $h:ident))
  withMainContext do
  -- the empty cell in place of no data
  let isGetD (x : Expr) := x.isAppOfArity ``Option.getD 3 && (x.getArg! 1).isFVar && x.getArg! 0 == mkConst ``Cell
  let mut found : Option Expr := (← instantiateMVars (← getMainTarget)).find? isGetD
  for d in ← getLCtx do
    if found.isNone && !d.isImplementationDetail then found := (← instantiateMVars d.type).find? isGetD
  if let some e := found then
    let eS ← Term.exprToSyntax e
    let c := mkIdent `c
    evalTactic (← `(tactic| generalize $eS = $c at *))
  unless hs.isEmpty do
    -- (with the predicates of the invariant's file about the fields: `Queries queries`)
    let mut names : Array Name := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let .const c _ := (← instantiateMVars d.type).getAppFn | continue
      if isUserDef (← getEnv) c && !names.contains c && (← isProp d.type) then names := names.push c
    replaceMainGoal (← destructUser (← getMainGoal) names #[])
  -- a data cell known to be ordinary only
  evalTactic (← `(tactic| all_goals check_layout_trivial))

end TvmLean.Check

namespace TvmLean

macro_rules
  | `(tactic| check_extra_step [$args,*]) => `(tactic| first
      | check_layout_addr
      | check_layout_cases
      | check_layout_empty
      | check_layout_split
      | check_layout_subcell
      | check_layout_ctos [$args,*])

macro_rules
  | `(tactic| check_init [$_args,*]) => `(tactic| check_layout_init)

end TvmLean
