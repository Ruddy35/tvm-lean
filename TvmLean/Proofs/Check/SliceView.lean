import TvmLean.Proofs.Check.Layout

/-!
# The layout of any slice, found by the run

A message's body, a cell the run loaded without knowing it: a slice `s` whose cell the run knows nothing of.
Read by read, its positions and values are terms over the reads before them: after an amount (`LDGRAMS`, whose
length is read) every position holds the read of its length, and with a few such fields the terms of the
goal double at each. Here such a slice gets a layout at its first read that succeeds, as the data has one
(TvmLean/Proofs/Check/Layout.lean): the bits of its cell are some bits, as many as its position, then a rest,
`c.bits = before ++ rest`, `before.size = pos`. The steps of the layouts then split the rest as the code
reads: a field of a message is a variable within its width, a position a sum of lengths.
-/

namespace TvmLean

register_option check.sliceView : Bool := {
  defValue := true
  descr := "whether a slice the run knows nothing of gets a layout at its first read (`check_slice_view`, \
    TvmLean/Proofs/Check/SliceView.lean)"
}

namespace Check

open Lean Meta Elab Tactic
open TvmLean.Layout

/-- The position of a slice among the references of its cell. -/
def refPosOf (s : Expr) : MetaM Expr := do
  if s.isFVar then return mkApp (mkConst ``Slice.refPos) s
  let some (_, _, r) ← slicePartsR? s | throwError "check_slice_view: the slice"
  return r

/-- `t` with `e` replaced by `x`. -/
def rewriteWith (t e x : Expr) : MetaM Expr := do return (← kabstract t e).instantiate1 x

/-- `t` and `rewriteWith t e x` are equal by `h : e = x`. -/
def eqWith (t e h : Expr) : MetaM Expr := do
  let α ← inferType e
  let f := Expr.lam `x α (← kabstract t e) .default
  mkCongrArg f h

/-- The view of the cell `c` (of the slice `v?`, taken apart) by `h : p ≤ c.bits.size`. -/
def viewSlice (g : MVarId) (v? : Option FVarId) (c p : Expr) (h : FVarId) : TacticM (List MVarId) := g.withContext do
  -- the start of the slice: the variable the position is counted from (0: the start of the cell)
  let lp ← linOf p
  let isPos (e : Expr) := e.isFVar || (e.isAppOfArity ``Slice.bitPos 1 && e.appArg!.isFVar)
  let base := (lp.terms.find? fun (e, k) => k == 1 && isPos e).map (·.1)
  let bits := mkApp (mkConst ``Cell.bits) c
  let b := base.getD (mkNatLit 0)
  let hb ← linProof (← mkAppM ``LE.le #[b, ← mkAppM ``Array.size #[bits]]) [mkFVar h]
  let pf ← mkAppM ``view_at #[hb]
  let (h1, g) ← (← g.assert `hview (← inferType pf) pf).intro1P
  let #[s] ← g.cases h1 #[{ varNames := [`before, `hview] }] | throwError "check_slice_view: cases"
  let #[s] ← s.mvarId.cases s.fields[1]!.fvarId! #[{ varNames := [`rest, `hview] }] | throwError "check_slice_view: cases"
  let #[s] ← s.mvarId.cases s.fields[1]!.fvarId! #[{ varNames := [`hview, `hsize] }] | throwError "check_slice_view: cases"
  let hsize := s.fields[1]!.fvarId!
  let g := s.mvarId
  let sg ← match v? with
    | none => pure (g, hsize)
    | some v => do
      let #[s'] ← g.cases v #[{ varNames := [`cell, `pos, `ref] }] | throwError "check_slice_view: the slice"
      pure (s'.mvarId, (s'.subst.apply (mkFVar hsize)).fvarId!)
  let (g, hsize) := sg
  let n ← g.withContext hsize.getUserName
  let gs ← Tactic.run g do
    evalTactic (← `(tactic| try dsimp only at *))
    withMainContext do
      let some d := (← getLCtx).findFromUserName? n | return
      let g ← getMainGoal
      let some (_, _, rhs) := (← instantiateMVars d.type).eq? | return
      -- the position is the length of what is before; at the start of the cell there is nothing before
      if rhs.isFVar then replaceMainGoal [← subst g d.fvarId]
      else
        let some (_, lhs, _) := (← instantiateMVars d.type).eq? | return
        let e ← mkAppM ``eq_nil_of_size #[d.toExpr]
        let b := lhs.appArg!
        let (h, g) ← (← g.assert `hnil (← inferType e) e).intro1P
        if b.isFVar then replaceMainGoal [← subst g h]
        evalTactic (← `(tactic| try simp only [Array.empty_append] at *))
    evalTactic (← `(tactic| try layout_simp []))
    -- the conditions of the path on the cell's length, as conditions on that of the rest
    withMainContext do
      let some d := (← getLCtx).findFromUserName? `hview | return
      let some (_, lhs, _) := (← instantiateMVars d.type).eq? | return
      unless lhs.isAppOfArity ``Cell.bits 1 && lhs.appArg!.isFVar do return
      replaceMainGoal [← cleanHyps (← getMainGoal) #[lhs.appArg!.fvarId!]]
  return gs

/-- `check_slice_view`: a read of a slice whose cell the run knows nothing of, that succeeds: the cell's bits
as those before the slice and a rest (the module's docstring). Fails if there is none. -/
elab "check_slice_view" : tactic => withMainContext do
  unless check.sliceView.get (← getOptions) do throwError "check_slice_view: off"
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless ← goalReads t do throwError "check_slice_view: no read"
  let reads ← IO.mkRef (#[] : Array Expr)
  t.forEach fun x => do
    if (x.isAppOfArity ``Slice.readBits 2 || x.isAppOfArity ``Slice.skipMessageAddr 2) && !x.hasLooseBVars then
      reads.modify fun a => if a.contains x then a else a.push x
  for e in ← reads.get do
    let s := (e.getArg! 0).consumeMData
    -- the cell and the position, those of a variable by its projections
    let (c, p) ← if s.isFVar then pure (mkApp (mkConst ``Slice.cell) s, mkApp (mkConst ``Slice.bitPos) s) else
      match ← slicePartsR? s with
      | some (c, p, _) => pure (c, p)
      | none => continue
    let v? := if c.isAppOfArity ``Slice.cell 1 && c.appArg!.isFVar then some c.appArg!.fvarId! else none
    unless v?.isSome || c.isFVar do continue
    if (← partsOf? c false).isSome then continue
    let size ← mkAppM ``Array.size #[mkApp (mkConst ``Cell.bits) c]
    -- the read is inside the cell
    let mut g := g
    if e.isAppOfArity ``Slice.skipMessageAddr 2 then
      -- (or fails)
      let pf ← mkAppM ``skipMsg_le #[c, p, ← refPosOf s, e.appArg!]
      let (h, g1) ← (← g.assert `hview (← inferType pf) pf).intro1P
      let #[s1, s2] ← g1.cases h #[{ varNames := [`hle] }, { varNames := [`hview] }] | throwError "check_slice_view: cases"
      let gErr ← do
        let #[s] ← s2.mvarId.cases s2.fields[0]!.fvarId! #[{ varNames := [`e, `hview] }] | throwError "check_slice_view"
        let h := s.fields[1]!.fvarId!
        let g' ← s.mvarId.withContext do
          let ty ← h.getType
          let some (_, _, rhs) := ty.eq? | throwError "check_slice_view"
          let g' ← s.mvarId.replaceTargetEq (← rewriteWith (← s.mvarId.getType) e rhs) (← eqWith (← s.mvarId.getType) e (mkFVar h))
          pure g'
        g'.tryClear h
      let gOk ← viewSlice s1.mvarId v? c p s1.fields[0]!.fvarId!
      setGoals (gOk ++ [gErr])
      evalTactic (← `(tactic| all_goals (try dsimp only)))
      return
    let some n := some (e.getArg! 1) | continue
    let facts ← factsAbout size
    if facts.isEmpty then continue
    let some hle ← observing? (linProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[p, n], size]) facts) | continue
    let hp ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.le_add_right #[p, n], hle]
    let (h, g1) ← (← g.assert `hle (← mkAppM ``LE.le #[p, size]) hp).intro1P
    g := g1
    setGoals (← viewSlice g v? c p h)
    return
  throwError "check_slice_view: no read of an unknown slice"
end Check

macro_rules
  | `(tactic| check_extra_step [$_args,*]) => `(tactic| check_slice_view)

end TvmLean
