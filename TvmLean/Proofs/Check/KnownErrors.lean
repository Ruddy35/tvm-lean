import TvmLean.Proofs.Check.Framed
import TvmLean.Proofs.Exec.Spec.MsgAddr
import TvmLean.Proofs.Exec.FramedStdAddr
import TvmLean.Proofs.Exec.DictErr

/-!
# Standard addresses and cells the context knows

`LDSTDADDR` on a slice the run does not know splits it on `Slice.skipStdMessageAddr s`: an address, or
`.error e` with `e` any exception. A run with an unknown exception number does not know whether it
ends normally (`check_dead` needs a number from 2 on). The only error is `cell_und`
(`skipStdMessageAddr_error`, as `skipMessageAddr_error` of `LDMSGADDR`,
TvmLean/Proofs/Exec/Spec/MsgAddr.lean); `check_known_error` puts it in the place of `e`. The rest after a
standard address is the slice 267 bits on (`skipStdMessageAddr_shape`; `check_std_shape` writes it so, as
`check_skip_shape` does after `LDMSGADDR`).

`CTOS` of a cell that a hypothesis says is ordinary (`c.special = false`: the message, the data)
reads that cell (`check_known_cell`): the framed `CTOS` (`check_framed`, tried first by `check_extra_step`) would read
any slice, and the run would forget which cell it was.
-/

namespace TvmLean

/-- `Slice.skipStdMessageAddr` fails only with cell_und. -/
theorem Slice.skipStdMessageAddr_error {s : Slice} {e : Excno} (h : s.skipStdMessageAddr = .error e) :
    e = .cellUnd := by
  have : ErrCellUnd s.skipStdMessageAddr := by
    unfold Slice.skipStdMessageAddr
    repeat' (first
      | exact ErrCellUnd.ok _ | exact ErrCellUnd.pure _ | exact ErrCellUnd.throw
      | (refine ErrCellUnd.bind ?_ (fun _ => ?_)) | (refine ErrCellUnd.ite ?_ ?_) | split
      | (unfold Slice.takeBitsAsNatCellUnd))
  exact this e h

/-- The rest after a standard address is the slice 267 bits on, and those bits are there. -/
theorem Slice.skipStdMessageAddr_shape {s t : Slice} (h : s.skipStdMessageAddr = .ok t) :
    t = { cell := s.cell, bitPos := s.bitPos + 267, refPos := s.refPos } ∧ s.bitPos + 267 ≤ s.cell.bits.size := by
  obtain ⟨c, p, r⟩ := s
  unfold Slice.skipStdMessageAddr Slice.takeBitsAsNatCellUnd at h
  simp only [Slice.haveBits, Slice.advanceBits, bind, Except.bind, pure, Except.pure] at h
  by_cases b1 : p + 2 ≤ c.bits.size
  · simp only [b1, decide_true, if_true] at h
    split at h
    · cases h
    · by_cases b2 : p + 2 + 1 ≤ c.bits.size
      · simp only [b2, decide_true, if_true] at h
        split at h
        · cases h
        · by_cases b3 : p + 2 + 1 + (8 + 256) ≤ c.bits.size
          · simp only [b3, decide_true, if_true] at h
            cases h
            exact ⟨rfl, by omega⟩
          · simp only [b3, decide_false, Bool.false_eq_true, if_false] at h
            cases h
      · simp only [b2, decide_false, Bool.false_eq_true, if_false] at h
        cases h
  · simp only [b1, decide_false, Bool.false_eq_true, if_false] at h
    cases h

end TvmLean

namespace TvmLean.Check

open Lean Meta Elab Tactic

/-- A hypothesis that the number of the exception `e` is 2 or more. -/
def knownReal? (e : Expr) : MetaM (Option Expr) := do
  let ty ← mkAppM ``LE.le #[toExpr (2 : Int), mkApp (mkConst ``Excno.toInt) e]
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← instantiateMVars d.type) == ty then return some d.toExpr
  return none

/-- `check_known_error`: a hypothesis that the parse of an address fails with a variable `e`
(`skipStdMessageAddr_error`, `skipMessageAddr_error`): `e` is `cell_und`; or that an update of a dictionary does
(`Dict.setRes_real`): its number is 2 or more. Fails if there is none, or it is said already. -/
elab "check_known_error" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
    unless b.isAppOfArity ``Except.error 3 && b.appArg!.isFVar do continue
    -- the parse of an address by `REWRITESTDADDR`, `REWRITEVARADDR`, written out
    if (a.isAppOf ``bind || a.isAppOf ``Except.bind) && (a.find? (·.isConstOf ``Slice.parseMessageAddr)).isSome then
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``ErrCellUnd #[a])
      let gs ← Tactic.run m.mvarId! <| evalTactic (← `(tactic| repeat' (first
        | exact ErrCellUnd.ok _ | exact ErrCellUnd.pure _ | exact ErrCellUnd.throw
        | exact Slice.parseMessageAddr_errCellUnd _ _ | exact rewriteMessageAddr256_errCellUnd _ _
        | exact rewriteMessageAddr_errCellUnd _ _
        | (refine ErrCellUnd.bind ?_ (fun _ => ?_)) | (refine ErrCellUnd.ite ?_ ?_) | split)))
      if gs.isEmpty then
        let pf := mkAppN (← instantiateMVars m) #[b.appArg!, d.toExpr]
        let (h, g) ← (← (← getMainGoal).assert `he (← mkEq b.appArg! (mkConst ``Excno.cellUnd)) pf).intro1P
        replaceMainGoal [← subst g h]
        return
    -- an update of a dictionary the run knows nothing of: the number of the exception is 2 or more
    let real? := [(``Dict.setRes, ``Dict.setRes_real), (``Dict.setSetRes, ``Dict.setSetRes_real), (``Dict.setGetRes, ``Dict.setGetRes_real)].find?
      fun (f, _) => a.isAppOf f
    if let some (_, lem) := real? then
      if (← knownReal? b.appArg!).isSome then continue
      let pf ← mkAppM lem #[d.toExpr]
      replaceMainGoal [(← (← (← getMainGoal).assert `hreal (← inferType pf) pf).intro1P).2]
      return
    let lem? := if a.isAppOfArity ``Slice.skipStdMessageAddr 1 then some ``Slice.skipStdMessageAddr_error
      else if a.isAppOfArity ``Slice.skipMessageAddr 2 then some ``Slice.skipMessageAddr_error else none
    let some lem := lem? | continue
    let pf ← mkAppM lem #[d.toExpr]
    let (h, g) ← (← (← getMainGoal).assert `he (← inferType pf) pf).intro1P
    replaceMainGoal [← subst g h]
    return
  throwError "check_known_error: none"

/-- `check_std_shape`: a hypothesis `Slice.skipStdMessageAddr s = .ok t` with `t` a variable: `t` replaced by
`⟨s.cell, s.bitPos + 267, s.refPos⟩` (`Slice.skipStdMessageAddr_shape`). Fails if there is none. -/
elab "check_std_shape" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
    unless a.isAppOfArity ``Slice.skipStdMessageAddr 1 && b.isAppOfArity ``Except.ok 3 && b.appArg!.isFVar do continue
    let pf ← mkAppM ``And.left #[← mkAppM ``Slice.skipStdMessageAddr_shape #[d.toExpr]]
    -- (the slice's parts read off, when it is written out)
    let ty ← inferType pf
    let some (_, l, r) := ty.eq? | throwError "check_std_shape: the shape"
    let r ← reduceCtorProjs r
    let r := if (a.getArg! 0).isAppOfArity ``Slice.ofCell 1 then
        mkApp3 (mkConst ``Slice.mk) (a.getArg! 0).appArg! (mkNatLit 267) (mkNatLit 0) else r
    let (h, g) ← (← (← getMainGoal).assert `ht (← mkEq l r) pf).intro1P
    replaceMainGoal [← subst g h]
    return
  throwError "check_std_shape: none"

/-- `check_known_cell`: succeeds if the run in the goal is at a `CTOS` (or `XCTOS`) of a cell that a hypothesis says is
ordinary (`c.special = false`), so that `check_step` runs it by its specification. -/
elab "check_known_cell" : tactic => do
  let (g, i, S) ← mainNextInstr "check_known_cell"
  unless i matches .ctos || i matches .xctos do throwError "check_known_cell: not CTOS"
  g.withContext do
    let some top ← stackEntry? S 0 | throwError "check_known_cell: the stack"
    unless top.isAppOfArity ``Value.cell 1 do throwError "check_known_cell: no cell"
    let ty ← mkEq (mkApp (mkConst ``Cell.special) top.appArg!) (mkConst ``Bool.false)
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if (← instantiateMVars d.type) == ty then return
    throwError "check_known_cell: not known to be ordinary"

end TvmLean.Check
