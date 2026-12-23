import TvmLean.Proofs.Check.Layout
import TvmLean.Proofs.Check.SliceView

/-!
# A cut counted from the end of bits the run does not know

A request whose signature is its last 512 bits (`SDCUTLAST`, `SDSKIPLAST`: wallet v5) is cut at `|b| - 512` of a rest
`b` of unknown length, the first of several cuts that no split of `b` at its start computes. `check_layout_tail`, a step
of `check_extra_step`: where the goal holds a length `E - k` with `E` the sum of the lengths of known parts and of a
variable `b`, the run is split on `k ≤ b.size`: if so `b` is `b' ++ field` with `field.size = k`, and what was cut is
made of parts again; if not, the hypothesis `b.size < k` is kept, and the next read of the first part mostly fails.
-/

namespace TvmLean.Check

open Lean Meta Elab Tactic

theorem split_tail (b : BitString) (k : Nat) (h : k ≤ b.size) : ∃ b' field : BitString, b = b' ++ field ∧ field.size = k := by
  refine ⟨b.extract 0 (b.size - k), b.extract (b.size - k) b.size, ?_, ?_⟩
  · rw [Array.extract_append_extract, Nat.zero_min, Nat.max_eq_right (Nat.sub_le _ _), Array.extract_size]
  · rw [Array.size_extract, Nat.min_self]; omega

/-- The variable of unknown length in the length `e`, which its other parts are added to, once. -/
def tailVar? (e : Expr) : MetaM (Option Expr) := do
  let l ← linOf e
  for (a, k) in l.terms do
    unless k == 1 && a.isAppOfArity ``Array.size 2 && a.appArg!.isFVar && (a.getArg! 0).isConstOf ``Bool do continue
    if (← hypOf? ``Array.size a.appArg!).isSome then continue
    return some a.appArg!
  return none

/-- `check_layout_tail` (the module's docstring). Fails if the goal holds no such length. -/
elab "check_layout_tail" : tactic => onceFor `check_layout_tail <| withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let subs ← IO.mkRef (#[] : Array Expr)
  t.forEach fun x => do
    if x.isAppOfArity ``HSub.hSub 6 && (x.getArg! 0).isConstOf ``Nat && !x.hasLooseBVars then
      subs.modify fun a => if a.contains x then a else a.push x
  for x in ← subs.get do
    let k := x.getArg! 5
    if (← linSub? (x.getArg! 4) k).isSome then continue
    let some b ← tailVar? (x.getArg! 4) | continue
    if (k.find? (· == b)).isSome then continue
    let size ← mkAppM ``Array.size #[b]
    -- split on already
    let short ← mkAppM ``LT.lt #[size, k]
    if ← (← getLCtx).anyM fun d => return !d.isImplementationDetail && (← instantiateMVars d.type) == short then continue
    let le ← mkAppM ``LE.le #[k, size]
    let mut gs := #[]
    -- shorter
    let known? ← leSize? k b
    let gLe ← match known? with
      | some h => do
        let (_, g') ← (← g.assert `hle le h).intro1P
        pure g'
      | none => do
        let (pos, neg) ← g.byCases le `hle
        let gNeg ← neg.mvarId.withContext do
          let h := mkFVar neg.fvarId
          let pf ← mkAppM ``Nat.lt_of_not_le #[h]
          let (_, g') ← (← neg.mvarId.assert `hshort (← mkAppM ``LT.lt #[size, k]) pf).intro1P
          g'.tryClear neg.fvarId
        gs := gs.push gNeg
        pure pos.mvarId
    -- the rest in its two parts
    let gLe ← gLe.withContext do
      let some hle := (← getLCtx).findFromUserName? `hle | throwError "check_layout_tail"
      let pf ← mkAppM ``split_tail #[b, k, hle.toExpr]
      let (g', vs, facts) ← splitBy gLe pf [`rest, `field]
      let g' ← g'.tryClear hle.fvarId
      let g' ← subst g' facts[0]!
      cleanHyps g' vs
    let r ← Tactic.run gLe (cleanGoal #[])
    replaceMainGoal (r ++ gs.toList)
    return
  throwError "check_layout_tail: no cut from the end"

end TvmLean.Check

namespace TvmLean

macro_rules
  | `(tactic| check_extra_step [$_args,*]) => `(tactic| check_layout_tail)

end TvmLean
