import TvmLean.Proofs.Exec.Framed

/-!
# The fuel of a run related at once to that of a loop's induction

Steps that leave the run a new fuel `m < fuel` each make a chain `m < … < fuel' < n` through variables
nothing else speaks of. `Exec.joinFuel` keeps its two ends only: `n` is the fuel of a loop's hypothesis, which asks
for `m ≤ n` when the run is back at the loop's head.

* `vm_join_fuel`: `joinFuel` on the main goal.
* `vm_forget_unused`: `vm_join_fuel`, then `vm_clear_unused` (which clears a hypothesis about a variable the
  goal does not mention: the parts of such a chain).
-/

namespace TvmLean

namespace Exec

open Lean Meta

/-- `a < b` of numbers, written so or as `a + 1 ≤ b`: `a` and `b`. -/
private def lessThan? (ty : Expr) : Option (Expr × Expr) := do
  if ty.isAppOfArity ``LT.lt 4 && (ty.getArg! 0).isConstOf ``Nat then return (ty.getArg! 2, ty.getArg! 3)
  guard (ty.isAppOfArity ``LE.le 4 && (ty.getArg! 0).isConstOf ``Nat)
  let a := ty.getArg! 2
  if a.isAppOfArity ``Nat.succ 1 then return (a.appArg!, ty.getArg! 3)
  guard (a.isAppOfArity ``HAdd.hAdd 6 && a.appArg!.nat? == some 1)
  return (a.getArg! 4, ty.getArg! 3)

/-- The variable `v` of `v`, `v.succ`, `v + 1` (repeated), and a proof of `v ≤` it. -/
private def succOf? (e : Expr) : (depth : Nat := 64) → MetaM (Option (Expr × Expr))
  | 0 => return none
  | depth + 1 => do
    if e.isFVar then return some (e, ← mkAppM ``Nat.le_refl #[e])
    let x ← if e.isAppOfArity ``Nat.succ 1 then pure e.appArg!
      else if e.isAppOfArity ``HAdd.hAdd 6 && e.appArg!.nat? == some 1 then pure (e.getArg! 4)
      else return none
    let some (v, h) ← succOf? x depth | return none
    return some (v, ← mkExpectedTypeHint (← mkAppM ``Nat.le_succ_of_le #[h]) (← mkAppM ``LE.le #[v, e]))

/-- The fuel of the run in the goal `g` related at once to the last variable anything else is said of (the
fuel of a loop's induction): steps that leave `m < fuel'` with a new variable `m` each would make a
chain `m < … < fuel' < n` through variables no step needs, one more at every step. A variable between
goes away with its two hypotheses, the last one with its hypothesis if nothing else mentions it. -/
def joinFuel (g : MVarId) : MetaM MVarId := do
  let mut g := g
  for _ in [0:10000] do
    let some g' ← step g | break
    g := g'
  return g
where
  step (g : MVarId) : MetaM (Option MVarId) := g.withContext do
    let t ← instantiateMVars (← g.getType)
    let some r := t.find? (·.isAppOfArity ``VmState.runWith 3) | return none
    let f := r.getArg! 1
    if f.hasLooseBVars || f.hasExprMVar then return none
    let some (f, _) ← succOf? f | return none
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let some (a, v) := lessThan? (← instantiateMVars d.type) | continue
      unless v.isFVar && !t.containsFVar v.fvarId! do continue
      let some (x, _) ← succOf? a | continue
      unless x == f && v != f do continue
      -- the only other thing said of `v`, if any, is `v < k`
      let mut above : Array (Expr × Expr × Expr × Expr) := #[]
      let mut other := false
      for d' in ← getLCtx do
        if d'.isImplementationDetail || d'.fvarId == d.fvarId || d'.fvarId == v.fvarId! then continue
        if let some e := d'.value? then
          if (← instantiateMVars e).containsFVar v.fvarId! then other := true
        let ty ← instantiateMVars d'.type
        unless ty.containsFVar v.fvarId! do continue
        let some (b, k) := lessThan? ty | other := true; continue
        let some (y, hle) ← succOf? b | other := true; continue
        if y == v && !k.containsFVar v.fvarId! then above := above.push (d'.toExpr, b, k, hle) else other := true
      if other || above.size > 1 || !(← v.fvarId!.getDecl).type.isConstOf ``Nat then continue
      if let some (h', b, k, hle) := above[0]? then
        let lt (x y : Expr) : MetaM Expr := mkAppM ``LT.lt #[x, y]
        let below ← mkExpectedTypeHint d.toExpr (← lt a v)
        let next ← mkExpectedTypeHint h' (← lt b k)
        let pf ← mkAppM ``Nat.lt_trans #[← mkAppM ``Nat.lt_of_lt_of_le #[below, hle], next]
        let (_, g') ← (← g.assert `hfuel (← lt a k) pf).intro1P
        return ← cleared (← g'.tryClearMany #[d.fvarId, h'.fvarId!, v.fvarId!]) d.fvarId
      return ← cleared (← g.tryClearMany #[d.fvarId, v.fvarId!]) d.fvarId
    return none
  cleared (g : MVarId) (h : FVarId) : MetaM (Option MVarId) := do
    return if (← g.getDecl).lctx.contains h then none else some g

end Exec

/-- `vm_join_fuel`: `Exec.joinFuel` on the main goal. -/
elab "vm_join_fuel" : tactic => do
  Lean.Elab.Tactic.replaceMainGoal [← Exec.joinFuel (← Lean.Elab.Tactic.getMainGoal)]

/-- `vm_forget_unused`: `vm_clear_unused` with the fuel of the run related at once to that of a loop's
induction. -/
macro "vm_forget_unused" : tactic => `(tactic| (vm_join_fuel; vm_clear_unused))

end TvmLean
