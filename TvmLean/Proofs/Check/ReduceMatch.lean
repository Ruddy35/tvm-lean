import TvmLean.Proofs.Check.Tactic

/-!
# A `match` on a value whose constructor is known

`ISNULL` and its kin say what they give by a `match` on the entry of the stack. Where the run knows what the entry is, one case is
left, and it is read off: `split` proves the others impossible over the whole goal, which takes a minute where the
entry is a builder of a long message.
-/

namespace TvmLean.Check

open Lean Meta Elab Tactic

/-- `check_reduce_match`: the next `match` of the goal, on a constructor, replaced by its case. -/
elab "check_reduce_match" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some e ← findSplit? t | throwError "check_reduce_match: nothing to split"
  if e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 then throwError "check_reduce_match: an `if`"
  let .reduced e' ← reduceMatcher? e | throwError "check_reduce_match: the constructor is not known"
  let e' := e'.headBeta
  replaceMainGoal [← g.replaceTargetDefEq (t.replace fun x => if x == e then some e' else none)]

end TvmLean.Check
