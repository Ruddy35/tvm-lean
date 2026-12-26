import TvmLean.Proofs.Check.Rules

/-! `withTimeLimit` stops what looks at its token and gives the state back; `destructStep` does not evaluate the bits of an address. Checked by tests/run.py (`a_time_for_each_rule`). -/

open Lean Meta Elab Tactic TvmLean TvmLean.Check

partial def spin : TacticM Unit := do
  Core.checkSystem "spin"
  spin

/-- Closes the goal, then never ends: given up within a second, the goal open again. -/
elab "stopped_in_time" : tactic => do
  let t0 ← IO.monoMsNow
  let g ← getMainGoal
  let r ← withTimeLimit 500 (do g.assign (mkConst ``True.intro); spin)
  let t := (← IO.monoMsNow) - t0
  unless r.isNone && t < 1500 do throwError "not stopped: {t} ms"
  if ← g.isAssigned then throwError "the state is not restored"
  unless (← withTimeLimit 5000 (pure 7)) == some 7 do throwError "a value lost"

/-- One hypothesis `src = a.bits` taken apart in no time, as `subst` does not. -/
elab "taken_apart_in_time" : tactic => do
  let g ← getMainGoal
  let t0 ← IO.monoMsNow
  let some g' ← destructStep g #[] #[] | throwError "nothing done"
  let t := (← IO.monoMsNow) - t0
  if (← g'.getDecl).lctx.any fun d => d.userName == `src then throwError "the variable is left"
  unless t < 300 do throwError "it took {t} ms"
  replaceMainGoal [g']

set_option maxRecDepth 100000
set_option maxHeartbeats 0

example : True := by
  stopped_in_time
  trivial

example (a : Layout.Addr) (src : BitString) (h : src = a.bits) : src = src := by
  taken_apart_in_time
  rfl
