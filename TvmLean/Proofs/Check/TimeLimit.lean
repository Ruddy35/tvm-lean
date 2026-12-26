import Lean

/-!
# A bound of time on a tactic

Heartbeats count allocations: a tactic may run for minutes within them, and what runs outside a closer (hypotheses taken
apart) has none at all. `withTimeLimit` gives a computation a time of its own: a timer sets the cancellation token of its
context, which `whnf`, `isDefEq`, `simp` and the kernel look at, and what ran is given up with its state. A computation
that never looks at the token (pure code) is not stopped by this.
-/

namespace TvmLean.Check

open Lean Meta Elab Tactic

/-- Sets `tk` at the time `t` (`IO.monoMsNow`), or once `outer` is set; ends when `done` is. -/
partial def timer (t : Nat) (tk : IO.CancelToken) (outer : Option IO.CancelToken) (done : IO.Ref Bool) : BaseIO Unit := do
  if ← done.get then return
  let now ← IO.monoMsNow
  let stopped ← match outer with
    | some o => o.isSet
    | none => pure false
  if stopped || t ≤ now then
    tk.set
    return
  IO.sleep (min 50 (t - now)).toUInt32
  timer t tk outer done

/-- `x`, or `none` if it took more than `ms` milliseconds (the state is then as it left it). -/
def coreTimeLimit {α : Type} (ms : Nat) (x : CoreM α) : CoreM (Option α) := fun ctx st => do
  let tk ← IO.CancelToken.new
  let done ← IO.mkRef false
  let _ ← (timer ((← IO.monoMsNow) + ms) tk ctx.cancelTk? done).asTask .dedicated
  let r ← (x { ctx with cancelTk? := some tk } st).toBaseIO
  done.set true
  match r with
  | .ok a => return some a
  | .error e =>
    if e.isInterrupt && !(← (ctx.cancelTk?.map (·.isSet)).getD (pure false)) then return none
    throw e

/-- `x`, or `none` with the state restored if it took more than `ms` milliseconds (0: no bound). -/
def withTimeLimit {α : Type} (ms : Nat) (x : TacticM α) : TacticM (Option α) := do
  if ms == 0 then return some (← x)
  let s ← saveState
  let r ← controlAt CoreM fun run => do
    match ← coreTimeLimit ms (run (some <$> x)) with
    | some a => return a
    | none => run (pure none)
  if r.isNone then s.restore
  return r

end TvmLean.Check
