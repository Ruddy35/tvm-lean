import TvmLean.Proofs.Check.Attr
import TvmLean.Proofs.Exec.Tactic
import TvmLean.Proofs.Fast.Run

/-!
# The handler of an instruction by the flattened dispatch

`execInstr` is a chain of some 300 dispatchers, and a step of an instruction without a specification unfolds it to the
handler (`Exec.reduceExecInstrRun`): seconds for one late in the chain, a dictionary operation. `execInstrFast` is the
same function as one `casesOn` (`execInstr_eq_fast`, TvmLean/Proofs/Fast/Run.lean): `fastDispatch` goes by it.
-/

namespace TvmLean.Check

open Lean Meta Simp

/-- The handler's program of the instruction `i`, a constructor applied: `execInstrFast i` reduced. -/
def handlerOf? (i : Expr) : MetaM (Option Expr) := do
  let some m ← unfoldDefinition? (mkApp (mkConst ``execInstrFast) i) | return none
  let m ← whnfCore m
  if m.getAppFn.isConst && m.getAppFn.constName!.isStr && m.getAppFn.constName!.getString! == "casesOn" then return none
  return some m

/-- `ExceptT.run (execInstr i) s = ExceptT.run m s` for the handler's program `m` of `i` (`handlerOf?`): the right side
and the proof. -/
def dispatched? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let args := e.getAppArgs
  unless e.isAppOfArity ``ExceptT.run 5 && args[3]!.isAppOfArity ``execInstr 1 do return none
  let i := args[3]!.appArg!
  let some m ← handlerOf? i | return none
  let motive := Expr.lam `f (← inferType (mkConst ``execInstr)) (mkAppN e.getAppFn (args.set! 3 (mkApp (.bvar 0) i))) .default
  let e' := mkAppN e.getAppFn (args.set! 3 m)
  return some (e', ← mkExpectedTypeHint (← mkCongrArg motive (mkConst ``execInstr_eq_fast)) (← mkEq e e'))

/-- Whether a hypothesis says what the instruction does (`check_env_param`, TvmLean/Proofs/Check/Rules.lean: a read of
the environment the run knows): the steps are to use it, not the specification for any state. -/
def runKnown (i : Expr) : MetaM Bool := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (d.type.find? fun x => x.isAppOfArity ``execInstr 1 && x.appArg! == i).isSome then return true
  return false

/-- The run of an instruction by its specification, or by its handler (`dispatched?`). -/
simproc ↓ fastDispatch (@ExceptT.run Excno (StateM VmState) _ _ _) := fun e => do
  let e ← instantiateMVars e
  unless e.isAppOfArity ``ExceptT.run 5 && (e.getArg! 3).isAppOfArity ``execInstr 1 do return .continue
  if ← runKnown (e.getArg! 3).appArg! then return .continue
  if let some r ← Exec.applySpec e then return .visit r
  let some (e', pf) ← dispatched? e | return .continue
  return .visit { expr := e', proof? := some pf }

attribute [check_run_simp_proc ↓] fastDispatch

end TvmLean.Check
