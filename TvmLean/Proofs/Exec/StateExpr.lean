import Lean
import TvmLean.Model.State.VmState

/-!
# A VM state written out, as an expression

The tactics of symbolic execution act on a state written out: a `VmState.mk` application with all its
fields. `isVmStateMk` recognises it with the number of fields of the structure as it is, so a field added to
`VmState` does not make them take every state for one that is not written out. The fields are found by
name (`getStructureFields`).
-/

namespace TvmLean.Exec

open Lean Meta in
/-- The number of fields of `VmState`. -/
def vmStateArity : Nat := by_elab
  return mkNatLit (getStructureFields (← getEnv) ``VmState).size

/-- `e` is a state written out: `VmState.mk` applied to all its fields. -/
def isVmStateMk (e : Lean.Expr) : Bool := e.isAppOfArity ``VmState.mk vmStateArity

end TvmLean.Exec
