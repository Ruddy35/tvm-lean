import TvmLean.Proofs.Check.CodePos

/-!
# The closed facts of the code, checked while the run goes on

What a run needs of each place of the code (the instruction decoded there, the bits left) is a closed equation that the
kernel evaluates (`Exec.kernelEq`, over the fast twins): 0.1 s and more for each place, a fifth of the time of a run. Its
value is known before, by native evaluation, so the run need not wait for the kernel: `closedEq` adds the equation as a
theorem whose check is a task of its own (`Elab.async`), as Lean does with the theorems of a file. A fact the kernel
refused would be an error of the module, and nothing that names it be a theorem.
-/

namespace TvmLean.Check

open Lean Meta

/-- The constants that need no fast twin (`Fast.twinsOf` made none): asked once each, as finding it out goes through
all a constant names. -/
initialize noTwin : IO.Ref NameSet ← IO.mkRef {}

/-- Makes the fast twins of `roots`, those not made or asked for before. -/
def twinsFor (roots : Array Name) : MetaM Unit := do
  let env ← getEnv
  let none' ← noTwin.get
  let new := roots.filter fun n =>
    !(`TvmLean.Fast.Twin).isPrefixOf n && !env.contains (Fast.twinName n) && !none'.contains n
  if new.isEmpty then return
  withOptions (Elab.async.set · false) <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 })
    (Fast.twinsOf new)
  let env ← getEnv
  for n in new do
    unless env.contains (Fast.twinName n) do noTwin.modify (·.insert n)

/-- A proof of `lhs = rhs`, both closed and known to be equal (by native evaluation): a theorem that the kernel checks
by evaluation, over the fast twins, in a task of its own. -/
def closedEq (lhs rhs : Expr) : MetaM Expr := do
  unless Exec.vm.fastFacts.get (← getOptions) do return ← Exec.kernelEq lhs rhs
  twinsFor (lhs.getUsedConstants ++ rhs.getUsedConstants)
  let (lhs', h1) ← Fast.mkTwinEq lhs
  let (rhs', h2) ← Fast.mkTwinEq rhs
  let aux ← withOptions (Elab.async.set · true) do
    mkAuxLemma [] (← mkEq lhs' rhs') (← mkEqRefl lhs')
  mkEqTrans (← mkEqTrans h1 (mkConst aux)) (← mkEqSymm h2)

end TvmLean.Check
