import TvmLean.Proofs.Exec.Tactic
import TvmLean.Proofs.Check.Closers
import TvmLean.Proofs.Check.Conds

/-!
# The conditions of the lemmas of a step

A step of a run rewrites with conditional lemmas (a read of a field that ends before or begins after a
position, a number below a power of two, a slice long enough), most of whose conditions are false
where `simp` tries them. The discharger `vm_disch` asked `omega` for each with every hypothesis of the
path, twice, and `omega` takes the hypotheses apart by cases (an `≠`, a disjunction) before it gives
up: on the path of a contract of Tolk most of the time of a step. `check_disch`, which takes its place in
the modules that import this one:

* a proposition of numerals only: computed, once;
* a hypothesis, or decided by the hypotheses as they stand (`decideByHyps`): proved, or refuted, and
  then not tried further;
* linear arithmetic: `omega` with the hypotheses about the terms the condition is about, and about
  the terms those are about, and so on (`linkedFacts`): the others can prove nothing about it; not at
  all for a proposition that is no arithmetic;
* a closed fact of the code, by the kernel (`vm_decide_closed`).
-/

namespace TvmLean.Check

open Lean Meta Elab Tactic

/-- Whether `omega` reads `p` at the top: a comparison of numbers, or connectives of such (`false` for
an equation of anything else, a flag, a predicate). -/
def isArith (p : Expr) : (depth : Nat := 32) → Bool
  | 0 => false
  | depth + 1 =>
    let p := p.consumeMData
    let num (α : Expr) : Bool := α.isConstOf ``Nat || α.isConstOf ``Int
    if p.isAppOfArity ``Eq 3 || p.isAppOfArity ``Ne 3 then num (p.getArg! 0)
    else if p.isAppOfArity ``LT.lt 4 || p.isAppOfArity ``LE.le 4 || p.isAppOfArity ``GT.gt 4 ||
      p.isAppOfArity ``GE.ge 4 then num (p.getArg! 0)
    else if p.isAppOfArity ``And 2 || p.isAppOfArity ``Or 2 || p.isAppOfArity ``Iff 2 then
      isArith (p.getArg! 0) depth || isArith (p.getArg! 1) depth
    else if p.isAppOfArity ``Not 1 then isArith p.appArg! depth
    else if p.isArrow then isArith p.bindingDomain! depth || isArith p.bindingBody! depth
    else p.isConstOf ``False

/-- The hypotheses `omega` may need for a proposition with the atoms `atoms`: those that share one of
them (`omegaAtoms`), those that share an atom with these, and so on. -/
def linkedFacts (atoms : Array Expr) : MetaM (List Expr) := do
  let mut rest : Array (Expr × Array Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless isArith ty do continue
    rest := rest.push (d.toExpr, omegaAtoms ty)
  let mut known := atoms
  let mut out : List Expr := []
  for _ in [0:rest.size] do
    let (linked, others) := rest.partition fun (_, as) => as.any known.contains
    if linked.isEmpty then break
    for (h, as) in linked do
      out := h :: out
      for a in as do
        unless known.contains a do known := known.push a
    rest := others
  return out

/-- A proof of `p` by linear arithmetic (`omega` at reducible transparency) from the hypotheses linked
with it (`linkedFacts`) and `more` facts (proofs), if they prove it. -/
def omegaLinked? (p : Expr) (more : Array Expr := #[]) : MetaM (Option Expr) := do
  let mut atoms := omegaAtoms p
  for f in more do atoms := omegaAtoms (← instantiateMVars (← inferType f)) atoms
  let facts ← linkedFacts atoms
  let saved ← Meta.saveState
  try
    let pf ← mkFreshExprSyntheticOpaqueMVar p
    let some g ← pf.mvarId!.falseOrByContra | failure
    g.withContext do
      -- the negated goal: what `falseOrByContra` has introduced
      let mut facts := more.toList ++ facts
      for d in ← getLCtx do
        if d.isImplementationDetail || (← pf.mvarId!.getDecl).lctx.contains d.fvarId then continue
        facts := d.toExpr :: facts
      withReducible (Omega.omega facts g)
    let pf ← instantiateMVars pf
    if pf.hasExprMVar then
      saved.restore
      return none
    return some pf
  catch _ =>
    saved.restore
    return none

/-- The value of a proposition of numerals (`267 ≤ 0`, `3 < 2 ^ 8`): `none` if it is none, or has any
other term in it. -/
def numeralProp? (p : Expr) : MetaM (Option Bool) := do
  let val (e : Expr) : MetaM (Option Int) := do
    if let some n ← getNatValue? e then return some (n : Int)
    getIntValue? e
  let cmp (f : Int → Int → Bool) : MetaM (Option Bool) := do
    let some a ← val (p.getArg! (p.getAppNumArgs - 2)) | return none
    let some b ← val p.appArg! | return none
    return some (f a b)
  if p.isAppOfArity ``LE.le 4 then cmp (· ≤ ·)
  else if p.isAppOfArity ``LT.lt 4 then cmp (· < ·)
  else if p.isAppOfArity ``Eq 3 then cmp (· == ·)
  else if p.isAppOfArity ``GE.ge 4 then cmp (· ≥ ·)
  else if p.isAppOfArity ``GT.gt 4 then cmp (· > ·)
  else return none

/-- A proof of the condition `p` of a lemma of a step, if it is found (see the module docstring). -/
def dischargeProp? (p : Expr) : MetaM (Option Expr) := do
  let p := (← instantiateMVars p).consumeMData
  if let some b ← numeralProp? p then return ← if b then some <$> mkDecideProof p else pure none
  if (p.find? (·.isConstOf ``freeNestedContJump)).isSome then
    -- the bound of the jumps, a number (`freeNestedContJump`: a definition)
    let p' := p.replace fun x => if x.isConstOf ``freeNestedContJump then some (mkNatLit freeNestedContJump) else none
    let some pf ← omegaLinked? p' | return none
    return some (← mkExpectedTypeHint pf p)
  if let some (b, h) ← decideByHyps p then return if b then some h else none
  if isArith p then return ← omegaLinked? p
  -- a hypothesis at reducible transparency
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    if ← withReducible (isDefEq p d.type) then return some d.toExpr
  -- a closed fact of the code (`Exec.vm_decide_closed`)
  if p.hasFVar || p.hasMVar || Exec.mentionsHash p then return none
  try
    unless ← Exec.evalBool (← mkDecide p) do return none
    return some (mkConst (← mkAuxLemma [] p (← mkDecideProof p)))
  catch _ => return none

/-- The discharger of the steps (`dischargeProp?`). -/
elab "check_disch" : tactic => withMainContext do
  let g ← getMainGoal
  let some pf ← dischargeProp? (← g.getType) | throwError "check_disch: not proved"
  g.assign pf
  replaceMainGoal []

end TvmLean.Check

namespace TvmLean

macro_rules
  | `(tactic| vm_disch) => `(tactic| check_disch)

end TvmLean
