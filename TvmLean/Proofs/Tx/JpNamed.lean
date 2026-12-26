import TvmLean.Proofs.Tx.Tactic

/-!
# Join points specified by the names of their arguments

`tx_vcg_close` (TvmLean/Proofs/Tx/Tactic.lean) gives each argument of a join point an invariant by its type: two
arguments of one type get the same. The arguments of a join point have the names of the mutable variables of the `do`
block, so `tx_vcg_named [fun ap => ..., fun req brutto => ...] (tac)` gives them by name: the invariant `fun x₁ ... xₙ =>
p` is that of every join point with arguments named `x₁`, ..., `xₙ`, whatever their order and the others.
-/

namespace TvmLean.Proofs.TxTac

open Lean Meta Elab Tactic

/-- `inv` (`fun x₁ ... xₙ => p`) of the arguments `xs` of a join point, named `names`: `p` of those named as its
binders, or `none` if one is missing or of another type. -/
def namedInv? (inv : Expr) (names : Array Name) (xs : Array Expr) : MetaM (Option Expr) := do
  let mut e := inv
  let mut args : Array Expr := #[]
  while e.isLambda do
    let n := e.bindingName!.eraseMacroScopes
    let some i := names.findIdx? (· == n) | return none
    unless ← isDefEq (e.bindingDomain!.instantiateRev args) (← inferType xs[i]!) do return none
    args := args.push xs[i]!
    e := e.bindingBody!
  return some (e.instantiateRev args)

/-- `jpSpec` (TvmLean/Proofs/Tx/Tactic.lean) with invariants by the names of the arguments; an argument without one is
free. -/
def jpSpecNamed (g : MVarId) (invs : Array Expr) : MetaM (Option (MVarId × MVarId)) := do
  let some (k, r, n, ty, v, b) ← headJp? g | return none
  g.withContext do
    let names ← lambdaTelescope v fun xs _ => xs.mapM fun x => return (← x.fvarId!.getUserName).eraseMacroScopes
    let spec (jp : Expr) : MetaM Expr := forallTelescopeReducing ty fun xs _ => do
      let mut hyps : Array Expr := #[]
      for inv in invs do
        if let some h ← namedInv? inv names xs then hyps := hyps.push h
      let body ← mkOK k r (mkAppN jp xs).headBeta
      mkForallFVars xs (← hyps.foldrM (fun h acc => mkArrow h acc) body)
    let g1 ← mkFreshExprSyntheticOpaqueMVar (← spec v)
    let restT ← withLocalDeclD n ty fun jp => do
      mkForallFVars #[jp] (← mkArrow (← spec jp) (← mkOK k r (b.instantiate1 jp)))
    let g2 ← mkFreshExprSyntheticOpaqueMVar restT
    g.assign (mkApp2 g2 v g1)
    let (_, g1') ← g1.mvarId!.intros
    let (_, g2') ← g2.mvarId!.intros
    return some (g1', g2')

/-- How often the variable `i` occurs in `e`, counted up to 2. -/
def occurs2 (e : Expr) (i : Nat) : (fuel : Nat := 100000) → Nat
  | 0 => 2
  | fuel + 1 =>
    if !e.hasLooseBVar i then 0 else
    match e with
    | .bvar j => if i == j then 1 else 0
    | .app a b => min 2 (occurs2 a i fuel + occurs2 b i fuel)
    | .lam _ t b _ | .forallE _ t b _ => min 2 (occurs2 t i fuel + occurs2 b (i + 1) fuel)
    | .letE _ t v b _ => min 2 (occurs2 t i fuel + occurs2 v i fuel + occurs2 b (i + 1) fuel)
    | .mdata _ b | .proj _ _ b => occurs2 b i fuel
    | _ => 0

/-- The join point `v` with its arguments bound again by `let`s, so that a call of it, inlined, leaves the arguments
(whole records) named once. -/
def bindArgs (v : Expr) : MetaM Expr := lambdaTelescope v fun xs body => do
  let mut e := body.abstract xs
  for x in xs.reverse do
    let d ← x.fvarId!.getDecl
    e := .letE d.userName d.type x e false
  mkLambdaFVars xs e

/-- `vcgClose` with invariants by name. A join point called once (the rest after `if c then return x`) is inlined: the
conditions of the path stay in the context. -/
def vcgCloseNamed (g : MVarId) (invs : Array Expr) (closer : Syntax) (depth : Nat := 1000) : TacticM (List MVarId) := do
  match depth with
  | 0 => return [g]
  | depth + 1 =>
  let gs ← vcgLoop g 100000 2
  let mut out := []
  for g in gs do
    if let some (k, r, _, _, v, b) ← headJp? g then
      if occurs2 b 0 ≤ 1 then
        let g' ← g.withContext do replaceTarget g (← mkOK k r (b.instantiate1 (← bindArgs v)))
        out := out ++ (← vcgCloseNamed g' invs closer depth)
        continue
    match ← jpSpecNamed g invs with
    | some (g1, g2) =>
      let p ← g1.withContext do mkFreshExprSyntheticOpaqueMVar (← g1.getType) (← g1.getTag)
      let rem ← vcgCloseNamed p.mvarId! invs closer depth
      if rem.isEmpty then
        let v ← instantiateMVars p
        let aux ← g1.withContext do mkAuxTheorem (← instantiateMVars (← g1.getType)) v
        g1.assign aux
      else
        g1.assign p
        out := out ++ rem
      out := out ++ (← vcgCloseNamed g2 invs closer depth)
    | none => out := out ++ (← closeWith g closer)
  return out

/-- `tx_vcg_named [inv₁, ...] (tac)`: `tx_vcg_close` with invariants by the names of the arguments of the join
points (the module's docstring), each goal of a path closed with `tac`; the goals it does not close are left. -/
elab "tx_vcg_named" " [" invs:term,* "]" " (" tac:tactic ")" : tactic => do
  let g ← getMainGoal
  let invs ← g.withContext do
    let invs ← invs.getElems.mapM fun i => Term.withSynthesize do Term.elabTerm i none
    invs.mapM instantiateMVars
  replaceMainGoal (← vcgCloseNamed g invs tac)

/-- `tx_def`: the variables of the goal with an equation `x = v` in the context (the values `tx_vcg_named` names) replaced
by their values, one layer; `tx_def T`: those of the type `T` only. -/
elab "tx_def" ty:(ppSpace ident)? : tactic => withMainContext do
  let ty? ← ty.mapM fun t => realizeGlobalConstNoOverload t
  let mut g ← getMainGoal
  let mut any := false
  let t ← instantiateMVars (← g.getType)
  for d in (← getLCtx).decls.toArray.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    let some (α, lhs, _) := d.type.eq? | continue
    unless lhs.isFVar && t.containsFVar lhs.fvarId! && d.userName.eraseMacroScopes == `hdef do continue
    if let some n := ty? then unless α.isConstOf n do continue
    let r ← g.rewrite (← g.getType) d.toExpr
    g ← g.replaceTargetEq r.eNew r.eqProof
    any := true
  unless any do throwError "tx_def: nothing to replace"
  replaceMainGoal [g]

/-- `tx_absurd`: closes the goal by a hypothesis without variables that is false (`¬(!false) = true`). -/
elab "tx_absurd" : tactic => withMainContext do
  let g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.hasFVar || t.hasMVar then continue
    unless ← isProp t do continue
    let no ← try whnfD (← mkDecide (mkNot t)) catch _ => pure t
    if no.isConstOf ``Bool.true then
      let h ← mkDecideProof (mkNot t)
      g.assign (← mkAppOptM ``absurd #[t, ← g.getType, d.toExpr, h])
      replaceMainGoal []
      return
  throwError "tx_absurd: no false hypothesis"

end TvmLean.Proofs.TxTac
