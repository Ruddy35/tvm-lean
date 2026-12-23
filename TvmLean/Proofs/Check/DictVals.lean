import TvmLean.Proofs.Check.Layout
import TvmLean.Proofs.Layout.DictVals
import TvmLean.Proofs.Exec.DictGetValue

/-!
# What every value of a dictionary of the data satisfies, kept as a run writes

`check_dict_vals`, a step of `check_extra_step`: an invariant may say of a dictionary of the data that it is
well-formed and that every value satisfies a predicate (`Dict.WF r n ∧ Dict.Vals P r n`,
TvmLean/Proofs/Layout/DictVals.lean). Well-formedness of what a set or a delete leaves is a fact the
split of its result adds (`check_dict_facts`, TvmLean/Proofs/Check/Unknown.lean); here the same for
`Dict.Vals`: of the dictionary a delete leaves, always, and of the one a set leaves if `P` is shown of the
value stored (`closeData`, as at the end of a path). Where it is not, the hypothesis `Dict.Vals.Unshown`
says so: the step is not tried again. And of a value read (`Dict.value r key = some v`, what
`check_dict_facts` says of a walk, `check_dict_value` of a lookup): `P v`.

`check_dict_value` takes the step of `DICT{I,U}GET` on such a dictionary, any key: the outcomes by its map
(`Framed.runWith_dictGetInt_value`), with `P` of the value found; `check_value_view`: a value whose layout `P`
says (`Layout.At v.toCellRemaining [...]`) is a slice of a cell with that layout after some bits, so that the
reads of the value are computed and split as those of the data are.
-/

namespace TvmLean

/-- Says nothing: marks a dictionary of which `Dict.Vals P root n` was not shown. -/
def Dict.Vals.Unshown (_ : Cell → Prop) (_ : Option Cell) (_ : Nat) : Prop := True

/-- Says nothing: marks a value `v` whose fact `P v` the run has (and may have taken apart). -/
def Dict.Vals.Read (_ : Cell → Prop) (_ : Cell) : Prop := True

namespace Check

open Lean Meta Elab Tactic

@[check_close] theorem vals_none (P : Cell → Prop) (n : Nat) : Dict.Vals P none n = True := eq_true (Dict.Vals.empty P n)

/-- The dictionary a set or a delete was given, the key, the new root and the theorem that keeps
`Dict.Vals`, from the type `… = .ok …` of a hypothesis. -/
def dictWrite? (ty : Expr) : MetaM (Option (Expr × Expr × Expr × Name)) := do
  let some (_, lhs, rhs) := ty.eq? | return none
  unless rhs.isAppOfArity ``Except.ok 3 do return none
  let tup := rhs.appArg!
  unless tup.isAppOfArity ``Prod.mk 4 do return none
  let snd? : Option Expr := do
    let t2 := tup.getArg! 3
    guard (t2.isAppOfArity ``Prod.mk 4)
    return t2.getArg! 2
  if lhs.isAppOfArity ``Dict.setRes 4 then
    return some (lhs.getArg! 0, lhs.getArg! 1, tup.getArg! 2, ``Dict.Vals.setRes)
  if lhs.isAppOfArity ``Dict.setSetRes 3 then
    let new ← mkAppM ``Option.some #[tup.getArg! 2]
    return some (lhs.getArg! 0, lhs.getArg! 1, new, ``Dict.Vals.setSetRes)
  let some r := snd? | return none
  if lhs.isAppOfArity ``Dict.delRes 2 then
    return some (lhs.getArg! 0, lhs.getArg! 1, r, ``Dict.Vals.delRes)
  -- (the form with the default resolver, `hdel` of `check_dict_facts`)
  if lhs.isAppOfArity ``dictDeleteWithLoads 3 && (lhs.getArg! 2).isConstOf ``Cell.rejectSpecial then
    return some (lhs.getArg! 0, lhs.getArg! 1, r, ``Dict.Vals.deleteWithLoads)
  return none

/-- `check_dict_vals`: `Dict.Vals P` of the dictionaries the sets and deletes of the path left (the module's
docstring). Fails if there is nothing to add. -/
elab "check_dict_vals" : tactic => onceFor `check_dict_vals <| withMainContext do
  let mut known : Array Expr := #[]
  let mut vals : Array (Expr × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    known := known.push ty
    if ty.isAppOfArity ``Dict.Vals 3 then vals := vals.push (d.toExpr, ty)
  -- a set in mode `.set` (`DICT*SET`), a delete with the value found (`DICT*REMMIN`): the dictionary it leaves is
  -- well-formed (`check_dict_facts` says it of the other sets and deletes)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (root, key, new, thm) ← dictWrite? (← instantiateMVars d.type) | continue
    let thm ← if thm == ``Dict.Vals.setSetRes then pure ``Dict.WF.setSet
      else if thm == ``Dict.Vals.deleteWithLoads then pure ``Dict.WF.deleteWithLoads else continue
    let new ← if new.isAppOf ``Option.some || new.isAppOf ``Option.none then pure new else whnfR new
    for d' in ← getLCtx do
      if d'.isImplementationDetail then continue
      let ty ← instantiateMVars d'.type
      unless ty.isAppOfArity ``Dict.WF 2 do continue
      unless ← withReducible (isDefEq (ty.getArg! 0) root) do continue
      let fact := mkApp2 (mkConst ``Dict.WF) new (ty.getArg! 1)
      if known.contains fact then continue
      let some hk ← keySize? key (ty.getArg! 1) | continue
      let pf ← mkAppM thm #[d'.toExpr, hk, d.toExpr]
      let (_, g) ← (← (← getMainGoal).assert `hwfd fact pf).intro1P
      replaceMainGoal [g]
      debugNote "check_dict_vals: a write keeps the dictionary well-formed"
      return
  if vals.isEmpty then throwError "check_dict_vals: no dictionary with known values"
  -- a value read
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, lhs, rhs) := (← instantiateMVars d.type).eq? | continue
    unless lhs.isAppOfArity ``Dict.value 2 && rhs.isAppOfArity ``Option.some 2 do continue
    for (h0, ty) in vals do
      unless ← withReducible (isDefEq (ty.getArg! 1) (lhs.getArg! 0)) do continue
      let fact := (mkApp (ty.getArg! 0) rhs.appArg!).headBeta
      let mark := mkApp2 (mkConst ``Dict.Vals.Read) (ty.getArg! 0) rhs.appArg!
      if known.contains mark then continue
      let some hk ← keySize? (lhs.getArg! 1) (ty.getArg! 2) | continue
      let pf ← mkAppM ``Dict.Vals.get #[h0, hk, d.toExpr]
      let old := (← getLCtx).getFVarIds
      let (_, g) ← (← (← getMainGoal).assert `hread mark (mkConst ``True.intro)).intro1P
      let (_, g) ← (← g.assert `hvalue fact (← mkExpectedTypeHint pf fact)).intro1P
      let names ← match fact.getAppFn with
        | .const c _ => if isUserDef (← getEnv) c then pure #[c] else pure #[]
        | _ => pure #[]
      let gs ← destructUser g names old
      replaceMainGoal gs
      debugNote "check_dict_vals: what the invariant says of a value read"
      return
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (root, key, new, thm) ← dictWrite? (← instantiateMVars d.type) | continue
    for (h0, ty) in vals do
      let P := ty.getArg! 0
      let n := ty.getArg! 2
      unless ← withReducible (isDefEq (ty.getArg! 1) root) do continue
      let new' ← if new.isAppOf ``Option.some || new.isAppOf ``Option.none then pure new else whnfR new
      let fact := mkApp3 (mkConst ``Dict.Vals) P new' n
      let mark := mkApp3 (mkConst ``Dict.Vals.Unshown) P new' n
      if known.contains fact || known.contains mark then continue
      let g ← getMainGoal
      let pf? ← (do
        let some hwf ← findWF? root n | return none
        let some hk ← keySize? key n | return none
        if thm == ``Dict.Vals.setRes || thm == ``Dict.Vals.setSetRes then
          let vb := (← instantiateMVars d.type).eq?.get!.2.1.getArg! 2
          let mut p := (mkApp P (← mkAppM ``Builder.finalize #[vb])).headBeta
          -- a predicate of the invariant's file: its definition
          for _ in [0:8] do
            let .const c _ := p.getAppFn | break
            unless isUserDef (← getEnv) c do break
            let some p' ← unfoldDefinition? p | break
            p := p'.headBeta
          let gv ← mkFreshExprSyntheticOpaqueMVar p
          let left ← closeData gv.mvarId! #[]
          unless left.isEmpty do return none
          let hv ← mkExpectedTypeHint (← instantiateMVars gv) (mkApp P (← mkAppM ``Builder.finalize #[vb]))
          return some (← mkAppM thm #[h0, hwf, hk, hv, d.toExpr])
        return some (← mkAppM thm #[h0, hwf, hk, d.toExpr]) : TacticM (Option Expr))
      match pf? with
      | some pf =>
        let (_, g') ← (← g.assert `hvals fact pf).intro1P
        replaceMainGoal [g']
        debugNote "check_dict_vals: the values of the dictionary written"
      | none =>
        let (_, g') ← (← g.assert `hvals mark (mkConst ``True.intro)).intro1P
        replaceMainGoal [g']
        debugNote "check_dict_vals: the values of the dictionary written not shown to satisfy the predicate"
      return
  throwError "check_dict_vals: nothing to add"

/-- `check_value_view`: a value of a dictionary, `v` (a variable), of which a hypothesis says the layout
(`Layout.At v.toCellRemaining [...]`): the slice written out as one of a cell whose bits are some bits,
then the fields. Fails if there is none. -/
elab "check_value_view" : tactic => onceFor `check_value_view <| withMainContext do
  let mut found : Option (LocalDecl × FVarId) := none
  for d in ← getLCtx do
    if d.isImplementationDetail || found.isSome then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Layout.At 2 || ty.isAppOfArity ``Layout.Exactly 2 do continue
    let c := ty.getArg! 0
    if c.isAppOfArity ``Slice.toCellRemaining 1 && c.appArg!.isFVar then found := some (d, c.appArg!.fvarId!)
  let some (d, v) := found | throwError "check_value_view: no value with a known layout"
  let h := mkIdent `hview
  let g ← (← getMainGoal).rename d.fvarId `hview
  replaceMainGoal [g]
  evalTactic (← `(tactic| simp only [Layout.At, Layout.Exactly, Layout.bitsOf, Layout.refsOf, Layout.OkAll,
    layout_fields, Array.append_assoc, Array.append_empty, Array.empty_append, Nat.reducePow, Nat.reduceSub,
    and_true, true_and] at $h:ident))
  let gs ← destructUser (← getMainGoal) #[] #[]
  let mut out := []
  for g in gs do
    let g ← g.withContext do
      let mut g := g
      let mut eqs : Array (Expr × Expr) := #[]
      for (f, thm) in [(``Cell.bits, ``Slice.view_bits), (``Cell.refs, ``Slice.view_refs)] do
        let e := mkApp (mkConst f) (← mkAppM ``Slice.toCellRemaining #[mkFVar v])
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let some (_, lhs, rhs) := (← instantiateMVars d.type).eq? | continue
          unless lhs == e do continue
          let (n, hn) ← sizeOf rhs
          let some hpos ← observing? (linProof (← mkAppM ``LT.lt #[mkNatLit 0, n]) (← atomFacts (← linOf n))) | break
          let f ← withLocalDeclD `x (mkConst ``Nat) fun x => do mkLambdaFVars #[x] (← mkAppM ``LT.lt #[mkNatLit 0, x])
          let hpos' ← mkEqMPR (← mkCongrArg f hn) hpos
          let pf ← mkAppM thm #[d.toExpr, hpos']
          eqs := eqs.push (pf, ← inferType pf)
          break
      if eqs.isEmpty then throwError "check_value_view: the value may be empty"
      for (pf, ty) in eqs do
        let (h, g1) ← (← g.assert `hview ty pf).intro1P
        let #[s] ← g1.cases h #[{ varNames := [`before, `hview] }] | throwError "check_value_view: cases"
        let #[s'] ← s.mvarId.cases s.fields[1]!.fvarId! #[{ varNames := [`hview, `hsize] }] | throwError "check_value_view: cases"
        g := s'.mvarId
      -- the slice written out; its position the length of what is before
      let #[s] ← g.cases v #[{ varNames := [`cell, `pos, `ref] }] | throwError "check_value_view: the slice"
      return s.mvarId
    let g ← Tactic.run g (evalTactic (← `(tactic| dsimp only at *)))
    let some g := g.head? | continue
    let g ← g.withContext do
      let mut g := g
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let some (_, lhs, rhs) := (← instantiateMVars d.type).eq? | continue
        if lhs.isAppOfArity ``Array.size 2 && lhs.appArg!.isFVar && rhs.isFVar then
          if let some g' ← observing? (subst g d.fvarId) then g := g'
      return g
    out := out ++ [g]
  replaceMainGoal out

/-- `check_dict_value`: `DICTIGET`/`DICTUGET` (not `REF`) on a dictionary known to be well-formed, by its map
(the module's docstring). Fails for any other instruction or dictionary. -/
elab "check_dict_value" : tactic => withMainContext do
  let (g, i, S) ← mainNextInstr "check_dict_value"
  let .dictGet true _ false := i | throwError "check_dict_value: not DICTIGET/DICTUGET"
  evalTactic (← `(tactic| vm_not_at_loop_head))
  let some root ← stackEntry? S 1 | throwError "check_dict_value: the stack"
  unless root.isAppOfArity ``Value.cell 1 do throwError "check_dict_value: no cell"
  let intOf (k : Nat) : TacticM Expr := do
    let some v ← stackEntry? S k | throwError "check_dict_value: the stack"
    let v ← whnfR v
    unless v.isAppOfArity ``Value.int 1 do throwError "check_dict_value: not an integer"
    let i ← whnfR v.appArg!
    unless i.isAppOfArity ``IntVal.num 1 do throwError "check_dict_value: not a number"
    return i.appArg!
  let n ← intOf 0
  let idx ← intOf 2
  let some hwf ← findWF? (← mkAppM ``Option.some #[root.appArg!]) (← mkAppM ``Int.toNat #[n])
    | throwError "check_dict_value: not known to be well-formed"
  let t ← instantiateMVars (← g.getType)
  let some r := t.find? (·.isAppOfArity ``VmState.runWith 3) | throwError "check_dict_value: no run"
  let fuel := r.getArg! 1
  let (_, iE, _, hbitsNe, hverLe, hdecEx) ← Exec.framedFacts S
  let iE ← whnfR iE
  let stk ← whnfR (← mkAppM ``VmState.stack #[S])
  let s := (← whnfR ((← whnfR (stk.getArg! 1)).getArg! 1)).getArg! 1
  let motive ← withLocalDeclD `r (mkConst ``StepResult) fun rv => do
    mkLambdaFVars #[rv] ((← kabstract t r).instantiate1 rv)
  let refl (e : Expr) : MetaM Expr := mkEqRefl e
  let hchain ← Exec.decideProof (← mkAppM ``LT.lt #[← whnfCore (← whnfR (← mkAppM ``VmState.chainJumps #[S])),
    mkConst ``freeNestedContJump])
  let f ← mkAppOptM ``Framed.runWith_dictGetInt_value #[S, none, none, s, idx, root.appArg!, n, iE.getArg! 1, hwf,
    ← refl (← mkAppM ``VmState.cc #[S]), ← refl (← mkAppM ``VmState.cp #[S]), hbitsNe, hverLe, hdecEx, hchain,
    ← refl (← mkAppM ``Regs.c2 #[← mkAppM ``VmState.regs #[S]]),
    ← refl (← mkAppM ``CommittedState.committed #[← mkAppM ``VmState.cstate #[S]]),
    ← refl (← mkAppM ``VmState.librariesRefused #[S]), ← refl (← mkAppM ``VmState.librariesMissed #[S]),
    ← refl (← mkAppM ``VmState.stack #[S]), motive]
  evalTactic (← `(tactic| check_mark_pos))
  let g ← getMainGoal
  let (f1, goals1) ← Exec.applyRest f 1 #[fuel]
  let (pf, goals2) ← Exec.applyRest f1 2 #[]
  unless ← isDefEq (← inferType pf) t do throwError "check_dict_value: the goal is not a property of the run"
  g.assign pf
  let goals := goals1 ++ goals2
  let tag ← g.getTag
  for m in goals do m.setTag tag
  replaceMainGoal goals.toList
  evalTactic (← `(tactic| (· intro r h; first
    | exact keeps_of_not_committed r h | exact keepsActs_of_not_committed r h)))
  -- (what is known of the value's fields before what the goal does not mention is cleared)
  evalTactic (← `(tactic| all_goals (intros; repeat check_dict_vals)))
  evalTactic (← `(tactic| all_goals try check_value_view))
  evalTactic (← `(tactic| all_goals (simp only [Framed.after]; vm_clear_unused)))
end Check

macro_rules
  | `(tactic| check_extra_step [$_args,*]) => `(tactic| first | check_dict_vals | check_value_view | check_dict_value)

end TvmLean
