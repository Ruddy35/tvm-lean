import TvmLean.Proofs.Engine.Search
import TvmLean.Proofs.Engine.Fallback
import TvmLean.Proofs.Engine.EndLemmas

/-!
# The engine: a run of `contract-check` by the engine

`engine_case [hints]`: one statement `RunsKeep C P stack G` (or `RunsKeepActs`) as `ran_case` (TvmLean/Proofs/Check/Tactic.lean)
states and closes it, the runs by the search of the engine (`solve`).
-/

namespace TvmLean.Engine

open TvmLean Framed Check

/-- The property of the runs of `x` from that of its symbolic state. -/
theorem good_run {Γ : Ctx} {n : Nat} {s : SState} {x : VmState} (h : Later Γ (n + 1) s) (hs : x.stack = denStack s.stack)
    (hr : x.regs = s.regs) (hcc : x.cc = s.cc.den) (hcp : x.cp = 0) (hgv : x.globalVersion = Γ.gv) (hl : x.libraries = Γ.libs)
    (hm : x.maxLibraryLoads = Γ.mll) (hch : x.chainJumps = 0) (hR : x.librariesRefused = #[]) (hM : x.librariesMissed = #[])
    (hc : ∀ r : StepResult, r.state.cstate = x.cstate → Γ.P r) : Γ.P (VmState.runWith execInstr n x) :=
  h.good n (Nat.lt_succ_self n) x ⟨hs, hr, hcc, hcp, hgv, hl, hm, by rw [hch]; exact Nat.zero_le _, hc⟩ hR hM

theorem keeps_uncommitted {P : Option Cell → Prop} {st : VmState} (h : st.cstate.committed = false) (r : StepResult)
    (hr : r.state.cstate = st.cstate) : Keeps P r := fun hc => by rw [hr, h] at hc; cases hc

theorem keepsActs_uncommitted {P : Option Cell → Prop} {A : Cell → Cell → Prop} {st : VmState} (h : st.cstate.committed = false)
    (r : StepResult) (hr : r.state.cstate = st.cstate) : KeepsActs P A r := fun hc => by rw [hr, h] at hc; cases hc

open Lean Meta Elab Tactic Exec

/-- A value of the model as a symbolic one. -/
def symVal (v : Expr) (fuel : Nat := 100) : MetaM Expr := do
  let fuel + 1 := fuel | return mkApp (mkConst ``SVal.any) v
  let v ← whnfR v
  match v.getAppFnArgs with
  | (``Value.int, #[i]) =>
    let i ← whnfR i
    match i.getAppFnArgs with
    | (``IntVal.num, #[n]) => return mkApp (mkConst ``SVal.int) n
    | _ => return mkApp (mkConst ``SVal.any) v
  | (``Value.cell, #[c]) => return mkApp (mkConst ``SVal.cell) c
  | (``Value.slice, #[s]) =>
    return mkApp4 (mkConst ``SVal.slice) (← mkAppM ``Slice.cell #[s]) (← mkAppM ``Slice.bitPos #[s]) (mkNatLit 0) (← mkAppM ``Slice.refPos #[s])
  | (``Value.null, _) => return mkConst ``SVal.null
  | (``Value.tuple, #[a]) =>
    if let some l ← arrayElems? a then return mkApp (mkConst ``SVal.tuple) (← mkListLit (mkConst ``SVal) (← l.toList.mapM (symVal · fuel)))
    return mkApp (mkConst ``SVal.any) v
  | _ => return mkApp (mkConst ``SVal.any) v
where
  arrayElems? (a : Expr) : MetaM (Option (Array Expr)) := do
    match a.getAppFnArgs with
    | (``List.toArray, #[_, l]) => return (l.listLit?).map fun (_, l) => l.toArray
    | (``Array.mk, #[_, l]) => return (l.listLit?).map fun (_, l) => l.toArray
    | _ => return none

def stackElems (a : Expr) (fuel : Nat := 1000) : MetaM (Array Expr) := do
  let fuel + 1 := fuel | throwError "engine: the stack is not written out: {a}"
  match a.getAppFnArgs with
  | (``Array.push, #[_, s, v]) => return (← stackElems s fuel).push v
  | (``List.toArray, #[_, l]) =>
    let some (_, l) := l.listLit? | throwError "engine: the stack"
    return l.toArray
  | _ =>
    let a' ← whnfR a
    if a' != a then return ← stackElems a' fuel
    throwError "engine: the stack is not written out: {a}"

/-- The current goal by the engine, what the search leaves by `S`; whether nothing is left. -/
def engineCore (S : Solver) : TacticM Bool := withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let r := t.appArg!
  let some (fuel, st) := (match r.getAppFnArgs with
    | (``VmState.runWith, #[_, f, s]) => some (f, s)
    | _ => none) | throwError "engine_run: not a run"
  let field (f : Name) : MetaM Expr := do
    projTerm (mkApp (mkConst (``VmState ++ f)) st)
  let gv ← field `globalVersion
  let mut lo := 0
  let mut hlo ← mkAppM ``Nat.zero_le #[gv]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    match d.type.getAppFnArgs with
    | (``LE.le, #[_, _, a, b]) => if b == gv then if let some k ← Meta.evalNat a |>.run then lo := k; hlo := d.toExpr
    | _ => pure ()
  let libs ← field `libraries
  let mll ← field `maxLibraryLoads
  let regs ← whnfCore (← field `regs)
  unless regs.isAppOfArity ``Regs.mk 7 do throwError "engine_run: the registers {regs}"
  let (Γ, hΓ, hcom) ← match t.getAppFnArgs with
    | (``Keeps, #[P, _]) => do
      let Γ := mkAppN (mkConst ``keepsCtx) #[P, gv, mkNatLit lo, libs, mll]
      pure (Γ, ← mkAppOptM ``keepsCtx_ok #[P, gv, mkNatLit lo, hlo, libs, mll], ← mkAppOptM ``keeps_uncommitted #[P, st])
    | (``KeepsActs, #[P, A, _]) => do
      let Γ := mkAppN (mkConst ``keepsActsCtx) #[P, A, gv, mkNatLit lo, libs, mll]
      pure (Γ, ← mkAppOptM ``keepsActsCtx_ok #[P, A, gv, mkNatLit lo, hlo, libs, mll], ← mkAppOptM ``keepsActs_uncommitted #[P, A, st])
    | _ => throwError "engine_run: the goal"
  -- the code
  let cc ← whnfR (← field `cc)
  let some code := (match cc.getAppFnArgs with | (``Continuation.ordinary, #[c, _, _, _]) => some c | _ => none) | throwError "engine_run: cc"
  let elems ← stackElems (← field `stack)
  let key ← match elems.back? with
    | some v => match (← symVal v).getAppFnArgs with
      | (``SVal.int, #[n]) => do
        let n ← kwhnf n
        match n.getAppFnArgs with
        | (``Int.ofNat, #[k]) => if let .lit (.natVal k) ← kwhnf k then pure (Int.ofNat k) else pure 0
        | (``Int.negSucc, #[k]) => if let .lit (.natVal k) ← kwhnf k then pure (Int.negSucc k) else pure 0
        | _ => pure 0
      | _ => pure 0
    | none => pure 0
  let t0 ← IO.monoMsNow
  let c := mkApp (mkConst ``Code.unk) code
  let stk ← mkListLit (mkConst ``SVal) (← elems.toList.reverse.mapM fun v => symVal v)
  let q (n : Int) := mkApp (mkConst ``SCont.quit) (toExpr n)
  let ccS := mkApp3 (mkConst ``SCont.code) code c (mkConst ``SRegs.none)
  let c7 ← stackElems regs.appArg!
  let c7 ← mkListLit (mkConst ``SVal) (← c7.toList.mapM fun v => symVal v)
  let s0 := mkAppN (mkConst ``SState.mk) #[stk, q 0, q 1, mkConst ``SCont.excQuit, ccS, regs.getArg! 4, regs.getArg! 5, c7, ccS, mkNatLit 0]
  let n ← mkAppM ``Nat.succ #[fuel]
  let s0 ← normState s0
  segments.set 0
  decodeMs.set 0
  whnfMs.set 0
  omegaMs.set 0
  -- the data that a loop keeps: the invariant itself
  let data? ← match Γ.getAppFnArgs with
    | (``keepsCtx, #[P, gv', lo', libs', mll']) => do
      let q := .lam `c (mkConst ``Cell) (mkApp P (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Cell) (.bvar 0))) .default
      pure (some (q, fun c h => mkAppN (mkConst ``atEnd_data) #[P, gv', lo', libs', mll', c, h]))
    | _ => pure none
  let cx : Cx := { Γ, hΓ, n, key, steps := engine.steps.get (← getOptions), data? }
  let g0 ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``Later) Γ n s0)
  let ok ← solve S cx g0.mvarId! 100000
  let pf := g0
  let t2 ← IO.monoMsNow
  let rfl' (a : Expr) : MetaM Expr := mkEqRefl a
  let mut args := #[pf]
  for f in #[`stack, `regs, `cc, `cp, `globalVersion, `libraries, `maxLibraryLoads, `chainJumps, `librariesRefused, `librariesMissed] do
    args := args.push (← rfl' (← mkAppM (``VmState ++ f) #[st]))
  let h0 ← mkEqRefl (mkConst ``Bool.false)
  args := args.push (mkApp hcom h0)
  let pf := mkAppN (mkConst ``good_run) (#[Γ, fuel, s0, st] ++ args)
  let dec ← decodeMs.get
  trc s!"code {dec} ms ({← builtInstrs.get} instructions), search {t2 - t0 - dec} ms ({← whnfMs.get} of it evaluation, {← omegaMs.get} omega), {← segments.get} segments, {← S.hits.get} states met again"
  g.assign (← mkExpectedTypeHint pf t)
  replaceMainGoal []
  return ok

/-- `x` within `hb` heartbeats, those of `maxHeartbeats`, else `none`. -/
def bounded {α : Type} (hb : Nat) (x : MetaM α) : MetaM (Option α) := do
  let s ← saveState
  tryCatchRuntimeEx
    (do return some (← withCurrHeartbeats <| withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := hb * 1000 }) x))
    (fun _ => do s.restore; return none)

/-- The equations of the definitions the rules use. -/
def ownDefs : Array Name := #[``fits_def, ``dictRef_def, ``dictRefs_def, ``storeMaybe_some, ``storeMaybe_none, ``storeMaybe_ite, ``storeSlice_def,
  ``room_def, ``gramsLen_def, ``bytesLen_def, ``twosBits_def, ``trailing_def, ``wfNone_def]

/-- The simplifier of the steps with the equations `names`. -/
def withOwn (S : Check.StepSimp) (names : Array Name) : MetaM Check.StepSimp := do
  let mut thms : SimpTheorems := {}
  for n in names do thms ← thms.addConst n
  return { S with ctx := S.ctx.setSimpTheorems (S.ctx.simpTheorems.push thms) }

/-- The end of a path: `Γ.End ec c4 c5`, or `Γ.Com c4 c5`: at once, if the action list and the data are known; else simplified by
the lemmas of the steps, closed by `commitPath`. `S`: of all the definitions of the rules; `SH`: of `Fits` alone, for the conditions
of the path. -/
def closeEnd (S SH : Check.StepSimp) (old : Std.HashSet FVarId) (g : MVarId) (args : Array Syntax) : TacticM (Option MessageData) :=
    g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let commit := ty.isAppOf ``AtCom
  let Γargs := (ty.getArg! 0).getAppArgs
  let plain := (ty.getArg! 0).isAppOf ``keepsCtx
  unless plain || (ty.getArg! 0).isAppOf ``keepsActsCtx do throwError "engine: the end of a path of another context"
  let c4 := ty.appFn!.appArg!
  let c5 := ty.appArg!
  let some4 := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Cell) c4
  -- the arguments of the context, then `ec` (not at a `COMMIT`), `c4`, `c5`
  let targs := Γargs ++ ty.getAppArgs[1:].toArray
  -- the action list by its actions, without a look at the messages
  let acts? ← if plain then safeActs? c5 else pure none
  if let some h := acts? then
    if let some hp ← known? (mkApp Γargs[0]! some4) then
      g.assign (mkApp2 (mkAppN (mkConst (if commit then ``atCom_both else ``atEnd_both)) targs) h hp)
      return none
  let data := mkApp Γargs[0]! some4 |>.headBeta
  let acts := if acts?.isSome then mkApp (mkConst ``SafeActs) (mkConst ``Cell.empty)
    else if plain then mkApp (mkConst ``SafeActs) c5 else mkApp2 Γargs[1]! c4 c5 |>.headBeta
  let t := .forallE `h (mkConst ``True) (mkApp2 (mkConst ``And) data acts) .default
  let g1 ← mkFreshExprSyntheticOpaqueMVar t
  g.assign (match acts? with
    | some h => mkApp2 (mkAppN (mkConst (if commit then ``atCom_acts else ``atEnd_acts)) targs) h g1
    | none => mkApp (mkAppN (mkConst (match plain, commit with
        | true, false => ``atEnd_keeps | true, true => ``atCom_keeps | false, false => ``atEnd_keepsActs | false, true => ``atCom_keepsActs)) targs) g1)
  closeGoal S SH old commit args g1.mvarId! 8
where
  /-- The end stated as `True → P (some c4) ∧ …`: by cases on the dictionaries in it that a write left (a root or none). -/
  closeGoal (S SH : Check.StepSimp) (old : Std.HashSet FVarId) (commit : Bool) (args : Array Syntax) (g : MVarId) (fuel : Nat) :
      TacticM (Option MessageData) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let vars := (collectFVars {} t).fvarSet
  if let fuel + 1 := fuel then
    for v in vars.toList do
      if !old.contains v && (← v.getType).isAppOfArity ``Option 1 && (← v.getType).appArg!.isConstOf ``Cell then
        for c in ← g.cases v do
          if let some m ← closeGoal S SH old commit args c.mvarId fuel then return some m
        return none
  -- the conditions that share a variable with the end
  let own := ownDefs.filter fun n => #[``dictRef_def, ``dictRefs_def, ``gramsLen_def, ``bytesLen_def, ``trailing_def].contains n &&
    (t.find? fun e => e.isConstOf (match n with
      | ``dictRef_def => ``dictRef | ``dictRefs_def => ``dictRefs | ``gramsLen_def => ``gramsLen | ``bytesLen_def => ``bytesLen
      | _ => ``trailing)).isSome
  let SH ← if own.isEmpty then pure SH else withOwn SH own
  let SH ← if own.contains ``dictRef_def then pure SH else withOwn SH #[``dictRef_def]
  let g ← simpHyps SH old vars g
  g.withContext do
  let t0 ← IO.monoMsNow
  let r := (← bounded 400000 (S.run t)).getD { expr := t }
  trc s!"end simplified in {(← IO.monoMsNow) - t0} ms, {t.sizeWithoutSharing} nodes; {r.expr.sizeWithoutSharing}"
  let g ← match r.proof? with
    | some p => g.replaceTargetEq r.expr p
    | none => g.replaceTargetDefEq r.expr
  let r ← commitPath g args (Check.notShown ++ if commit then "a COMMIT (the data and actions are committed)" else
    "a normal exit (the data and actions are committed)") none
  if r.isSome then return r
  let left ← (← getMVarsNoDelayed (← instantiateMVars (mkMVar g))).filterM fun m => return !(← m.isAssigned)
  if left.isEmpty then return none
  return some m!"  path: {Check.notShown}a part left unproved: {left.toList}"
  /-- A proof of the data's condition seen at once: a hypothesis (the data not changed), or a condition that is `True`. -/
  known? (p : Expr) : MetaM (Option Expr) := do
    for d in ← getLCtx do
      if !d.isImplementationDetail && d.type == p then return d.toExpr
    let mut q := p
    for _ in [0:4] do
      q := q.headBeta
      if q.isConstOf ``True then return some (mkExpectedPropHint (mkConst ``True.intro) p)
      let some q' ← delta? q | return none
      q := q'
    return none
  /-- The conditions of the path on the variables `vars` simplified, but those on large terms (a message built, read again) and
  those that take long. -/
  simpHyps (SH : Check.StepSimp) (old : Std.HashSet FVarId) (vars : FVarIdSet) (g : MVarId) : TacticM MVarId := do
    let mut g := g
    for d in ← g.withContext getLCtx do
      if d.isImplementationDetail || old.contains d.fvarId then continue
      let t0 ← IO.monoMsNow
      let r? ← g.withContext do
        unless ← isProp d.type do return none
        let ty ← instantiateMVars d.type
        if ty.sizeWithoutSharing > 4000 then return none
        unless (collectFVars {} ty).fvarSet.any vars.contains do return none
        return (← bounded 40000 (SH.run ty)).map (ty, ·)
      if let some (ty, r) := r? then
        if r.expr.isTrue then g ← g.tryClear d.fvarId
        else
          let g' ← g.withContext do
            let pf := match r.proof? with
              | some p => mkApp4 (mkConst ``Eq.mp [0]) ty r.expr p d.toExpr
              | none => mkExpectedPropHint d.toExpr r.expr
            -- an implication whose premise is a condition of the path
            if r.expr.isArrow then
              if r.expr.bindingDomain!.isConstOf ``True then
                return ← g.assert d.userName r.expr.bindingBody! (mkApp pf (mkConst ``True.intro))
              for h in ← getLCtx do
                if !h.isImplementationDetail && h.type == r.expr.bindingDomain! then
                  return ← g.assert d.userName r.expr.bindingBody! (mkApp pf h.toExpr)
            if r.expr == ty then return g
            g.assert d.userName r.expr pf
          if g' == g then continue
          let (_, g') ← g'.intro1P
          g ← g'.tryClear d.fvarId
      if (← IO.monoMsNow) - t0 > 1000 then
        trc s!"    hyp {(← IO.monoMsNow) - t0} ms: {((← g.withContext do ppExpr d.type).pretty 200).take 1500}"
    return g

register_option engine.fallback : Bool := {
  defValue := true
  descr := "what the engine does not finish goes on by the steps of `ran_case`: a state it has no rule for, else the whole \
    statement" }

syntax (name := engineCase) "engine_case" " [" Lean.Parser.Tactic.simpArg,* "]" (checkLoopInv)* : tactic

/-- The invariants of the loops bound while the parameters of the invariant are variables (as `ran_case` does). -/
def bindLoopInvs (loops : Array (TSyntax `TvmLean.Check.checkLoopInv)) : TacticM (Array (TSyntax `TvmLean.Check.checkLoopInv)) := do
  let mut loops' := #[]
  for (l, i) in loops.zipIdx do
    let nm := mkIdent (Name.mkSimple s!"loopInv{i}")
    let P : Term := ⟨l.raw[4]⟩
    evalTactic (← `(tactic| let $nm:ident := $P))
    let k : TSyntax `num := ⟨l.raw[2]⟩
    loops' := loops'.push (← `(checkLoopInv| (loop $k := $nm)))
  return loops'

/-- One statement `RunsKeep` or `RunsKeepActs` by the engine: the reports of what is left. `fallback`: a state without a rule
goes on by `check_paths`, and the search ends at the first thing left. -/
def engineAlone (args : Syntax.TSepArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpLemma] ",") (loops : Array (TSyntax `TvmLean.Check.checkLoopInv))
    (fallback : Bool) : TacticM (Array MessageData) := do
  let mut g ← getMainGoal
  for _ in [0:64] do
    unless (← instantiateMVars (← g.getType)).isForall do break
    let (_, g') ← g.intro1P
    g := g'
  replaceMainGoal [g]
  let loops ← bindLoopInvs loops
  evalTactic (← `(tactic| first | unfold TvmLean.Check.RunsKeep | unfold TvmLean.Check.RunsKeepActs))
  let (_, gr) ← (← getMainGoal).introN 13
    [`data, `hP, `c7, `gl, `gm, `gc, `gv, `hgv, `libs, `mdd, `mll, `lc, `fuel]
  replaceMainGoal [gr]
  let hP := mkIdent `hP
  let hgv := mkIdent `hgv
  evalTactic (← `(tactic| try dsimp only at $hgv:ident))
  evalTactic (← `(tactic| check_destruct $hP [$args,*]))
  evalTactic (← `(tactic| all_goals try simp only [Nat.reducePow] at *))
  evalTactic (← `(tactic| all_goals simp only [TvmLean.Check.start, computePhaseInit, VmState.initial,
    computePhaseStack, TvmLean.Check.tickTockStack, Regs.initial, Option.getD_some, reduceIte, $args,*]))
  let S₀ ← Check.stepSimp args.getElems
  let S ← withOwn S₀ ownDefs
  let SH ← withOwn S₀ #[``fits_def, ``wfNone_def]
  let reports ← IO.mkRef (#[] : Array MessageData)
  for g₁ in ← getGoals do
    if fallback && !(← reports.get).isEmpty then break
    setGoals [g₁]
    let old := (← g₁.withContext getLCtx).getFVarIds.foldl (·.insert ·) ({} : Std.HashSet FVarId)
    discard <| engineCore {
      finish := fun _ g => do
        let t0 ← IO.monoMsNow
        let r ← closeEnd S SH old g args.elemsAndSeps
        trc s!"end: {(← IO.monoMsNow) - t0} ms, {if r.isSome then "not closed" else "closed"}"
        return r
      turn := fun g => do
        unless (← g.withContext getLCtx).findFromUserName? `hdata |>.isSome do return [g]
        let goals ← getGoals
        setGoals [g]
        let h := mkIdent `hdata
        evalTactic (← `(tactic| try check_destruct $h [$args,*]))
        let gs ← getGoals
        setGoals goals
        return gs
      blocked := fun why _ g => do
        let s := (← instantiateMVars (← g.getType)).getArg! 2
        let at' ← g.withContext (placeStr s)
        let m := m!"  path: {Check.stoppedNoRule}(the engine: {why}), at {at'}"
        trc s!"blocked: {why} at {at'}"
        unless fallback && (s.getArg! 9).nat? == some 0 do return #[m]
        let t0 ← IO.monoMsNow
        let goals ← getGoals
        try
          setGoals [g]
          evalTactic (← `(tactic| engine_unfold))
          evalTactic (← `(tactic| check_paths [$hgv:ident, $args,*] $loops*))
          trc s!"  by check_paths in {(← IO.monoMsNow) - t0} ms"
          return #[]
        catch e =>
          trc s!"  not by check_paths, {(← IO.monoMsNow) - t0} ms"
          return #[m ++ m!"\n" ++ e.toMessageData]
        finally setGoals goals
      reports
      memo := ← IO.mkRef {}
      hits := ← IO.mkRef 0
      stop := fallback }
  setGoals []
  reports.get

/-- `engine_case [hints] (loop k := Q)*`: as `ran_case`, by the engine; what it does not finish by `ran_case` (without
`engine.fallback`: reported). A path the engine reports as run to its end says no more of the invariant than one of
`ran_case`: after a loop or a write to a dictionary the engine knows less of the state. -/
@[tactic engineCase] def evalEngineCase : Tactic := fun stx => do
  match stx with
  | `(tactic| engine_case [$args,*] $loops:checkLoopInv*) =>
    let fallback := engine.fallback.get (← getOptions)
    let saved ← saveState
    let left ← try engineAlone args loops fallback
      catch e => if e.isRuntime then throw e else pure #[m!"  path: {Check.stoppedNoRule}(the engine: {e.toMessageData})"]
    if left.isEmpty then return
    unless fallback do throwReports left
    trc s!"the whole by ran_case, at {← IO.monoMsNow}: {((← left[0]!.toString).take 600)}"
    saved.restore
    evalTactic (← `(tactic| ran_case [$args,*] $loops*))
  | _ => throwUnsupportedSyntax

end TvmLean.Engine
