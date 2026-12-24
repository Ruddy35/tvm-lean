import TvmLean.Proofs.Exec.PaysIf
import TvmLean.Proofs.Check.Tactic
import TvmLean.Proofs.Exec.FineStep
import TvmLean.Proofs.Exec.FramedDict
import TvmLean.Proofs.Exec.FramedDictSlice
import TvmLean.Proofs.Exec.FramedConfig
import TvmLean.Proofs.Exec.FramedAddr
import TvmLean.Proofs.Exec.FramedStdAddr
import TvmLean.Proofs.Exec.FramedDictMinMax
import TvmLean.Proofs.Exec.FramedDictNear
import TvmLean.Proofs.Exec.FramedDictSet
import TvmLean.Proofs.Exec.FramedDictOptRef
import TvmLean.Proofs.Exec.FramedDictPfx
import TvmLean.Proofs.Exec.FramedDictSubdict
import TvmLean.Proofs.Exec.FramedFees
import TvmLean.Proofs.Exec.FramedDictGetRef
import TvmLean.Proofs.Exec.FramedDictDel

/-!
# The framed instructions after a `COMMIT`

The framed rules (TvmLean/Proofs/Exec/Framed*.lean: an instruction on a cell, a dictionary, an address the run does not
know) are stated for a run that has committed nothing: the path of their exception then commits nothing. A wallet that
commits its seqno before it reads the messages it sends (highload v3, v4 and v5) reads all of them after a `COMMIT`, and each
exception of each read was followed to its end, by its number: hundreds of steps for one `CTOS`. What an exception leaves
then is the state the `COMMIT` committed, shown good once (`proveGood`): `runWith_framed_cs` is the framed rule for any
committed state, and `framedAny` takes it where the state is committed.
-/

namespace TvmLean.Framed

open TvmLean

/-- `runWith_framed` for any committed state `cs`; the count of signature checks is any after it. -/
theorem runWith_framed_cs {cs : CommittedState} {i : Instr} {Ok : Stack → Prop} {st : VmState} {code rest : Slice}
    (h : AtFine cs i st code rest) (hc2 : st.regs.c2 = .excQuit)
    (hexec : ∀ st0 : VmState, st0.stack = st.stack → st0.regs = st.regs → ExecFramed i Ok st0)
    (hr : st.librariesRefused = #[]) (hm : st.librariesMissed = #[])
    (P : StepResult → Prop) (hP : Ends P cs st) (fuel : Nat)
    (hok : ∀ ck s' g lc ll n, n < fuel → Ok s' →
      P (VmState.runWith execInstr n { after st rest s' g lc ll with chksgnCounter := ck })) :
    P (VmState.runWith execInstr fuel st) := by
  refine runWith_fine h hr hm hP (fun g R => ?_)
  obtain ⟨hf, hstk, herr, hnone⟩ := hexec (before st rest g R) rfl rfl
  generalize hX : ExceptT.run (execInstr i) (before st rest g R) = X at hf hstk herr hnone
  obtain ⟨r, s'⟩ := X
  simp only at hf hstk herr hnone
  have hmiss : st.maxLibraryLoads = none → s'.librariesMissed = #[] := fun hn => hnone hn
  have hcs : s'.cstate = cs := by rw [hf]; exact h.com
  have href : s'.librariesRefused = R := by rw [hf]; rfl
  cases r with
  | error e => exact Fine.error hcs href hmiss (herr e rfl) (by rw [hf]; exact hc2)
  | ok u =>
    refine Fine.ok hcs href hmiss (fun g' lc' ll' ck n hn => ?_)
    have := hok ck s'.stack g' lc' ll' n hn (hstk rfl)
    have e : ({ after st rest s'.stack g' lc' ll' with chksgnCounter := ck } : VmState) = onward s' g' lc' ll' ck := by
      rw [hf]
      simp only [after, onward, before, hr, hm]
    rw [← e]
    exact this

end TvmLean.Framed

namespace TvmLean.Check

open Lean Meta Elab Tactic

theorem good_of_none {P : Option Cell → Prop} {A : Cell → Cell → Prop} {cs : CommittedState} (h : cs.committed = false) :
    cs.committed = true → P (some cs.c4) ∧ A cs.c4 cs.c5 := fun h' => absurd (h.symm.trans h') Bool.false_ne_true

theorem good_of_commit {P : Option Cell → Prop} {A : Cell → Cell → Prop} {cs : CommittedState}
    (h : P (some cs.c4) ∧ A cs.c4 cs.c5) : cs.committed = true → P (some cs.c4) ∧ A cs.c4 cs.c5 := fun _ => h

/-- A result that commits nothing more than `cs` keeps `P` if `cs` does. -/
theorem keeps_of_cstate {P : Option Cell → Prop} {cs : CommittedState}
    (h : cs.committed = true → P (some cs.c4) ∧ SafeActs cs.c5) (r : StepResult) (hr : r.state.cstate = cs) :
    Keeps P r := by
  intro h'
  rw [hr] at h' ⊢
  exact h h'

theorem keepsActs_of_cstate {P : Option Cell → Prop} {A : Cell → Cell → Prop} {cs : CommittedState}
    (h : cs.committed = true → P (some cs.c4) ∧ A cs.c4 cs.c5) (r : StepResult) (hr : r.state.cstate = cs) :
    KeepsActs P A r := by
  intro h'
  rw [hr] at h' ⊢
  exact h h'

/-- A result that commits nothing more than `cs`, which nothing committed, satisfies `MapsTo`. -/
theorem mapsTo_of_cstate_none {κ : Kept} {Q : Int → Cell → Cell → Prop} {cs : CommittedState} (h : cs.committed = false)
    (r : StepResult) (hr : r.state.cstate = cs) : MapsTo κ Q r :=
  mapsTo_of_not_committed r (by rw [hr]; exact h)

/-- A result that commits nothing more than `cs` satisfies `MapsTo` if `Q` holds of `cs` with any exit code. -/
theorem mapsTo_of_cstate {κ : Kept} {Q : Int → Cell → Cell → Prop} {cs : CommittedState}
    (h : ∀ x, Q x cs.c4 cs.c5) (r : StepResult) (hr : r.state.cstate = cs) : MapsTo κ Q r := by
  intro _
  rw [hr]
  exact h _

/-- What the exploration of the behaviour map (TvmLean/Proofs/Check/Map.lean, goals `MapsTo`) is told by a fast
step: its predicate `Q` is a variable whose cases it collects. -/
structure MapHooks where
  /-- A proof of `∀ x, Q x c4 c5` for the goal `t` and the state `c4`, `c5` that a `COMMIT` of the path committed. -/
  commit : (t c4 c5 : Expr) → MetaM Expr
  /-- An exception that ends the run of the goal's predicate, with the number `e` (an `Int`), under the
  hypotheses of the current context. -/
  dead : (e : Expr) → MetaM Unit
  /-- How many ends there are, and back to as many (a step that fails did not say anything). -/
  mark : IO Nat
  reset : Nat → IO Unit

initialize mapHooks : IO.Ref (Option MapHooks) ← IO.mkRef none

/-- Says to the map (`MapHooks.dead`) that a run ends with the exception `e`, if `pred` is that of a map; on the checker's output,
that a run of the probe fails after it has accepted the gas (`Accepted`) and committed nothing. -/
def sayDead (pred e : Expr) : MetaM Unit := do
  if pred.isAppOf ``MapsTo then
    if let some h ← mapHooks.get then h.dead e
  else
    let mut accepted := false
    for d in ← getLCtx do
      if d.type.isConstOf ``Accepted then accepted := true
      if d.userName.eraseMacroScopes == `hcommitted then return
    if accepted then
      let e ← instantiateMVars e
      let e := match ← getIntValue? (← whnfD e) with
        | some n => toString n
        | none => "?"
      progressLine s!"[accepted, fails] {e}"

/-- `MapHooks.mark`, `MapHooks.reset`, of the map if there is one. -/
def deadMark : IO Nat := do
  match ← mapHooks.get with
  | some h => h.mark
  | none => return 0

@[inherit_doc deadMark] def deadReset (n : Nat) : IO Unit := do
  if let some h ← mapHooks.get then h.reset n


/-- A proof by `rfl` of `a = b`, checked. -/
def rflProof (a b : Expr) : MetaM Expr := do
  unless ← withTransparency .default (isDefEq a b) do throwError "check_fast_step: {a} is not {b}"
  mkExpectedTypeHint (← mkEqRefl b) (← mkEq a b)

/-- Whether the committed state `cs` is known to hold nothing. -/
def nothingCommitted (cs : Expr) : MetaM Bool := do
  if cs.isConstOf ``CommittedState.empty then return true
  return (← whnfR (← projTerm (mkApp (mkConst ``CommittedState.committed) cs))).isConstOf ``Bool.false

/-- That the committed state `cs` satisfies the invariant `P` and the condition `acts` on the data and the actions. -/
def goodType (P acts cs : Expr) : MetaM Expr := do
  let field (n : Name) : MetaM Expr := projTerm (mkApp (mkConst n) cs)
  let c4 ← field ``CommittedState.c4
  mkAppM ``And #[(mkApp P (← mkAppM ``Option.some #[c4])).headBeta,
    (mkApp2 acts c4 (← field ``CommittedState.c5)).headBeta]

/-- A proof of `cs.committed = true → P (some cs.c4) ∧ acts cs.c4 cs.c5`, when nothing was committed or a hypothesis
says it (`proveGood` made it one). -/
def goodState (P acts cs : Expr) (_args : Array Syntax) : MetaM (Option Expr) := do
  let committed := mkApp (mkConst ``CommittedState.committed) cs
  if cs.isConstOf ``CommittedState.empty || (← whnfR (← projTerm committed)).isConstOf ``Bool.false then
    return ← mkAppOptM ``good_of_none #[P, acts, cs, ← rflProof committed (mkConst ``Bool.false)]
  let ty ← goodType P acts cs
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← withReducible (isDefEq d.type ty) then return ← mkAppOptM ``good_of_commit #[P, acts, cs, d.toExpr]
  return none

/-- `goodType` of a state a `COMMIT` commits, with its proof (`commitPath`). -/
def proveGood (P acts cs : Expr) (args : Array Syntax) : TacticM (Expr × Expr) := do
  let ty ← goodType P acts cs
  let m ← mkFreshExprSyntheticOpaqueMVar (← mkArrow (mkConst ``True) ty)
  if (← timed "the state committed" (commitPath m.mvarId! args "" none)).isSome then
    throwError "check_fast_step: the state committed is not shown good"
  return (ty, mkApp (← instantiateMVars m) (mkConst ``True.intro))

/-- What the goal `t` (`Keeps`, `KeepsActs`) asks of the data and the action list committed. -/
def actsOf (t : Expr) : Expr :=
  if t.isAppOfArity ``KeepsActs 3 then t.getArg! 1 else mkLambda `c4 .default (mkConst ``Cell) (mkConst ``SafeActs)

/-- What is to be known of the state `cs` that a `COMMIT` committed, for the goal `t`, with its proof
(`proveGood`; of a map, `MapHooks.commit`). -/
def committedGood (t cs : Expr) (args : Array Syntax) : TacticM (Expr × Expr) := do
  unless t.isAppOfArity ``MapsTo 3 do return ← proveGood (t.getArg! 0) (actsOf t) cs args
  let some hooks ← mapHooks.get | throwError "check_fast_step: a map without its exploration"
  let c4 ← projTerm (mkApp (mkConst ``CommittedState.c4) cs)
  let c5 ← projTerm (mkApp (mkConst ``CommittedState.c5) cs)
  let pf ← hooks.commit t c4 c5
  let ty ← withLocalDeclD `x (mkConst ``Int) fun x => mkForallFVars #[x] (mkApp3 (t.getArg! 1) x c4 c5)
  return (ty, pf)

/-- `∀ r, r.state.cstate = cs → pred r` for the goal `t` by `h`, which `committedGood` made of `cs`. -/
def deadOfGood (t cs h : Expr) : MetaM Expr := do
  if t.isAppOfArity ``MapsTo 3 then
    return ← mkAppOptM ``mapsTo_of_cstate #[t.getArg! 0, t.getArg! 1, cs, h]
  let P := t.getArg! 0
  let good ← mkAppOptM ``good_of_commit #[P, actsOf t, cs, h]
  if t.isAppOfArity ``KeepsActs 3 then mkAppOptM ``keepsActs_of_cstate #[P, actsOf t, cs, good]
  else mkAppOptM ``keeps_of_cstate #[P, cs, good]

/-- `∀ r, r.state.cstate = cs → pred r` for the goal `t`, when nothing was committed or a hypothesis
(`committedGood` made it one) says what is to be known of `cs`. -/
def deadOf? (t cs : Expr) (args : Array Syntax) : MetaM (Option Expr) := do
  let P := t.getArg! 0
  if t.isAppOfArity ``MapsTo 3 then
    let committed := mkApp (mkConst ``CommittedState.committed) cs
    if cs.isConstOf ``CommittedState.empty || (← whnfR (← projTerm committed)).isConstOf ``Bool.false then
      return ← mkAppOptM ``mapsTo_of_cstate_none #[P, t.getArg! 1, cs, ← rflProof committed (mkConst ``Bool.false)]
    let c4 ← projTerm (mkApp (mkConst ``CommittedState.c4) cs)
    let c5 ← projTerm (mkApp (mkConst ``CommittedState.c5) cs)
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let .forallE _ _ b _ := d.type | continue
      unless b.isApp && b.getAppFn == (t.getArg! 1).getAppFn do continue
      if (← instantiateMVars b) == mkApp3 (t.getArg! 1) (.bvar 0) c4 c5 then return ← deadOfGood t cs d.toExpr
    return none
  let some good ← goodState P (actsOf t) cs args | return none
  if t.isAppOfArity ``KeepsActs 3 then mkAppOptM ``keepsActs_of_cstate #[P, actsOf t, cs, good]
  else mkAppOptM ``keeps_of_cstate #[P, cs, good]


/-- The rules of the framed instructions (`ExecFramed i Ok st`, given the form of the stack). -/
def framedRules : List Name :=
  [``Framed.ctos_framed, ``Framed.dictGetInt_framed, ``Framed.dictGetSlice_framed, ``Framed.dictGetRef_framed, ``Framed.dictDel_framed,
    ``Framed.configParam_framed,
    ``Framed.rewriteVarAddr_framed, ``Framed.rewriteStdAddr_framed, ``Framed.minMax_framed, ``Framed.near_framed,
    ``Framed.dictSet_framed, ``Framed.dictSetB_framed, ``Framed.replaceB_framed, ``Framed.getOptRef_framed,
    ``Framed.setGetOptRef_framed, ``Framed.getStorageFee_framed, ``Framed.getGasFee_framed,
    ``Framed.getGasFeeSimple_framed, ``Framed.getForwardFee_framed, ``Framed.getForwardFeeSimple_framed,
    ``Framed.getOriginalFwdFee_framed]

/-- A proof of `∀ st0, st0.stack = S.stack → st0.regs = S.regs → ExecFramed i Ok st0` by one of `framedRules`, with
`Ok`. -/
def framedRule? (S i : Expr) : MetaM (Option (Expr × Expr)) := do
  let stk ← whnfR (← mkAppM ``VmState.stack #[S])
  let regs ← mkAppM ``VmState.regs #[S]
  for rule in framedRules do
    let s ← saveState
    try
      let r ← withLocalDeclD `st0 (mkConst ``VmState) fun st0 => do
        let hsTy ← mkEq (mkApp (mkConst ``VmState.stack) st0) (← mkAppM ``VmState.stack #[S])
        withLocalDeclD `hs hsTy fun hs => do
        withLocalDeclD `hregs (← mkEq (mkApp (mkConst ``VmState.regs) st0) regs) fun hregs => do
          let c ← mkConstWithFreshMVarLevels rule
          let (ms, _, concl) ← forallMetaTelescope (← inferType c)
          unless concl.isAppOfArity ``Framed.ExecFramed 3 do failure
          unless ← withReducible (isDefEq (concl.getArg! 0) i) do failure
          unless ← isDefEq (concl.getArg! 2) st0 do failure
          for m in ms do
            if ← m.mvarId!.isAssigned then continue
            let ty ← instantiateMVars (← inferType m)
            unless ← isProp ty do continue
            let some (_, l, r) := ty.eq? | failure
            if l.isAppOfArity ``VmState.stack 1 then
              unless ← isDefEq r stk do failure
              m.mvarId!.assign (← mkExpectedTypeHint hs (← instantiateMVars ty))
            else m.mvarId!.assign (← rflProof l r)
          let pf ← instantiateMVars (mkAppN c ms)
          if pf.hasExprMVar then failure
          return (← instantiateMVars (concl.getArg! 1), ← mkLambdaFVars #[st0, hs, hregs] pf)
      return some r
    catch _ => s.restore
  return none

/-- The committed state of the state `S`, if something may be committed in it. -/
def committedState? (S : Expr) : MetaM (Option Expr) := do
  let cs ← projTerm (← mkAppM ``VmState.cstate #[S])
  return if ← nothingCommitted cs then none else some cs

/-- A framed instruction from the state `S`, whatever is committed in it, by `runWith_framed_cs` and one of `framedRules`:
the goal of the run that goes on, `∀ s' g lc ll fuel, fuel < _ → Ok s' → _`. The path of an exception is closed here.
`maps`: of a behaviour map too. -/
def framedBy (S : Expr) (maps : Bool := false) : TacticM Unit := withMainContext do
  let cs ← projTerm (← mkAppM ``VmState.cstate #[S])
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, r) ← keepsParts? t | throwError "check_framed: not a run"
  -- (a map keeps what an instruction gave: `foundStep`, or the fast step)
  if t.isAppOfArity ``MapsTo 3 && !maps then throwError "check_framed: a map"
  if t.isAppOfArity ``PaysIf 2 then return ← go g t r cs none
  match ← deadOf? t cs #[] with
  | some dead => go g t r cs dead
  | none =>
    -- shown good for the first time: a hypothesis from now on
    let (ty, pf) ← committedGood t cs #[]
    let (h, g) ← (← g.assert `hcommitted ty pf).intro1P
    g.withContext do go g t r cs (some (← deadOfGood t cs (mkFVar h)))
where
  go (g : MVarId) (t r cs : Expr) (dead : Option Expr) : TacticM Unit := do
    let S := r.getArg! 2
    let (code, iE, rest, hbitsNe, hverLe, hdecEx) ← Exec.framedFacts S
    let some (ok, hexec) ← framedRule? S iE | throwError "check_framed: no framed rule after a COMMIT for {iE}"
    let refl (e : Expr) : MetaM Expr := mkEqRefl e
    let hat ← mkAppOptM ``Framed.AtFine.mk #[cs, iE, S, code, rest, ← refl (← mkAppM ``VmState.cc #[S]),
      ← refl (← mkAppM ``VmState.cp #[S]), hbitsNe, hverLe, hdecEx,
      ← Exec.decideProof (← mkAppM ``LT.lt #[← whnfCore (← whnfR (← mkAppM ``VmState.chainJumps #[S])),
        mkConst ``freeNestedContJump]), ← rflProof (← mkAppM ``VmState.cstate #[S]) cs]
    let pred := t.appFn!
    let ends ← match dead with
      | some dead => mkAppOptM ``ends_of_all #[cs, S, pred, dead, ← rflProof (← mkAppM ``VmState.cstate #[S]) cs]
      | none => do
        -- who pays for the gas: not in front of an `ACCEPT`
        let pays := mkApp (mkConst ``Instr.paysGas) iE
        let ccS := mkApp (mkConst ``VmState.cc) S
        let q0 ← whnfD (mkApp (mkConst ``Continuation.plain) code)
        unless q0.isAppOfArity ``Continuation.ordinary 4 do throwError "check_framed: the continuation"
        mkAppOptM ``paysIf_ends #[t.getArg! 0, cs, S, mkAppN (mkConst ``notAt_instr) #[S, code, rest, q0.getArg! 1, q0.getArg! 2, q0.getArg! 3, iE,
          ← rflProof ccS q0, hdecEx, ← rflProof pays (mkConst ``Bool.false)]]
    let f ← mkAppOptM ``Framed.runWith_framed_cs #[cs, iE, ok, S, code, rest, hat,
      ← refl (← mkAppM ``Regs.c2 #[← mkAppM ``VmState.regs #[S]]), hexec, ← refl (← mkAppM ``VmState.librariesRefused #[S]),
      ← refl (← mkAppM ``VmState.librariesMissed #[S]), pred, ends, r.getArg! 1]
    let .forallE _ d _ _ ← whnf (← inferType f) | throwError "check_framed: not a rule"
    let m ← mkFreshExprSyntheticOpaqueMVar d (← g.getTag)
    unless ← isDefEq (← inferType (mkApp f m)) t do throwError "check_framed: the goal is not a property of the run"
    g.assign (mkApp f m)
    let (_, g') ← m.mvarId!.intro1P
    replaceMainGoal [g']

/-- Whether `framedBy` takes the step: where something is committed, and for `PaysIf`. -/
def byFramed? (S : Expr) : TacticM Bool := do
  if (← committedState? S).isSome then return true
  return ((← instantiateMVars (← getMainTarget)).find? (·.isAppOf ``PaysIf)).isSome

/-- A framed instruction from the state `S`: by the tactic `tac` (`vm_ctos_any`, ...) where nothing is committed, else by
`framedBy`, whose goal has the form of the last goal of `tac`. In a behaviour map too: that anything may end the run after a
`COMMIT`, with whatever exit code, is a path of the map already. -/
def framedAny (S : Expr) (tac : TSyntax `tactic) : TacticM Unit := withMainContext do
  if ← byFramed? S then framedBy S (maps := true) else evalTactic tac

end TvmLean.Check
