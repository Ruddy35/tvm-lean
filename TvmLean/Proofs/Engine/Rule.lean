import TvmLean.Proofs.Engine.Case
import TvmLean.Proofs.Engine.Master
import TvmLean.Proofs.Check.Rules

/-!
# The engine: the runs in the environment of a transaction

`engine_rule [hints]`: one statement `RunsRule` or `RunsRuleOf` (TvmLean/Proofs/Check/Rules.lean) as `ran_rule` states and closes it, the
runs by the search of the engine. What the environment says of the parameters in `c7` are hypotheses that the search looks up
(`valueOf?`, Search.lean) where the run reads a parameter.
-/

namespace TvmLean.Engine

open TvmLean Framed Check TvmLean.Tx

variable {e : Env} {code : Cell} {params : Array Value}

/-- The parameters of the message, as the rule of `INMSGPARAM` names them. -/
theorem inMsg_of (h : e.Params code params) (i : Nat) (hv : 11 ≤ e.gv) (hi : i < 10) :
    inMsgValue (denList [SVal.any (.tuple params)]).toArray i = e.inMsgParams[i]! := by
  obtain ⟨h3, h4⟩ := h.v11 hv
  show inMsgValue #[.tuple params] i = _
  unfold inMsgValue
  simp only [List.getElem!_toArray, List.getElem!_cons_zero, h4]

theorem myCode_of (h : e.Params code params) (hv : 4 ≤ e.gv) : params[10]! = .cell code := (h.v4 hv).2.1
theorem incoming_of (h : e.Params code params) (hv : 4 ≤ e.gv) : params[11]! = balanceTuple e.value e.valueExtra := (h.v4 hv).2.2.1
theorem storageFees_of (h : e.Params code params) (hv : 4 ≤ e.gv) : params[12]! = .int (.num (Int.ofNat e.storageFees)) := (h.v4 hv).2.2.2.1
theorem prevBlocks_of (h : e.Params code params) (hv : 4 ≤ e.gv) : params[13]! = e.prevBlocks := (h.v4 hv).2.2.2.2
theorem duePayment_of (h : e.Params code params) (hv : 6 ≤ e.gv) : params[15]! = .int (.num (Int.ofNat e.duePayment)) := (h.v6 hv).2

/-- The parameters a version adds are there only from it on: a run that has read one is of that version. -/
theorem from4 (h : e.Params code params) {k : Nat} (hk : 10 ≤ k) (hs : k < params.size) : 4 ≤ e.gv := by
  rcases Nat.lt_or_ge e.gv 4 with hv | hv
  · have := h.below.1 hv; omega
  · exact hv
theorem from6 (h : e.Params code params) (hs : 15 < params.size) : 6 ≤ e.gv := by
  rcases Nat.lt_or_ge e.gv 6 with hv | hv
  · have := h.below.2.1 hv; omega
  · exact hv
theorem myCode_in (h : e.Params code params) (hs : 10 < params.size) : params[10]! = .cell code := myCode_of h (from4 h (by decide) hs)
theorem incoming_in (h : e.Params code params) (hs : 11 < params.size) : params[11]! = balanceTuple e.value e.valueExtra := incoming_of h (from4 h (by decide) hs)
theorem storageFees_in (h : e.Params code params) (hs : 12 < params.size) : params[12]! = .int (.num (Int.ofNat e.storageFees)) :=
  storageFees_of h (from4 h (by decide) hs)
theorem prevBlocks_in (h : e.Params code params) (hs : 13 < params.size) : params[13]! = e.prevBlocks := prevBlocks_of h (from4 h (by decide) hs)
theorem duePayment_in (h : e.Params code params) (hs : 15 < params.size) : params[15]! = .int (.num (Int.ofNat e.duePayment)) := duePayment_of h (from6 h hs)

open Lean Meta Elab Tactic Exec

/-- What `hpar : Env.Params e code params` says of the entries of `params`, as hypotheses `params[i]! = v` or `k ≤ gv → params[i]! = v`,
`v` with a constructor for its head. -/
def envFacts : TacticM Unit := do
  let (hpar, ty) ← withMainContext do
    let some d := (← getLCtx).findFromUserName? `hpar | throwError "engine_rule: no hypothesis on the parameters"
    return (d.toExpr, ← instantiateMVars d.type)
  unless ty.isAppOfArity ``Env.Params 3 do throwError "engine_rule: the parameters {ty}"
  let mut pfs := #[]
  for n in #[``Env.Params.now, ``Env.Params.blockLt, ``Env.Params.lt, ``Env.Params.balance, ``Env.Params.myAddr, ``Env.Params.config,
      ``myCode_of, ``incoming_of, ``storageFees_of, ``prevBlocks_of, ``duePayment_of,
      ``myCode_in, ``incoming_in, ``storageFees_in, ``prevBlocks_in, ``duePayment_in] do
    pfs := pfs.push (← withMainContext do mkAppM n #[hpar])
  for i in [0:10] do
    pfs := pfs.push (← withMainContext do
      let h ← mkDecideProof (← mkLt (mkNatLit i) (mkNatLit 10))
      let pf ← mkAppM ``inMsg_of #[hpar, mkNatLit i]
      let .forallE _ d _ _ ← whnfCore (← inferType pf) | throwError "engine_rule: a parameter of the message"
      withLocalDeclD `hv d fun hv => do mkLambdaFVars #[hv] (mkApp2 pf hv h))
  for pf in pfs do
    let g ← getMainGoal
    let g ← g.withContext do
      let ty ← whnfCore (← instantiateMVars (← inferType pf))
      let written (e : Expr) : MetaM Expr := do
        let some (t, l, r) := e.eq? | throwError "engine_rule: {e}"
        return mkApp3 (mkConst ``Eq [1]) t (← normTerm l) (← normTerm (← kwhnf r))
      let ty' ← match ty with
        | .forallE n d b bi => withLocalDecl n bi d fun x => do mkForallFVars #[x] (← written (b.instantiate1 x))
        | _ => written ty
      let ty' ← match ty' with
        | .forallE n d b bi => pure (.forallE n (← normTerm d) b bi)
        | _ => pure ty'
      g.assert `henv ty' (mkExpectedPropHint pf ty')
    let (_, g) ← g.intro1P
    replaceMainGoal [g]

/-- One statement `RunsRule` by the engine (`engineGoals`). -/
def engineRuleAlone (args : Syntax.TSepArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpLemma] ",")
    (loops : Array (TSyntax `TvmLean.Check.checkLoopInv)) (fallback : Bool) : TacticM (Array MessageData) := do
  -- as `ran_rule`: the loop invariants while the parameters are variables, the environment written out, the kind of the transaction,
  -- the header of the message, the invariant taken apart
  let loops ← bindLoopInvs loops
  evalTactic (← `(tactic| (try unfold TvmLean.Check.RunsRule); unfold TvmLean.Check.RunsRuleOf))
  let (_, gr) ← (← getMainGoal).introN 16
    [`e, `hkind, `hwf, `hgv, `data, `hP, `params, `hpar, `gl, `gm, `gc, `libs, `mdd, `mll, `lc, `fuel]
  replaceMainGoal [gr]
  let id (n : Name) := mkIdent n
  -- the stack of tick-tock, tick or tock in one run (`-1` or `0` by the kind)
  evalTactic (← `(tactic| first | rw [Env.stack_tickTock $(id `hkind):ident] | skip))
  -- the body a condition on new code speaks of
  evalTactic (← `(tactic| first
    | simp only [Env.msgBody_external $(id `hkind):ident]
    | simp only [Env.msgBody_internal $(id `hkind):ident]
    | simp only [Env.msgBody_tickTock $(id `hkind):ident]
    | skip))
  evalTactic (← `(tactic| obtain ⟨$(id `kind), $(id `msg), ⟨$(id `ihrDisabled), $(id `bounce), $(id `bounced),
    $(id `src), $(id `dest), $(id `valueHdr), $(id `extraFlags), $(id `fwdFee), $(id `createdLt), $(id `createdAt),
    $(id `extraFlagsCanonical)⟩, $(id `init), $(id `body), $(id `value), $(id `valueExtra), $(id `balance),
    $(id `balanceExtra), $(id `now), $(id `blockLt), $(id `lt), $(id `addr), $(id `myAddr), $(id `myAddrExact), $(id `configRoot),
    $(id `prevBlocks), $(id `storageFees), $(id `duePayment), $(id `gv)⟩ := $(id `e)))
  let hkind := id `hkind
  let hwf := id `hwf
  let hP := id `hP
  let hgv := id `hgv
  let rflI := id `rfl
  evalTactic (← `(tactic| dsimp only at $hkind:ident $hgv:ident))
  -- the kind of the transaction, the message's header
  evalTactic (← `(tactic| first
    | (obtain $rflI:ident := $hkind:ident
       first
         | obtain ⟨$(id `hmsg), $(id `hhdr)⟩ := Env.WF.internal $hwf:ident rfl
         | obtain ⟨$(id `hmsg), $(id `hhdr)⟩ := Env.WF.external $hwf:ident rfl)
    | unfold TvmLean.Check.TickTock at $hkind:ident))
  evalTactic (← `(tactic| clear $hwf:ident))
  evalTactic (← `(tactic| try dsimp only at $(id `hmsg):ident $(id `hhdr):ident))
  envFacts
  -- of data that are no ordinary cell the rule `Tx.Guarded` asks nothing
  let hord := id `hord
  let data := id `data
  evalTactic (← `(tactic| first
    | (by_cases $hord:ident : (Option.getD $data:ident TvmLean.Cell.empty).special = false
       case neg => first
         | exact TvmLean.Engine.guard_special (fun _ => True.intro) (fun _ => True.intro) $hord:ident _
         | exact TvmLean.Engine.count_special (fun _ => True.intro) (fun _ => True.intro) $hord:ident _
       check_destruct $hord [$args,*])
    | skip))
  evalTactic (← `(tactic| check_destruct $hP [$args,*]))
  evalTactic (← `(tactic| all_goals try simp only [Nat.reducePow] at *))
  evalTactic (← `(tactic| all_goals simp only [TvmLean.Check.start, computePhaseInit, VmState.initial, Env.stack,
    computePhaseStack, TvmLean.Check.tickTockStack, Regs.initial, Option.getD_some, reduceIte, $args,*]))
  let saved ← saveState
  let left ← tryCatchRuntimeEx (engineGoals args loops fallback (all := true) (prover := proveMaster args.elemsAndSeps)) fun e => do
    return #[m!"  path: {stoppedNoRule}(the engine: {e.toMessageData})"]
  if left.isEmpty then return left
  -- the last resort for the rule `Tx.Guarded`: whoever sends such a message may do anything
  let after ← saveState
  saved.restore
  let g ← getMainGoal
  if ← g.withContext do
      let t ← instantiateMVars (← g.getType)
      let (``KeepsActs, #[P, A, r]) := t.getAppFnArgs | return false
      let Γ := mkAppN (mkConst ``keepsActsCtx) #[P, A, r, r, r, r]
      let some a := guard? Γ | return false
      if (counter? Γ).isSome then return false
      let old := (← getLCtx).getFVarIds.foldl (·.insert ·) ({} : Std.HashSet FVarId)
      let (prove, _, _, _) ← proveMaster args.elemsAndSeps (← Check.stepSimp args.getElems) old t
      let some hs ← freeArgs? prove s!"nothing of these runs was followed: {((← left[0]!.toString).take 300)}" "" P a | return false
      g.assign (mkAppN (mkConst ``keeps_free) (#[P] ++ a ++ #[r] ++ hs))
      return true
  then
    replaceMainGoal []
    return #[]
  after.restore
  return left

syntax (name := engineRule) "engine_rule" " [" Lean.Parser.Tactic.simpArg,* "]" (checkLoopInv)* : tactic

/-- `engine_rule [hints] (loop k := Q)*`: as `ran_rule`, by the engine; what it does not finish by `ran_rule` (without
`engine.fallback`: reported). -/
@[tactic engineRule] def evalEngineRule : Tactic := fun stx => do
  match stx with
  | `(tactic| engine_rule [$args,*] $loops:checkLoopInv*) =>
    byEngine (engineRuleAlone args loops) do evalTactic (← `(tactic| ran_rule [$args,*] $loops*))
  | _ => throwUnsupportedSyntax

end TvmLean.Engine
