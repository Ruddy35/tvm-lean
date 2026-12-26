import TvmLean.Proofs.Check.Tactic
import TvmLean.Proofs.Check.MapsTo
import TvmLean.Proofs.Exec.FramedAny
import TvmLean.Proofs.Exec.JoinFuel
import TvmLean.Proofs.Exec.FramedDictSlice
import TvmLean.Proofs.Exec.FramedDictSubdict
import TvmLean.Proofs.Exec.FramedDictDel
import TvmLean.Proofs.Exec.FramedDictGetRef
import TvmLean.Proofs.Exec.FramedDictSome
import TvmLean.Proofs.Exec.FramedAddr
import TvmLean.Proofs.Exec.FramedFees

/-!
# A step on a dictionary the run does not know, whatever is committed, and what came out of it

`foundStep` runs an instruction of the dictionaries by `Framed.runWith_framed_any` (TvmLean/Proofs/Exec/FramedAny.lean): the
theorem of the instruction on any dictionary (`framedOf?`), the runs from each stack it may leave. The exceptions (their
number is 2 or more, whichever they are) end the run with what was committed before. In the behaviour map (a goal `MapsTo`) what
the instruction gave is kept as a condition of the path, `Framed.Found i args out`; an invariant does not ask.
-/

namespace TvmLean.Check

open Lean Meta Elab Tactic

/-- The entries on top of the stack `stk` written out, the top one first, with the stack under each. -/
def topEntries (stk : Expr) : (n : Nat) → Array (Expr × Expr)
  | 0 => #[]
  | n + 1 =>
    if stk.isAppOfArity ``Array.push 3 then #[(stk.appArg!, stk.appFn!.appArg!)] ++ topEntries stk.appFn!.appArg! n else #[]

/-- A proof of `∀ st, st.stack = stk → Framed.ExecFramed i Ok st` for the instruction `i` (`iE`) of the dictionaries on the
stack `stk` written out, whose dictionary the run does not know: any cell, or null for an instruction that writes (a
lookup in the empty dictionary is known); a fee by prices the run does not know; `REWRITEVARADDR` too of an address the run does not know, for the map
(`addrs`). -/
def framedOf? (i : Instr) (stk : Expr) (addrs : Bool) : MetaM (Option Expr) := do
  let b (x : Bool) : Expr := toExpr x
  -- how many entries it takes, where the dictionary is (from the top), the theorem of the entries `(under, a, b, ...)`
  let thm (n : Nat) (null : Bool) (f : Expr → Expr → Expr → Array Expr → MetaM Expr) : MetaM (Option Expr) := do
    let es := topEntries stk n
    unless es.size == n do return none
    let some (root, _) := es[1]? | return none
    if root.isAppOfArity ``Value.cell 1 then
      if Exec.isClosed root.appArg! then return none
    else unless null && root.isConstOf ``Value.null do return none
    let s := es.back!.2
    withLocalDeclD `st (mkConst ``VmState) fun st => do
      withLocalDeclD `h (← mkEq (← mkAppM ``VmState.stack #[st]) stk) fun h => do
        some <$> (mkLambdaFVars #[st, h] =<< f st h s ((es.map (·.1)).reverse))
  let app (n : Name) (args : Array Expr) : MetaM Expr := mkAppM n args
  let addr (lem : Name) (quiet : Bool) : MetaM (Option Expr) := do
    let #[(v, s)] := topEntries stk 1 | return none
    unless v.isAppOfArity ``Value.slice 1 do return none
    unless addrs && !Exec.isClosed v.appArg! do return none
    withLocalDeclD `st (mkConst ``VmState) fun st => do
      withLocalDeclD `h (← mkEq (← mkAppM ``VmState.stack #[st]) stk) fun h => do
        some <$> (mkLambdaFVars #[st, h] =<< app lem #[b quiet, st, s, v.appArg!, h])
  -- a fee by the prices of the configuration, which the run does not know: any integer, "what `GETGASFEE` gives for ..."
  let fee (lem : Name) (n : Nat) : MetaM (Option Expr) := do
    let es := topEntries stk n
    unless es.size == n do return none
    withLocalDeclD `st (mkConst ``VmState) fun st => do
      withLocalDeclD `h (← mkEq (← mkAppM ``VmState.stack #[st]) stk) fun h => do
        some <$> (mkLambdaFVars #[st, h] =<< app lem (#[es.back!.2] ++ (es.map (·.1)).reverse ++ #[st, h]))
  match i with
  | .tonEnvOp .getGasFee => fee ``Framed.getGasFee_framed 2
  | .tonEnvOp .getGasFeeSimple => fee ``Framed.getGasFeeSimple_framed 2
  | .tonEnvOp .getOriginalFwdFee => fee ``Framed.getOriginalFwdFee_framed 2
  | .tonEnvOp .getForwardFee => fee ``Framed.getForwardFee_framed 3
  | .tonEnvOp .getForwardFeeSimple => fee ``Framed.getForwardFeeSimple_framed 3
  | .tonEnvOp .getStorageFee => fee ``Framed.getStorageFee_framed 4
  | .tonEnvOp (.rewriteVarAddr q) => addr ``Framed.rewriteVarAddr_framed q
  | .dictGet true u false => thm 3 false fun st h s es => do
      unless es[0]!.isAppOfArity ``Value.int 1 && es[0]!.appArg!.isAppOfArity ``IntVal.num 1 && es[2]!.isAppOfArity ``Value.int 1 &&
        es[2]!.appArg!.isAppOfArity ``IntVal.num 1 do throwError "check_found: the key"
      app ``Framed.dictGetInt_framed #[st, s, es[0]!.appArg!.appArg!, es[1]!.appArg!, es[2]!.appArg!.appArg!, b u, h]
  | .dictGet false u false => thm 3 false fun st h s es => do
      unless es[0]!.isAppOfArity ``Value.slice 1 && es[2]!.isAppOfArity ``Value.int 1 && es[2]!.appArg!.isAppOfArity ``IntVal.num 1 do
        throwError "check_found: the key"
      app ``Framed.dictGetSlice_framed #[st, s, es[0]!.appArg!, es[1]!.appArg!, es[2]!.appArg!.appArg!, b u, h]
  | .dictGet ik u true => thm 3 false fun st h s es => app ``Framed.dictGetRef_framed (#[b ik, b u, s] ++ es ++ #[st, h])
  | .dictGetNear a => thm 3 false fun st h s es => do
      app ``Framed.near_framed (#[toExpr a, b (a &&& 8 == 8), ← flag a 8, s] ++ es ++ #[st, h])
  | .dictGetMinMax a => thm 2 false fun st h s es => do
      app ``Framed.minMax_framed (#[toExpr a, b (a &&& 16 == 16), b (a &&& 1 == 1), b (a &&& 4 == 4), ← flag a 16, ← flag a 1, ← flag a 4, st, s] ++
        es ++ #[h])
  | .dictSet ik u r m => thm 4 true fun st h s es => do
      if m matches .replace then return ← app ``Framed.dictSet_framed (#[b ik, b u, b r, mode m, s] ++ es ++ #[st, h])
      app ``Framed.dictSet_some_framed (#[b ik, b u, b r, mode m, ← notReplace m, s] ++ es ++ #[st, h])
  | .dictSetB ik u m => thm 4 true fun st h s es => do
      if m matches .replace then return ← app ``Framed.dictSetB_framed (#[b ik, b u, mode m, s] ++ es ++ #[st, h])
      app ``Framed.dictSetB_some_framed (#[b ik, b u, mode m, ← notReplace m, s] ++ es ++ #[st, h])
  | .dictReplaceB ik u => thm 4 true fun st h s es => app ``Framed.replaceB_framed (#[b ik, b u, s] ++ es ++ #[st, h])
  | .dictExt (.del ik u) => thm 3 true fun st h s es => app ``Framed.dictDel_framed (#[b ik, b u, s] ++ es ++ #[st, h])
  | .dictExt (.mutGet ik u r .del) => thm 3 true fun st h s es => app ``Framed.delGet_framed (#[b ik, b u, b r, s] ++ es ++ #[st, h])
  | .dictExt (.mutGet ik u r m) => thm 4 true fun st h s es => do
      let m := mkConst (match m with | .set => ``DictMutMode.set | .replace => ``DictMutMode.replace | _ => ``DictMutMode.add)
      app ``Framed.setGet_framed (#[b ik, b u, b r, m, ← mkDecideProof (← mkAppM ``Ne #[m, mkConst ``DictMutMode.del]), s] ++ es ++ #[st, h])
  | .dictExt (.mutGetB ik u m) => thm 4 true fun st h s es => app ``Framed.setGetB_framed (#[b ik, b u, mode m, s] ++ es ++ #[st, h])
  | .dictExt (.getOptRef ik u) => thm 3 false fun st h s es => app ``Framed.getOptRef_framed (#[b ik, b u, s] ++ es ++ #[st, h])
  | .dictExt (.setGetOptRef ik u) => thm 4 true fun st h s es => app ``Framed.setGetOptRef_framed (#[b ik, b u, s] ++ es ++ #[st, h])
  | .dictExt (.pfxGet .getQ) => thm 3 true fun st h s es => app ``Framed.pfxGetQ_framed (#[s] ++ es ++ #[st, h])
  | .dictExt (.pfxGet .get) => thm 3 true fun st h s es => app ``Framed.pfxGet_framed (#[s] ++ es ++ #[st, h])
  | .dictExt .pfxDel => thm 3 true fun st h s es => app ``Framed.pfxDel_framed (#[s] ++ es ++ #[st, h])
  | .dictExt (.pfxSet m) => thm 4 true fun st h s es => app ``Framed.pfxSet_framed (#[mode m, s] ++ es ++ #[st, h])
  | .dictExt (.subdictGet ik u rp) => thm 4 true fun st h s es => app ``Framed.subdictGet_framed (#[b ik, b u, b rp, s] ++ es ++ #[st, h])
  | _ => return none
where
  /-- `decide (a &&& m = m) = b` for the bit `m` of the literal `a`, by computation (the instance given: none is looked for). -/
  flag (a m : Nat) : MetaM Expr := do
    let l ← mkAppM ``HAnd.hAnd #[toExpr a, toExpr m]
    let d := mkApp2 (mkConst ``Decidable.decide) (← mkEq l (toExpr m)) (mkApp2 (mkConst ``instDecidableEqNat) l (toExpr m))
    let v := toExpr (a &&& m == m)
    mkExpectedTypeHint (← mkEqRefl v) (← mkEq d v)
  notReplace (m : DictSetMode) : MetaM Expr := do mkDecideProof (← mkAppM ``Ne #[mode m, mkConst ``DictSetMode.replace])
  mode (m : DictSetMode) : Expr := mkConst (match m with | .set => ``DictSetMode.set | .replace => ``DictSetMode.replace | .add => ``DictSetMode.add)

/-- The stacks an instruction may leave: the hypothesis `h` (`Ok s'`, a relation of TvmLean/Proofs/Exec/Framed*.lean) taken
apart, the stack `s'` replaced by what it is in each case. -/
def stacksOf (g : MVarId) (h : FVarId) : (fuel : Nat := 32) → MetaM (List MVarId)
  | 0 => throwError "check_found: the stacks"
  | fuel + 1 => g.withContext do
    let ty ← whnfR (← instantiateMVars (← h.getType))
    if ty.isAppOfArity ``Or 2 then
      let gs ← g.cases h #[{ varNames := [`h] }, { varNames := [`h] }]
      return (← gs.toList.mapM fun s => stacksOf s.mvarId s.fields[0]!.fvarId! fuel).flatten
    if ty.isAppOfArity ``Exists 2 then
      let nm := if ty.appArg!.isLambda then ty.appArg!.bindingName! else `x
      let #[s] ← g.cases h #[{ varNames := [nm, `h] }] | throwError "check_found: the stacks"
      return ← stacksOf s.mvarId s.fields[1]!.fvarId! fuel
    if ty.isAppOfArity ``Eq 3 then return [← subst g h]
    let some ty' ← unfoldDefinition? ty | throwError "check_found: the stacks: {ty}"
    let ty' ← Meta.reduceMatcher? ty'.headBeta
    let ty' ← match ty' with | .reduced e => pure e | _ => pure (← whnfCore (← unfoldDefinition? ty).get!)
    let g ← g.replaceLocalDeclDefEq h ty'
    stacksOf g h fuel

/-- The hypothesis `hgives : Framed.Gives i s s'` of the run in the goal `g`: for the behaviour map (`MapsTo`) a condition of the
path, `Framed.Found i args out`, the entries taken and left without the stack under them, its variables kept in the
goal (`Kept`); an invariant does not ask, and it is cleared. -/
def keepFound (g : MVarId) (hgives : FVarId) (nargs : Nat) : MetaM MVarId := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``MapsTo 3 do return ← g.tryClear hgives
  let ty ← instantiateMVars (← hgives.getType)
  let before := topEntries (← projTerm (ty.getArg! 1)) nargs
  let some (_, s) := before.back? | return ← g.tryClear hgives
  let mut after : Array Expr := #[]
  let mut e := ty.getArg! 2
  for _ in [0:8] do
    if e == s then break
    unless e.isAppOfArity ``Array.push 3 do return ← g.tryClear hgives
    after := after.push e.appArg!
    e := e.appFn!.appArg!
  unless e == s do return ← g.tryClear hgives
  let list (es : Array Expr) : MetaM Expr := mkListLit (mkConst ``Value) es.reverse.toList
  let args ← list (before.map (·.1))
  let out ← list after
  let pf := mkApp5 (mkConst ``Framed.Gives.found) (ty.getArg! 0) s args out hgives'
  let ty' := mkApp3 (mkConst ``Framed.Found) (ty.getArg! 0) args out
  let (_, g) ← (← g.assert `hfound ty' (← mkExpectedTypeHint pf ty')).intro1P
  let g ← g.tryClear hgives
  g.withContext do
    let mut κ := t.getArg! 0
    for x in (collectFVars {} ty').fvarIds do
      let α ← instantiateMVars (← x.getType)
      if (← getLevel α) == levelOne then κ := mkApp3 (mkConst ``Kept.var) α (mkFVar x) κ
    g.replaceTargetDefEq (mkApp3 t.getAppFn κ (t.getArg! 1) (t.getArg! 2))
where
  hgives' : Expr := mkFVar hgives

/-- The step of the run in the goal `g` (its predicate `pred`, its state `S` written out, its steps `fuel`) by
`Framed.runWith_framed_any`: `hF` is `framedOf?` of the instruction `iE`, `hat`, `hr`, `hm`, `ends` what a fast step knows of
the state (TvmLean/Proofs/Check/FastStep.lean). The runs from each stack the instruction may leave. -/
def foundStep (g : MVarId) (pred S fuel iE rest hat hF hr hm ends : Expr) (tag : Name) : TacticM (List MVarId) := do
  let fields := getStructureFields (← getEnv) ``VmState
  let hc2 ← mkEqRefl (mkConst ``Continuation.excQuit)
  let hc2 ← mkExpectedTypeHint hc2 (← mkEq (← mkAppM ``Regs.c2 #[← mkAppM ``VmState.regs #[S]]) (mkConst ``Continuation.excQuit))
  let rule ← mkAppOptM ``Framed.runWith_framed_any #[none, none, none, none, none, none, hat, hF, hc2, hr, hm, pred, ends]
  let rule := mkApp rule fuel
  -- the runs after it, their state written out
  let .forallE _ hokTy _ _ ← whnfR (← inferType rule) | throwError "check_found: the theorem"
  let noLibs ← whnfR (← mkAppOptM ``Array.empty #[mkConst ``BitString])
  let hok ← forallBoundedTelescope hokTy (some 9) fun xs body => do
    let mut args := S.getAppArgs
    for (n, v) in [(`stack, xs[0]!), (`cc, mkApp (mkConst ``Continuation.plain) rest), (`gas, xs[1]!), (`loadedCells, xs[2]!),
        (`loadedLibraries, xs[3]!), (`chainJumps, mkNatLit 0), (`handlingExc, mkConst ``Bool.false), (`chksgnCounter, xs[4]!), (`librariesRefused, noLibs), (`librariesMissed, noLibs)] do
      let some i := fields.idxOf? n | throwError "check_found: no field {n}"
      args := args.set! i v
    let some i := fields.idxOf? `steps | throwError "check_found: no field steps"
    args := args.set! i (← mkAppM ``HAdd.hAdd #[args[i]!, mkNatLit 1])
    unless body.isApp && body.appArg!.isAppOfArity ``VmState.runWith 3 do throwError "check_found: the theorem's runs"
    let run := body.appArg!
    let goal := mkApp pred (mkApp3 run.getAppFn (run.getArg! 0) xs[5]! (mkAppN S.getAppFn args))
    mkForallFVars xs goal
  let m ← mkFreshExprSyntheticOpaqueMVar hok tag
  g.assign (mkApp rule (← mkExpectedTypeHint m hokTy))
  let nargs := (← framedArgs iE)
  let (xs, g) ← m.mvarId!.introN 9 [`s', `gas, `loaded, `loadedLibraries, `chksgn, `fuel, `hfuel, `h, `hgives]
  let mut out : List MVarId := []
  for g' in ← stacksOf g xs[7]! do
    -- (the hypothesis by its type: the cases renew it)
    let some hg ← g'.withContext do return (← getLCtx).findDecl? fun d => if d.type.isAppOfArity ``Framed.Gives 3 then some d.fvarId else none
      | throwError "check_found: what the instruction gave"
    let g' ← keepFound g' hg nargs
    out := out ++ [← Exec.joinFuel g']
  return out
where
  /-- How many entries the instruction takes. -/
  framedArgs (iE : Expr) : MetaM Nat := do
    let i ← whnfR iE
    if i.isAppOfArity ``Instr.dictGetMinMax 1 then return 2
    if i.isAppOfArity ``Instr.tonEnvOp 1 then
      let j ← whnfR i.appArg!
      return if j.isAppOf ``TonEnvInstr.rewriteVarAddr then 1 else if j.isConstOf ``TonEnvInstr.getStorageFee then 4
        else if j.isConstOf ``TonEnvInstr.getForwardFee || j.isConstOf ``TonEnvInstr.getForwardFeeSimple then 3 else 2
    if i.isAppOf ``Instr.dictSet || i.isAppOf ``Instr.dictSetB || i.isAppOf ``Instr.dictReplaceB then return 4
    if i.isAppOfArity ``Instr.dictExt 1 then
      let j ← whnfR i.appArg!
      if j.isAppOf ``DictExtInstr.mutGetB || j.isAppOf ``DictExtInstr.setGetOptRef || j.isAppOf ``DictExtInstr.pfxSet ||
        j.isAppOf ``DictExtInstr.subdictGet then return 4
      if j.isAppOfArity ``DictExtInstr.mutGet 4 then return if (← whnfR j.appArg!).isConstOf ``DictMutMode.del then 3 else 4
    return 3

end TvmLean.Check
