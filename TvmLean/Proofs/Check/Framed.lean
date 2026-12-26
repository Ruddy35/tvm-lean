import TvmLean.Proofs.Check.Tactic
import TvmLean.Proofs.Check.Attr
import TvmLean.Proofs.Check.Forget
import TvmLean.Proofs.Check.Committed
import TvmLean.Proofs.Check.Found
import TvmLean.Proofs.Exec.JoinFuel
import TvmLean.Proofs.Exec.Spec.DictEmpty
import TvmLean.Proofs.Exec.FramedDict
import TvmLean.Proofs.Exec.FramedDictSlice
import TvmLean.Proofs.Exec.FramedConfig
import TvmLean.Proofs.Exec.FramedAddr
import TvmLean.Proofs.Exec.FramedStdAddr
import TvmLean.Proofs.Exec.FramedDictMinMax
import TvmLean.Proofs.Exec.FramedDictNear
import TvmLean.Proofs.Exec.Spec.DictNearEmpty
import TvmLean.Proofs.Exec.FramedDictSet
import TvmLean.Proofs.Exec.FramedDictOptRef
import TvmLean.Proofs.Exec.FramedDictPfx
import TvmLean.Proofs.Exec.FramedDictSubdict
import TvmLean.Proofs.Exec.FramedExtraBalance
import TvmLean.Proofs.Exec.FramedBls

/-!
# Checking an invariant over all transactions: cells the run does not know

`ran_case` (TvmLean/Proofs/Check/Tactic.lean) runs a contract from every state the compute phase may
start it from. The message cell, the body and what the code loads from them are variables: the run
knows nothing of them. The steps here (`check_extra_step`, tried before the others of
`check_one_step`) run the instructions that look into such cells by what holds for every cell, the
framed instructions of TvmLean/Proofs/Exec/Framed.lean and FramedDict.lean:

* `CTOS` of a cell whose `special` flag the run cannot tell (`vm_ctos_any`): a slice, any, or an
  exception (cell_und of a library cell not found, out of gas); the gas and the loaded cells after it
  are any;
* `DICTIGET`/`DICTUGET` on a dictionary the run does not know (`vm_dict_get_any`): a value found, any,
  or none, or an exception;
* `DICT{,I,U}GETREF` on one (`dictGetRefAny`): a cell found, any, or none, or an exception;
* `DICT{,I,U}DEL` on one of which no `Dict.WF` is known (`dictDelAny`): a new root, null or any cell, and a flag, or an
  exception;
* `CONFIGPARAM`/`CONFIGOPTPARAM` on a configuration the run does not know (`vm_config_param_any`,
  TvmLean/Proofs/Exec/FramedConfig.lean): the parameter's cell, any, or none, or an exception;
* `REWRITEVARADDR`/`REWRITEVARADDRQ` on a slice the run does not know (`vm_rewrite_var_addr_any`,
  TvmLean/Proofs/Exec/FramedAddr.lean): any workchain and address, or none, or an exception;
* `REWRITESTDADDR`/`REWRITESTDADDRQ` likewise (`vm_rewrite_std_addr_any`,
  TvmLean/Proofs/Exec/FramedStdAddr.lean): any workchain and address as integers, or none;
* `DICT{,I,U}{,REM}{MIN,MAX}{,REF}` on a dictionary the run does not know (`vm_dict_minmax_any`,
  TvmLean/Proofs/Exec/FramedDictMinMax.lean): a value and a key found, any (and for `REM` any new
  root), or none, or an exception;
* `DICT{,I,U}GET{NEXT,PREV}{,EQ}` on a dictionary the run does not know (`vm_dict_near_any`,
  TvmLean/Proofs/Exec/FramedDictNear.lean): a value and a key found, any, or none, or an exception;
* `DICT{,I,U}SET{,REF,B}` (any mode) and `DICT{,I,U}REPLACEB` on a dictionary the run does not know
  and of which no `Dict.WF` is known (`vm_dict_set_any`, TvmLean/Proofs/Exec/FramedDictSet.lean): a
  new root, null or any cell, and the flag (any integer) of `ADD`/`REPLACE`, or an exception;
* `DICT{,I,U}GETOPTREF` on a dictionary the run does not know (`vm_dict_getoptref_any`,
  TvmLean/Proofs/Exec/FramedDictOptRef.lean): any cell or null, or an exception; and
  `DICT{,I,U}SETGETOPTREF` on one (or on the empty dictionary: `vm_dict_setgetoptref_any`): a new
  root and an old value, each null or any cell, or an exception;
* `PFXDICTGETQ`, `PFXDICTGET`, `PFXDICTDEL` and `PFXDICT{SET,REPLACE,ADD}` on a prefix dictionary
  the run does not know, or on the empty one (their walks are private and recursive: a run does not
  compute them on null either; `vm_pfx_getq_any`, `vm_pfx_get_any`, `vm_pfx_del_any`,
  `vm_pfx_set_any`, TvmLean/Proofs/Exec/FramedDictPfx.lean): any slices found, a new root (null or
  any cell) and a flag, or an exception;
* `SUBDICT{,I,U}{,RP}GET` on a dictionary the run does not know (`vm_subdict_get_any`,
  TvmLean/Proofs/Exec/FramedDictSubdict.lean): a new root, null or any cell, or an exception;
* `GETEXTRABALANCE` on any balance (`vm_extra_balance_any`, TvmLean/Proofs/Exec/FramedExtraBalance.lean):
  any integer, or an exception; the counters of its cheap calls any (`Framed.afterC`);
* `GETSTORAGEFEE`, `GETGASFEE`, `GETFORWARDFEE` and their kin (`feeAny`, TvmLean/Proofs/Exec/FramedFees.lean): any
  integer, or an exception;
* `BLS_AGGREGATE`, `BLS_FASTAGGREGATEVERIFY`, `BLS_AGGREGATEVERIFY`, `BLS_G1_MULTIEXP`,
  `BLS_G2_MULTIEXP`, `BLS_PAIRING` with a count the run does not know (`vm_bls_any`,
  TvmLean/Proofs/Exec/FramedBls.lean): some entries of the stack popped and a slice or an integer
  pushed, or an exception;
* `CTOS` of a cell that is ordinary by definition but not written as `Cell.mkOrdinary` (`encode d` of
  the data the invariant gives, the data a run wrote): its `special` flag, `false`, as a hypothesis,
  for the specification `Spec.ctos`.

With the specifications that TvmLean/Proofs/Check/Tactic.lean loads, `LDMSGADDR` reads any slice
(`Spec.ldMsgAddr_any`: the address or cell_und) and `RAWRESERVE` with a mode below 16 runs in every
global version (`Spec.rawReserve_le15`).

The path that a framed instruction ends with an exception commits nothing: its `Keeps` holds
(`keeps_of_not_committed`), and its `KeepsActs` (`keepsActs_of_not_committed`, the runs of a
contract whose code may change).

Besides:
* an exception an instruction raises is kept as `VmState.raiseDead` (the lemma
  `VmState.instrEnd_error_dead` in the `simp` set `check_run_simp` of the steps): with the handler
  `excQuit` and nothing committed the path commits nothing and is closed at once (`check_dead`),
  else the exception is expanded (`check_undead`);
* the terms a step leaves that `check_step` does not reduce are written out (`check_unstick`: the
  gas of a tuple, a cell the code built);
* `c7` that a step wrote (`RAND`) is made a variable again (`check_forget_c7`,
  TvmLean/Proofs/Check/Forget.lean);
* a read of an unsigned integer that a handler lifts from `Except` into the VM (the storage prices
  that `GETSTORAGEFEE` reads from the unpacked configuration) is written out
  (`Spec.run_takeBitsAsNatCellUnd` in `check_run_simp`): the value and the rest, or cell_und, an
  `if` the run splits on.
-/

namespace TvmLean.Check

open Lean Meta Elab Tactic

/-- A run's result that has committed nothing keeps any invariant. -/
theorem keeps_of_not_committed {P : Option Cell → Prop} (r : StepResult) (h : r.state.cstate.committed = false) :
    Keeps P r := by
  intro h'
  rw [h] at h'
  cases h'

/-- `keeps_of_not_committed` for `KeepsActs`. -/
theorem keepsActs_of_not_committed {P : Option Cell → Prop} {A : Cell → Cell → Prop} (r : StepResult)
    (h : r.state.cstate.committed = false) : KeepsActs P A r := by
  intro h'
  rw [h] at h'
  cases h'

/-- `check_not_committed r h`: the goal about the run `r`, which commits nothing (`h`): `Keeps`,
`KeepsActs` or `MapsTo` (TvmLean/Proofs/Check/MapsTo.lean). -/
syntax "check_not_committed" ident ident : tactic
macro_rules
  | `(tactic| check_not_committed $r $h) => `(tactic| first
      | exact keeps_of_not_committed $r $h
      | exact keepsActs_of_not_committed $r $h
      | exact mapsTo_of_not_committed $r $h)

/-- The instructions decoded (`nextInstr?`), by the code (a closed slice; none at the end of a cell):
several tactics ask for it at each step, and each evaluation compiles the term. -/
initialize decodedInstrs : IO.Ref (Std.HashMap Expr (Option Instr)) ← IO.mkRef {}

/-- The instruction the run of the goal `t` (`Keeps P (VmState.runWith exec fuel S)` or `KeepsActs P A
(VmState.runWith exec fuel S)`, no `if` left around the run) is about to run, decoded from its code,
which must be closed; with the state `S`. No proof made. -/
def nextInstr? (t : Expr) : MetaM (Option (Instr × Expr)) := do
  let some (_, r) ← keepsParts? t | return none
  unless r.isAppOfArity ``VmState.runWith 3 do return none
  let S := r.getArg! 2
  unless TvmLean.Exec.isVmStateMk S do return none
  let cc ← whnfCore (← whnfR (← mkAppM ``VmState.cc #[S]))
  unless cc.isAppOfArity ``Continuation.ordinary 4 do return none
  let code := cc.getArg! 0
  unless Exec.isClosed code do return none
  let i? ← match (← decodedInstrs.get)[code]? with
    | some i? => pure i?
    | none =>
      let sv ← codeValue code
      let i? := if sv.bitsRemaining == 0 then none else (decodeCp0WithBits sv).toOption.map (·.1)
      decodedInstrs.modify (·.insert code i?)
      pure i?
  return i?.map (·, S)

/-- The top `k + 1`-th entry of the stack of the state `S` (written out as `Array.push`es). -/
def stackEntry? (S : Expr) (k : Nat) : MetaM (Option Expr) := do
  let mut stk ← whnfR (← mkAppM ``VmState.stack #[S])
  for _ in [0:k] do
    unless stk.isAppOfArity ``Array.push 3 do return none
    stk ← whnfR (stk.getArg! 1)
  unless stk.isAppOfArity ``Array.push 3 do return none
  return some (← whnfR (stk.getArg! 2))

/-- The `special` flag of the cell `c` when the definitions tell it (`Cell.mkOrdinary`, a definition
that unfolds to it): `some b`; `none` for a cell the run does not know. -/
def specialOf? (c : Expr) : MetaM (Option Bool) := do
  if Exec.isClosed c then return none
  let e ← withTransparency .default <| whnf (mkApp (mkConst ``Cell.special) c)
  if e.isConstOf ``Bool.false then return some false
  if e.isConstOf ``Bool.true then return some true
  return none

/-- `CTOS`/`XCTOS` (`i`) from the state `S` of the goal `g` on a cell that is ordinary by definition
(its `special` flag reduces to `false`) but not written as `Cell.mkOrdinary`: the hypothesis
`c.special = false` added (by `rfl`), so that the specification `Spec.ctos` applies. Fails if the
hypothesis is there already, or for any other instruction or cell. -/
def knownSpecial (g : MVarId) (i : Instr) (S : Expr) : TacticM Unit := g.withContext do
  unless i matches .ctos || i matches .xctos do throwError "check_known_special: not CTOS"
  let some top ← stackEntry? S 0 | throwError "check_known_special: the stack"
  unless top.isAppOfArity ``Value.cell 1 do throwError "check_known_special: no cell"
  let c := top.appArg!
  if c.isAppOf ``Cell.mkOrdinary then throwError "check_known_special: written as mkOrdinary"
  let some false ← specialOf? c | throwError "check_known_special: not known to be ordinary"
  let ty ← mkEq (mkApp (mkConst ``Cell.special) c) (mkConst ``Bool.false)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← withReducible (isDefEq (← instantiateMVars d.type) ty) then
      throwError "check_known_special: known already"
  let pf ← mkEqRefl (mkConst ``Bool.false)
  let (_, g') ← (← g.assert `hspecial ty pf).intro1P
  replaceMainGoal [g']

/-- `CTOS` (`i`) from the state `S` on a cell whose `special` flag the run cannot tell (a cell of the
message, of the body): by `vm_ctos_any`, the run from the state after it with any slice, gas, loaded
cells and libraries (the path of an exception commits nothing). -/
def ctosAny (i : Instr) (S : Expr) : TacticM Unit := withMainContext do
  unless i matches .ctos do throwError "check_ctos_any: not CTOS"
  let some top ← stackEntry? S 0 | throwError "check_ctos_any: the stack"
  unless top.isAppOfArity ``Value.cell 1 do throwError "check_ctos_any: no cell"
  if (← specialOf? top.appArg!).isSome || Exec.isClosed top.appArg! then
    throwError "check_ctos_any: a cell the run knows"
  -- (the message cell of a run with rules: ordinary, and its header, the sender in it, is that of the environment)
  for d in ← getLCtx do
    if d.type.isAppOfArity `TvmLean.Tx.IntHeader 2 && d.type.getArg! 0 == top.appArg! then
      throwError "check_ctos_any: the message"
  framedAny S (← `(tactic| (vm_ctos_any; · intro r h; check_not_committed r h)))
  if ← byFramed? S then
    let rflI := mkIdent `rfl
    evalTactic (← `(tactic| (intro s' g lc ll fuel hfuel h; obtain ⟨sl, $rflI:ident⟩ := h)))
  else evalTactic (← `(tactic| intro sl g lc ll fuel hfuel))
  evalTactic (← `(tactic| (simp only [Framed.after]; vm_forget_unused)))

/-- `CONFIGPARAM`/`CONFIGOPTPARAM` (`i`) on a configuration the run does not know (`c7` any): by
`vm_config_param_any`, the runs with the parameter found (any cell) and with none. -/
def configParamAny (i : Instr) (S : Expr) : TacticM Unit := withMainContext do
  unless i matches .tonEnvOp (.configParam _) do throwError "check_framed: not CONFIGPARAM"
  framedAny S (← `(tactic| (vm_config_param_any; · intro r h; check_not_committed r h)))
  evalTactic (← `(tactic| intro s' g lc ll fuel hfuel h))
  evalTactic (← `(tactic| simp only [Framed.ConfigOk] at h))
  -- `rfl` of a pattern by `mkIdent`: written in the quotation it is a hygienic name, which `rcases`
  -- takes for a new hypothesis, not for the substitution
  let rflI := mkIdent `rfl
  evalTactic (← `(tactic| rcases h with $rflI:ident | ⟨c, $rflI:ident⟩))
  evalTactic (← `(tactic| all_goals (simp only [Framed.after]; vm_forget_unused)))

/-- The step of the instruction itself at the main goal (`check_step`), kept if it runs the
instruction through: no goal left with an instruction unreduced (`execInstr`). A fuel that is a
variable is split first, as `check_one_step` does before a step (the framed lemmas take any fuel):
the run out of fuel is left as it is. The step has half of the step's heartbeats
(`check.stepHeartbeats`; 100000 without it), and an exception of the step, the heartbeats used up
among them, is a failure of it (`tryCatchRuntimeEx`: `try ... catch` does not catch a runtime
exception, and the step's other ways would not be tried). Whether it did (nothing kept if not).
`REWRITESTDADDR` on a slice that the run reads, as one `LDMSGADDR` split by its kind, is so run
exactly: the framed lemma would give any address for every kind, also for those whose rewrite
throws, and every one of those runs would go on. So is the deletion of `DICT*REMMIN`/`MAX`
(`dictMinMaxAny`), with `left`: a goal may keep the instruction, as the run of the step again with
the libraries `max_library_loads` refuses (`VmState.stepRefusingWith`, which the next steps
reduce). -/
def exactStep? (left : Bool := false) : TacticM Bool := do
  let s ← saveState
  let hb := match check.stepHeartbeats.get (← getOptions) with
    | 0 => 100000
    | n => n / 2
  tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := hb * 1000 }) do
      evalTactic (← `(tactic| check_mark_pos))
      evalTactic (← `(tactic| try (vm_fuel <;>
        try simp only [VmState.runWith_zero, ↓ excnoToIntStop, Excno.toInt])))
      let mut out : List MVarId := []
      let mut stepped := false
      for g in ← getGoals do
        if ← g.isAssigned then continue
        let t ← instantiateMVars (← g.getType)
        -- the run of the step (the one out of fuel has none left after `simp`)
        if (t.find? (·.isAppOfArity ``VmState.runWith 3)).isNone then
          out := out ++ [g]
          continue
        setGoals [g]
        evalTactic (← `(tactic| first | check_fast_step [] | check_step []))
        stepped := true
        out := out ++ (← getGoals)
      unless stepped do throwError "check_framed: no step"
      unless left do
        for g in out do
          let t ← instantiateMVars (← g.getType)
          if (t.find? (·.isAppOfArity ``execInstr 1)).isSome then
            throwError "check_framed: the step left the instruction"
      setGoals out
      return true)
    (fun _ => do
      s.restore
      return false)

/-- `REWRITEVARADDR`/`REWRITEVARADDRQ` (`i`) from the state `S` on a slice the run does not know (a
part of the message): by `vm_rewrite_var_addr_any`, the runs with any workchain and address (and,
for `REWRITEVARADDRQ`, with none). -/
def rewriteVarAddrAny (i : Instr) (S : Expr) : TacticM Unit := withMainContext do
  unless i matches .tonEnvOp (.rewriteVarAddr _) do throwError "check_framed: not REWRITEVARADDR"
  let some top ← stackEntry? S 0 | throwError "check_framed: the stack"
  unless top.isAppOfArity ``Value.slice 1 do throwError "check_framed: no slice"
  if Exec.isClosed top.appArg! then throwError "check_framed: a slice the run knows"
  framedAny S (← `(tactic| (vm_rewrite_var_addr_any; · intro r h; check_not_committed r h)))
  evalTactic (← `(tactic| intro s' g lc ll fuel hfuel h))
  evalTactic (← `(tactic| simp only [Framed.RewriteOk] at h))
  let rflI := mkIdent `rfl
  evalTactic (← `(tactic| first | obtain ⟨wc, a, $rflI:ident⟩ := h | rcases h with ⟨wc, a, $rflI:ident⟩ | $rflI:ident))
  evalTactic (← `(tactic| all_goals (simp only [Framed.after]; vm_forget_unused)))

/-- `REWRITESTDADDR`/`REWRITESTDADDRQ` (`i`) from the state `S` on a slice the run does not know
(the sender's address): the fast step, which keeps what address was read as a hypothesis, else by
`vm_rewrite_std_addr_any`, the runs with any workchain and address (and, for `REWRITESTDADDRQ`,
with none). -/
def rewriteStdAddrAny (i : Instr) (S : Expr) : TacticM Unit := withMainContext do
  unless i matches .tonEnvOp (.rewriteStdAddr _) do throwError "check_framed: not REWRITESTDADDR"
  let some top ← stackEntry? S 0 | throwError "check_framed: the stack"
  unless top.isAppOfArity ``Value.slice 1 do throwError "check_framed: no slice"
  if Exec.isClosed top.appArg! then throwError "check_framed: a slice the run knows"
  -- the fast step: by the address the slice has (`Slice.stdAddr`)
  let s ← saveState
  try
    evalTactic (← `(tactic| check_mark_pos))
    evalTactic (← `(tactic| check_fast_step []))
    return
  catch _ => s.restore
  framedAny S (← `(tactic| (vm_rewrite_std_addr_any; · intro r h; check_not_committed r h)))
  evalTactic (← `(tactic| intro s' g lc ll fuel hfuel h))
  evalTactic (← `(tactic| simp only [Framed.RewriteStdOk] at h))
  -- `rfl` by `mkIdent`, as in `rewriteVarAddrAny`: a hygienic `rfl` would name a hypothesis
  let rflI := mkIdent `rfl
  evalTactic (← `(tactic| first | obtain ⟨wc, a, $rflI:ident⟩ := h | rcases h with ⟨wc, a, $rflI:ident⟩ | $rflI:ident))
  evalTactic (← `(tactic| all_goals (simp only [Framed.after]; vm_forget_unused)))

/-- A hypothesis says the dictionary of the root cell `rc` well formed: it mentions `Dict.WF` and
`rc`. -/
def wfKnown (rc : Expr) : TacticM Bool := withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if (ty.find? (·.isConstOf ``Dict.WF)).isSome && (ty.find? (· == rc)).isSome then
      return true
  return false

/-- `DICTGET`/`DICTIGET`/`DICTUGET` (`i`, not `REF`) from the state `S` on a dictionary the run does not know:
by `vm_dict_get_any`, the runs with a value found (any slice) and with none. A lookup by a slice in a dictionary known well-formed is
left to the fast step (`Framed.Fine.getRun`: what its map says of the key, too). -/
def dictGetAny (i : Instr) (S : Expr) : TacticM Unit := withMainContext do
  unless i matches .dictGet _ _ false do throwError "check_dict_get_any: not DICTGET/DICTIGET/DICTUGET"
  let some root ← stackEntry? S 1 | throwError "check_dict_get_any: the stack"
  unless root.isAppOfArity ``Value.cell 1 do throwError "check_dict_get_any: no cell"
  if Exec.isClosed root.appArg! then throwError "check_dict_get_any: a dictionary the run knows"
  if i matches .dictGet false _ _ then
    if ← wfKnown root.appArg! then throwError "check_dict_get_any: left to the fast step"
  -- (for the probe of `contract-check --standard`: the size of the keys of a dictionary it may ask to be well formed)
  if check.progress.get (← getOptions) then
    if let some n ← stackEntry? S 0 then
      if let some k ← getIntValue? (n.getArg! 0).appArg! then progressLine s!"[dict] {k}"
  framedAny S (← if i matches .dictGet false _ _ then
      `(tactic| (vm_dict_get_slice_any; · intro r h; check_not_committed r h))
    else `(tactic| (vm_dict_get_any; · intro r h; check_not_committed r h)))
  if ← byFramed? S then
    let rflI := mkIdent `rfl
    evalTactic (← `(tactic| (intro s' g lc ll fuel hfuel h; simp only [Framed.DictOk] at h
                             rcases h with ⟨sl, $rflI:ident⟩ | $rflI:ident)))
  evalTactic (← `(tactic| all_goals (intros; simp only [Framed.after]; vm_forget_unused)))

/-- Fails unless the dictionary of the state `S` (the second entry of its stack) is a cell the run does not know and no
hypothesis says well formed: of one that is, the specifications say what the map has. -/
def unknownDict (S : Expr) : TacticM Unit := do
  let some root ← stackEntry? S 1 | throwError "check_framed: the stack"
  unless root.isAppOfArity ``Value.cell 1 do throwError "check_framed: no cell"
  if Exec.isClosed root.appArg! then throwError "check_framed: a dictionary the run knows"
  if ← wfKnown root.appArg! then throwError "check_framed: a dictionary known well formed"

/-- `DICT{,I,U}DEL` from the state `S` on a dictionary the run does not know (`unknownDict`): the runs with any new root
(null or a cell) and any flag (TvmLean/Proofs/Exec/FramedDictDel.lean). -/
def dictDelAny (S : Expr) : TacticM Unit := withMainContext do
  unknownDict S
  framedBy S
  let rflI := mkIdent `rfl
  evalTactic (← `(tactic| (intro s' g lc ll fuel hfuel h; simp only [Framed.RootFlagOk] at h
                           rcases h with ⟨f, $rflI:ident⟩ | ⟨c, f, $rflI:ident⟩)))
  evalTactic (← `(tactic| all_goals (simp only [Framed.after]; vm_forget_unused)))

/-- `DICT{,I,U}GETREF` from the state `S` on a dictionary the run does not know (no `Dict.WF` of it known: else the
specifications say what the map has): the runs with a cell found, any, and with none
(TvmLean/Proofs/Exec/FramedDictGetRef.lean). -/
def dictGetRefAny (S : Expr) : TacticM Unit := withMainContext do
  unknownDict S
  framedBy S
  let rflI := mkIdent `rfl
  evalTactic (← `(tactic| (intro s' g lc ll fuel hfuel h; simp only [Framed.DictRefOk] at h
                           rcases h with ⟨c, $rflI:ident⟩ | $rflI:ident)))
  evalTactic (← `(tactic| all_goals (simp only [Framed.after]; vm_forget_unused)))

/-- `DICT*MIN`/`MAX` (`i`, any form) from the state `S` on a dictionary the run does not know: by
`vm_dict_minmax_any`, the runs with the minimum or maximum found (any value and key, and for `REM`
any new root, null or a cell) and with none. On a dictionary known well formed (`wfKnown`) by the fast step
(`Framed.Fine.minMax`, `Framed.Fine.remMinMax`: the value found is that of the key in the map); a `REM` form
there else by its own step where that step runs it through (`exactStep?`). The new root of a `REM` form is
then the root the deletion computes (`dictDeleteWithLoads`), of which an invariant of the dictionary
can be shown (`Dict.WF.delete`, `Dict.value_deleteAny`), not any root. Of a dictionary with no such
fact nothing could be shown, and its step splits on every way the walk and the deletion may go. -/
def dictMinMaxAny (i : Instr) (S : Expr) : TacticM Unit := withMainContext do
  let .dictGetMinMax args5 := i | throwError "check_framed: not DICT*MIN/MAX"
  let some root ← stackEntry? S 1 | throwError "check_framed: the stack"
  unless root.isAppOfArity ``Value.cell 1 do throwError "check_framed: no cell"
  if Exec.isClosed root.appArg! then throwError "check_framed: a dictionary the run knows"
  if ← wfKnown root.appArg! then
    let s ← saveState
    try
      evalTactic (← `(tactic| (check_mark_pos; check_fast_step [])))
      return
    catch _ => s.restore
    if args5 &&& 16 == 16 then
      if ← exactStep? (left := true) then return
  framedAny S (← `(tactic| (vm_dict_minmax_any; · intro r h; check_not_committed r h)))
  evalTactic (← `(tactic| intro s' g lc ll fuel hfuel h))
  evalTactic (← `(tactic| try simp only [Framed.MinMaxOk] at h))
  let rflI := mkIdent `rfl
  if args5 &&& 16 == 16 then
    evalTactic (← `(tactic|
      rcases h with ⟨v, k, $rflI:ident⟩ | ⟨r, v, k, $rflI:ident⟩ | $rflI:ident | ⟨r, $rflI:ident⟩))
  else
    evalTactic (← `(tactic| rcases h with ⟨v, k, $rflI:ident⟩ | $rflI:ident))
  evalTactic (← `(tactic| all_goals (simp only [Framed.after]; vm_forget_unused)))

/-- `DICT*GETNEXT`/`PREV` (`i`, any form) from the state `S` on a dictionary the run does not know: by
`vm_dict_near_any`, the runs with a key found (any value and key) and with none. -/
def dictNearAny (i : Instr) (S : Expr) : TacticM Unit := withMainContext do
  unless i matches .dictGetNear _ do throwError "check_framed: not DICT*GETNEXT/PREV"
  let some root ← stackEntry? S 1 | throwError "check_framed: the stack"
  unless root.isAppOfArity ``Value.cell 1 do throwError "check_framed: no cell"
  if Exec.isClosed root.appArg! then throwError "check_framed: a dictionary the run knows"
  framedAny S (← `(tactic| (vm_dict_near_any; · intro r h; check_not_committed r h)))
  evalTactic (← `(tactic| intro s' g lc ll fuel hfuel h))
  evalTactic (← `(tactic| try simp only [Framed.NearOk] at h))
  let rflI := mkIdent `rfl
  evalTactic (← `(tactic| rcases h with ⟨v, k, $rflI:ident⟩ | $rflI:ident))
  evalTactic (← `(tactic| all_goals (simp only [Framed.after]; vm_forget_unused)))

/-- Whether the predicate of the goal's results (the invariant, a rule), or a hypothesis, speaks of the map of a
dictionary: a constant of the namespace `TvmLean.Dict` in it, or in the definitions it is made of (at most 10000),
those of the library that are no part of a layout left out. Where none does, the dictionary a run writes may be any. -/
def mapsAsked (g : MVarId) : MetaM Bool := g.withContext do
  if (← instantiateMVars (← g.getType)).isAppOf ``MapsTo then return true
  let env ← getEnv
  let ofDict (n : Name) : Bool := (`TvmLean.Dict).isPrefixOf n && n != `TvmLean.Dict
  let mut todo := ((← keepsParts? (← instantiateMVars (← g.getType))).map (·.1.getUsedConstants)).getD #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← isProp d.type then todo := todo ++ (← instantiateMVars d.type).getUsedConstants
  let mut seen : NameSet := {}
  for _ in [0:10000] do
    let some n := todo.back? | return false
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if ofDict n then return true
    -- the definitions of the invariant's file, and of the layouts
    let own := (`TvmLean.Contracts).isPrefixOf n || !(`TvmLean).isPrefixOf n && (env.getModuleIdxFor? n).isNone
    unless own do continue
    if let some (.defnInfo v) := env.find? n then todo := todo ++ v.value.getUsedConstants
  return true

/-- A set (`i`: `DICT{,I,U}SET{,REF,B}` in any mode, `DICT{,I,U}REPLACEB`) from the state `S` on a
dictionary the run does not know and of which no `Dict.WF` is known (a dictionary known well formed
is left to the specifications of TvmLean/Proofs/Exec/Spec/DictSet.lean, which say what it maps), or
on the empty dictionary (null) if nothing asks what the new one maps (`mapsAsked`; its cell written out, the label
of a key the run does not know in each of its forms, is ten times the state) or for `REPLACEB` (no
specification has it): by `vm_dict_set_any`, the runs with any new root (null or a cell) and any flag. -/
def dictSetAny (i : Instr) (S : Expr) : TacticM Unit := withMainContext do
  let some root ← stackEntry? S 1 | throwError "check_framed: the stack"
  let empty ← if root.isConstOf ``Value.null then
      if i matches .dictReplaceB _ _ then pure true else pure !(← mapsAsked (← getMainGoal))
    else pure false
  unless empty do
    unless root.isAppOfArity ``Value.cell 1 do throwError "check_framed: no cell"
    let rc := root.appArg!
    if Exec.isClosed rc then throwError "check_framed: a dictionary the run knows"
    if ← wfKnown rc then throwError "check_framed: a dictionary known well formed"
  framedAny S (← `(tactic| (vm_dict_set_any; · intro r h; check_not_committed r h)))
  evalTactic (← `(tactic| intro s' g lc ll fuel hfuel h))
  evalTactic (← `(tactic| try simp only [Framed.SetOk] at h))
  let rflI := mkIdent `rfl
  let isSet : Bool := match i with
    | .dictSet _ _ _ .set => true
    | .dictSetB _ _ .set => true
    | _ => false
  if isSet then
    evalTactic (← `(tactic| rcases h with $rflI:ident | ⟨c, $rflI:ident⟩))
  else
    evalTactic (← `(tactic| rcases h with ⟨f, $rflI:ident⟩ | ⟨c, f, $rflI:ident⟩))
  evalTactic (← `(tactic| all_goals (simp only [Framed.after]; vm_forget_unused)))

/-- `DICT{,I,U}GETOPTREF` from the state `S` on a dictionary the run does not know: by
`vm_dict_getoptref_any`, the runs with a cell found (any) and with none. -/
def dictGetOptRefAny (S : Expr) : TacticM Unit := withMainContext do
  let some root ← stackEntry? S 1 | throwError "check_framed: the stack"
  unless root.isAppOfArity ``Value.cell 1 do throwError "check_framed: no cell"
  if Exec.isClosed root.appArg! then throwError "check_framed: a dictionary the run knows"
  framedAny S (← `(tactic| (vm_dict_getoptref_any; · intro r h; check_not_committed r h)))
  evalTactic (← `(tactic| intro s' g lc ll fuel hfuel h))
  evalTactic (← `(tactic| try simp only [Framed.OptRefOk] at h))
  let rflI := mkIdent `rfl
  evalTactic (← `(tactic| rcases h with $rflI:ident | ⟨c, $rflI:ident⟩))
  evalTactic (← `(tactic| all_goals (simp only [Framed.after]; vm_forget_unused)))

/-- `DICT{,I,U}SETGETOPTREF` from the state `S` on a dictionary the run does not know, or on the
empty one (null; no specification has it): by `vm_dict_setgetoptref_any`, the runs with each new
root and old value null or any cell. -/
def dictSetGetOptRefAny (S : Expr) : TacticM Unit := withMainContext do
  let some root ← stackEntry? S 1 | throwError "check_framed: the stack"
  unless root.isConstOf ``Value.null do
    unless root.isAppOfArity ``Value.cell 1 do throwError "check_framed: no cell"
    if Exec.isClosed root.appArg! then throwError "check_framed: a dictionary the run knows"
  framedAny S (← `(tactic| (vm_dict_setgetoptref_any; · intro r h; check_not_committed r h)))
  evalTactic (← `(tactic| intro s' g lc ll fuel hfuel h))
  evalTactic (← `(tactic| try simp only [Framed.SetGetOptRefOk] at h))
  let rflI := mkIdent `rfl
  evalTactic (← `(tactic| rcases h with $rflI:ident | ⟨c, $rflI:ident⟩ | ⟨r, $rflI:ident⟩ | ⟨r, c, $rflI:ident⟩))
  evalTactic (← `(tactic| all_goals (simp only [Framed.after]; vm_forget_unused)))

/-- A framed step on a dictionary (at the stack's position 1) the run does not know, or on the empty
one if `null` (`PFXDICT*`: their private, recursive walks do not compute on null either): the
tactic `tac`, then the runs with the stack `ok` (`Framed.PfxGetQOk`, `Framed.PfxGetOk`,
`Framed.RootFlagOk` or `Framed.OptRefOk`) taken apart. -/
def dictAny (S : Expr) (null : Bool) (tac : TSyntax `tactic) (ok : Name) : TacticM Unit := withMainContext do
  let some root ← stackEntry? S 1 | throwError "check_framed: the stack"
  unless null && root.isConstOf ``Value.null do
    unless root.isAppOfArity ``Value.cell 1 do throwError "check_framed: no cell"
    if Exec.isClosed root.appArg! then throwError "check_framed: a dictionary the run knows"
  evalTactic tac
  evalTactic (← `(tactic| (· intro r h; check_not_committed r h)))
  evalTactic (← `(tactic| intro s' g lc ll fuel hfuel h))
  let okI := mkIdent ok
  evalTactic (← `(tactic| try simp only [$okI:ident] at h))
  let rflI := mkIdent `rfl
  if ok == ``Framed.PfxGetQOk then
    evalTactic (← `(tactic| rcases h with ⟨k, $rflI:ident⟩ | ⟨p, v, k, $rflI:ident⟩))
  else if ok == ``Framed.PfxGetOk then
    evalTactic (← `(tactic| rcases h with ⟨p, v, k, $rflI:ident⟩))
  else if ok == ``Framed.OptRefOk then
    evalTactic (← `(tactic| rcases h with $rflI:ident | ⟨c, $rflI:ident⟩))
  else
    evalTactic (← `(tactic| rcases h with ⟨f, $rflI:ident⟩ | ⟨c, f, $rflI:ident⟩))
  evalTactic (← `(tactic| all_goals (simp only [Framed.after]; vm_forget_unused)))

/-- `GETEXTRABALANCE` on any balance: by `vm_extra_balance_any`, the runs with any integer pushed and any
counters of the cheap calls. -/
def extraBalanceAny : TacticM Unit := withMainContext do
  evalTactic (← `(tactic| vm_extra_balance_any))
  evalTactic (← `(tactic| (· intro r h; check_not_committed r h)))
  evalTactic (← `(tactic| intro s' g lc ll ec fg fuel hfuel h))
  let rflI := mkIdent `rfl
  evalTactic (← `(tactic| rcases h with ⟨x, $rflI:ident⟩))
  evalTactic (← `(tactic| all_goals (simp only [Framed.afterC]; vm_forget_unused)))

/-- A BLS form with a count on the stack the run does not know (at the stack's position 0, 1 for
`BLS_AGGREGATEVERIFY`, 2 for `BLS_FASTAGGREGATEVERIFY`): by `vm_bls_any`, the runs with some entries
popped and a slice or an integer pushed. -/
def blsAny (i : Instr) (S : Expr) : TacticM Unit := withMainContext do
  let .cryptoOp (.ext op) := i | throwError "check_framed: not a BLS form"
  let depth : Nat := match op with
    | .blsFastAggregateVerify => 2
    | .blsAggregateVerify => 1
    | _ => 0
  let some cnt ← stackEntry? S depth | throwError "check_framed: the stack"
  if Exec.isClosed cnt then throwError "check_framed: a count the run knows"
  evalTactic (← `(tactic| vm_bls_any))
  evalTactic (← `(tactic| (· intro r h; check_not_committed r h)))
  evalTactic (← `(tactic| intro s' g lc ll fuel hfuel h))
  evalTactic (← `(tactic| simp only [Framed.BlsSliceOk, Framed.BlsIntOk] at h))
  let rflI := mkIdent `rfl
  evalTactic (← `(tactic| rcases h with ⟨s0, v, hb, $rflI:ident⟩))
  evalTactic (← `(tactic| all_goals (simp only [Framed.after]; vm_forget_unused)))

/-- The instruction the run in the main goal is about to run (`nextInstr?`), with the state. -/
def mainNextInstr (what : String) : TacticM (MVarId × Instr × Expr) := withMainContext do
  let g ← getMainGoal
  let some (i, S) ← nextInstr? (← instantiateMVars (← g.getType)) | throwError "{what}: no instruction"
  return (g, i, S)

/-- `check_known_special`: `knownSpecial` on the instruction the run is about to run. -/
elab "check_known_special" : tactic => do
  let (g, i, S) ← mainNextInstr "check_known_special"
  knownSpecial g i S

/-- `check_ctos_any`: `ctosAny` on the instruction the run is about to run. -/
elab "check_ctos_any" : tactic => do
  let (_, i, S) ← mainNextInstr "check_ctos_any"
  ctosAny i S

/-- `check_dict_get_any`: `dictGetAny` on the instruction the run is about to run. -/
elab "check_dict_get_any" : tactic => do
  let (_, i, S) ← mainNextInstr "check_dict_get_any"
  dictGetAny i S

/-- The framed steps of `check_framed`: each runs its instructions on a cell or slice the run does
not know (`FramedStep.of?`). -/
inductive FramedStep where
  /-- `CTOS` (`ctosAny`). -/
  | ctos
  /-- `DICTGET`/`DICTIGET`/`DICTUGET` (`dictGetAny`). -/
  | dictGet
  /-- `DICTGETREF`/`DICTIGETREF`/`DICTUGETREF` (`dictGetRefAny`). -/
  | dictGetRef
  /-- `DICTDEL`/`DICTIDEL`/`DICTUDEL` (`dictDelAny`). -/
  | dictDel
  /-- `CONFIGPARAM`/`CONFIGOPTPARAM` (`configParamAny`). -/
  | configParam
  /-- `REWRITEVARADDR{Q}` (`rewriteVarAddrAny`). -/
  | rewriteVarAddr
  /-- `REWRITESTDADDR{Q}` (`rewriteStdAddrAny`). -/
  | rewriteStdAddr
  /-- `DICT{,I,U}{,REM}{MIN,MAX}{,REF}` (`dictMinMaxAny`). -/
  | dictMinMax
  /-- `DICT{,I,U}GET{NEXT,PREV}{,EQ}` (`dictNearAny`). -/
  | dictNear
  /-- `DICT{,I,U}SET{,REF,B}` in any mode, `DICT{,I,U}REPLACEB` (`dictSetAny`). -/
  | dictSet
  /-- `DICT{,I,U}GETOPTREF` (`dictGetOptRefAny`). -/
  | dictGetOptRef
  /-- `DICT{,I,U}SETGETOPTREF` (`dictSetGetOptRefAny`). -/
  | dictSetGetOptRef
  /-- `PFXDICTGETQ` (`dictAny`, `vm_pfx_getq_any`). -/
  | pfxGetQ
  /-- `PFXDICTGET` (`dictAny`, `vm_pfx_get_any`). -/
  | pfxGet
  /-- `PFXDICTDEL` (`dictAny`, `vm_pfx_del_any`). -/
  | pfxDel
  /-- `PFXDICT{SET,REPLACE,ADD}` (`dictAny`, `vm_pfx_set_any`). -/
  | pfxSet
  /-- `SUBDICT{,I,U}{,RP}GET` (`dictAny`, `vm_subdict_get_any`). -/
  | subdictGet
  /-- `GETEXTRABALANCE` (`extraBalanceAny`). -/
  | extraBalance
  /-- The BLS forms with a count on the stack (`blsAny`). -/
  | bls
  /-- `GETSTORAGEFEE`, `GETGASFEE{,SIMPLE}`, `GETFORWARDFEE{,SIMPLE}`, `GETORIGINALFWDFEE` (`feeAny`). -/
  | fee
  deriving Repr, BEq, Inhabited

/-- The framed step `check_framed` takes for `i`, if any: the dispatch of `check_framed`, and the forms
tools/spec-coverage counts as run by a framed step (its class `framed`). -/
def FramedStep.of? : Instr → Option FramedStep
  | .ctos => some .ctos
  | .dictGet _ _ false => some .dictGet
  | .dictGet _ _ true => some .dictGetRef
  | .dictExt (.del _ _) => some .dictDel
  | .tonEnvOp (.configParam _) => some .configParam
  | .tonEnvOp (.rewriteVarAddr _) => some .rewriteVarAddr
  | .tonEnvOp (.rewriteStdAddr _) => some .rewriteStdAddr
  | .dictGetMinMax _ => some .dictMinMax
  | .dictGetNear _ => some .dictNear
  | .dictSet _ _ _ _ => some .dictSet
  | .dictSetB _ _ _ => some .dictSet
  | .dictReplaceB _ _ => some .dictSet
  | .dictExt (.getOptRef _ _) => some .dictGetOptRef
  | .dictExt (.setGetOptRef _ _) => some .dictSetGetOptRef
  | .dictExt (.pfxGet .getQ) => some .pfxGetQ
  | .dictExt (.pfxGet .get) => some .pfxGet
  | .dictExt .pfxDel => some .pfxDel
  | .dictExt (.pfxSet _) => some .pfxSet
  | .dictExt (.subdictGet _ _ _) => some .subdictGet
  | .tonEnvOp .getExtraBalance => some .extraBalance
  | .cryptoOp (.ext .blsAggregate) | .cryptoOp (.ext .blsFastAggregateVerify)
  | .cryptoOp (.ext .blsAggregateVerify) | .cryptoOp (.ext .blsG1MultiExp)
  | .cryptoOp (.ext .blsG2MultiExp) | .cryptoOp (.ext .blsPairing) => some .bls
  | .tonEnvOp .getStorageFee | .tonEnvOp .getGasFee | .tonEnvOp .getGasFeeSimple | .tonEnvOp .getForwardFee
  | .tonEnvOp .getForwardFeeSimple | .tonEnvOp .getOriginalFwdFee => some .fee
  | _ => none

/-- The name of a framed step (tools/spec-coverage prints it). -/
def FramedStep.name : FramedStep → String
  | .ctos => "ctosAny"
  | .dictGet => "dictGetAny"
  | .dictGetRef => "dictGetRefAny"
  | .dictDel => "dictDelAny"
  | .configParam => "configParamAny"
  | .rewriteVarAddr => "rewriteVarAddrAny"
  | .rewriteStdAddr => "rewriteStdAddrAny"
  | .dictMinMax => "dictMinMaxAny"
  | .dictNear => "dictNearAny"
  | .dictSet => "dictSetAny"
  | .dictGetOptRef => "dictGetOptRefAny"
  | .dictSetGetOptRef => "dictSetGetOptRefAny"
  | .pfxGetQ => "pfxGetQAny"
  | .pfxGet => "pfxGetAny"
  | .pfxDel => "pfxDelAny"
  | .pfxSet => "pfxSetAny"
  | .subdictGet => "subdictGetAny"
  | .extraBalance => "extraBalanceAny"
  | .bls => "blsAny"
  | .fee => "feeAny"

/-- A fee computed from the prices of the configuration (TvmLean/Proofs/Exec/FramedFees.lean) from the state `S`: any
integer. Its formula, and the forms of the prices it depends on, are no matter of an invariant, and its specification
is a path for each. -/
def feeAny (S : Expr) : TacticM Unit := withMainContext do
  framedBy S
  let rflI := mkIdent `rfl
  evalTactic (← `(tactic| (intro s' g lc ll fuel hfuel h; obtain ⟨x, $rflI:ident⟩ := h)))
  evalTactic (← `(tactic| (simp only [Framed.after]; vm_forget_unused)))

/-- The framed step of `FramedStep.of? i` on the main goal (`check_framed`). -/
def framedStep (i : Instr) (S : Expr) : TacticM Unit := do
  match FramedStep.of? i with
  | some .ctos => ctosAny i S
  | some .dictGet => dictGetAny i S
  | some .dictGetRef => dictGetRefAny S
  | some .dictDel => dictDelAny S
  | some .configParam => configParamAny i S
  | some .fee => feeAny S
  | some .rewriteVarAddr => rewriteVarAddrAny i S
  | some .rewriteStdAddr => rewriteStdAddrAny i S
  | some .dictMinMax => dictMinMaxAny i S
  | some .dictNear => dictNearAny i S
  | some .dictSet => dictSetAny i S
  | some .dictGetOptRef => dictGetOptRefAny S
  | some .dictSetGetOptRef => dictSetGetOptRefAny S
  | some .pfxGetQ => dictAny S true (← `(tactic| vm_pfx_getq_any)) ``Framed.PfxGetQOk
  | some .pfxGet => dictAny S true (← `(tactic| vm_pfx_get_any)) ``Framed.PfxGetOk
  | some .pfxDel => dictAny S true (← `(tactic| vm_pfx_del_any)) ``Framed.RootFlagOk
  | some .pfxSet => dictAny S true (← `(tactic| vm_pfx_set_any)) ``Framed.RootFlagOk
  | some .subdictGet => dictAny S false (← `(tactic| vm_subdict_get_any)) ``Framed.OptRefOk
  | some .extraBalance => extraBalanceAny
  | some .bls => blsAny i S
  | none => throwError "check_framed: not an instruction on a cell the run does not know"

/-- `check_framed`: the instruction the run is about to run decoded once; for `CTOS` and `XCTOS`
`knownSpecial` first (a cell ordinary by definition), then the framed step of `FramedStep.of?`:
`ctosAny`, `dictGetAny`, `configParamAny`, `rewriteVarAddrAny`, `rewriteStdAddrAny`, `dictMinMaxAny`,
`dictNearAny`, `dictSetAny`, `dictGetOptRefAny`, `dictSetGetOptRefAny`, `dictAny`, `extraBalanceAny` or
`blsAny`;
the global version split on first if the run does not know whether it reaches the instruction's
(`Exec.versionLe?`). Fails for any other instruction. -/
elab "check_framed" : tactic => do
  let (g, i, S) ← mainNextInstr "check_framed"
  -- (the behaviour map keeps what came out of a dictionary: `foundStep`, a part of the fast step)
  if (← instantiateMVars (← g.getType)).consumeMData.isAppOfArity ``MapsTo 3 then
    if (← g.withContext do framedOf? i (← whnfR (← mkAppM ``VmState.stack #[S])) true).isSome then
      throwError "check_framed: the map's own step"
  if i matches .xctos then
    knownSpecial g i S
    return
  if i matches .ctos then
    let s ← saveState
    try
      knownSpecial g i S
      return
    catch _ => s.restore
  -- an instruction of a later global version (`GETEXTRABALANCE`, version 10) under a version the
  -- run does not know: the run split on it first, the framed step where it is reached (the goal
  -- where it is not left to the steps of the run: the invalid opcode)
  let mut notReached : List MVarId := []
  if (FramedStep.of? i).isSome then
    let (k, gvE) ← Exec.framedVersion S
    let split? ← g.withContext do
      if (← Exec.versionLe? k gvE).isSome then return none
      let gvW ← whnfCore (← whnfR gvE)
      let p ← mkAppM ``LE.le #[mkNatLit k, gvW]
      if (← Exec.omegaFrom? gvW (mkNot p)).isSome then
        throwError "check_framed: the global version is below the {k} of the instruction"
      return some p
    if let some p := split? then
      let (pos, neg) ← g.byCases p `hver
      replaceMainGoal [pos.mvarId]
      notReached := [neg.mvarId]
  framedStep i S
  setGoals ((← getGoals) ++ notReached)

/-! ## An exception that ends the run

With `VmState.instrEnd_error_dead` among the lemmas of the steps (`check_run_simp`), an exception an
instruction raises is kept as `VmState.raiseDead` (TvmLean/Proofs/Exec/Framed.lean) instead of being
expanded (the handler's state, its gas checks, the step of `excQuit`). -/

/-- Whether `r` is the run on from an exception kept as `VmState.raiseDead`
(`VmState.runCont exec n (VmState.stepFinish exec S (st.raiseDead x))`). -/
def isDeadRun (r : Expr) : Bool :=
  r.isAppOfArity ``VmState.runCont 3 && (r.getArg! 2).isAppOfArity ``VmState.stepFinish 3 &&
    ((r.getArg! 2).getArg! 2).isAppOfArity ``VmState.raiseDead 2

/-- `check_dead`: the run in the goal goes on from an exception that the handler `excQuit` ends with
nothing committed (`Framed.dead_stepFinish_raiseDead`: `c2` is `excQuit`, nothing committed, an
exception code of at least 2, no library refused or noted): it commits nothing. Fails on any other
goal, or when one of those does not hold by `rfl`/`decide`. -/
elab "check_dead" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, r) ← keepsParts? t | throwError "check_dead: not a run from an exception"
  unless isDeadRun r do throwError "check_dead: not a run from an exception"
  let lem := mkIdent (if t.isAppOf ``KeepsActs then ``keepsActs_of_not_committed
    else if t.isAppOf ``MapsTo then ``mapsTo_of_not_committed else ``keeps_of_not_committed)
  evalTactic (← `(tactic|
    exact $lem _ (Framed.dead_stepFinish_raiseDead _ _ _ rfl rfl (by decide) rfl rfl _)))

/-- `check_undead`: an exception kept as `VmState.raiseDead` that `check_dead` does not close (a
handler other than `excQuit`, a state committed by `COMMIT`), once no `if` is left to split before
it: `VmState.raiseException`, which the next steps expand. Fails if there is none. -/
elab "check_undead" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  unless (t.find? (·.isAppOfArity ``VmState.raiseDead 2)).isSome do throwError "check_undead: no exception"
  let dead := match ← keepsParts? t with
    | some (_, r) => isDeadRun r
    | none => false
  unless dead || (← findSplit? t).isNone do
    throwError "check_undead: an `if` to split first"
  evalTactic (← `(tactic| simp only [VmState.raiseDead]))

/-! ## `COMMIT`

`COMMIT` (and the commit at a normal exit) runs `VmState.tryCommit`, whose test of the depths and
levels of `c4` and `c5` the run cannot decide on data it does not know: the step leaves the pair
`st.tryCommit` (its `fst` tested, its `snd` the state the run goes on from). -/

/-- `check_commit`: the goal holds `st.tryCommit`: the two cases of `tryCommit_cases` (committed,
with `c4` and `c5` of `st`; or nothing done), each written into the goal and the hypotheses. Fails
if there is none. -/
elab "check_commit" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some e := t.find? (·.isAppOfArity ``VmState.tryCommit 1) | throwError "check_commit: no commit"
  let pf ← mkAppM ``tryCommit_cases #[e.appArg!]
  let (h, g') ← (← g.assert `hcommit (← inferType pf) pf).intro1P
  replaceMainGoal [g']
  let hId := mkIdent (← g'.withContext h.getUserName)
  evalTactic (← `(tactic| rcases $hId:ident with $hId:ident | $hId:ident <;>
    simp only [$hId:ident, Bool.false_eq_true] at *))

/-! ## Terms a step leaves that `check_step` does not reduce -/

/-- The heads of the terms `check_unstick` rewrites. -/
def unstickHeads : Array Name := #[``VmState.consumeTupleGas, ``Builder.finalize]

/-- `check_unstick`: a goal whose run is stuck on a term that `check_step` does not reduce, or holds
a term the next steps read better written out: the gas of a tuple `VmState.consumeTupleGas`, a cell
the code built `Builder.finalize` (as `Cell.mkOrdinary` of its bits and references: its `CTOS` by
`ctos_mkOrdinary`, its references and bits read by the lemmas of `Cell.mkOrdinary`). The term
rewritten; fails if there is none (a quick search of the goal first). -/
elab "check_unstick" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless (t.find? fun x => unstickHeads.any (x.isAppOf ·)).isSome do throwError "check_unstick: nothing"
  evalTactic (← `(tactic| simp only [VmState.consumeTupleGas, Builder.finalize,
    Builder.storeBits, Builder.empty, Array.empty_append, Array.append_empty,
    VM.getElem!_singleton, Array.push_empty]))

end TvmLean.Check

-- the action list a step leaves (`#[].push`), for the ends of the paths
attribute [check_close] Array.push_empty

-- an exception an instruction raises kept under a name (`check_dead`)
attribute [check_run_simp ↓] TvmLean.VmState.instrEnd_error_dead

-- a read of an unsigned integer lifted from `Except` into the VM (`GETSTORAGEFEE`)
attribute [check_run_simp] TvmLean.Spec.run_takeBitsAsNatCellUnd

namespace TvmLean

macro_rules
  | `(tactic| check_extra_step [$_args,*]) => `(tactic| first
      | check_dead
      | check_undead
      | check_unstick
      | check_commit
      | check_forget_c7
      | check_framed)

end TvmLean
