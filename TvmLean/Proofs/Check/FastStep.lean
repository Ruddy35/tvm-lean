import TvmLean.Proofs.Tx.Env
import TvmLean.Proofs.Check.Framed
import TvmLean.Proofs.Check.FastDispatch
import TvmLean.Proofs.Check.Globals
import TvmLean.Proofs.Check.Found
import TvmLean.Proofs.Check.ReadOnce
import TvmLean.Proofs.Exec.FineStep
import TvmLean.Proofs.Exec.PaysIf
import TvmLean.Proofs.Exec.FineDict
import TvmLean.Proofs.Exec.FineMinMax
import TvmLean.Proofs.Exec.FineAddr
import TvmLean.Proofs.Exec.DictCodes
import TvmLean.Proofs.Fast.DecodeFact
import TvmLean.Proofs.Exec.Spec.InMsgAny
import TvmLean.Proofs.Exec.Spec.ParamAny
import TvmLean.Proofs.Exec.Spec.TypeErrors

/-!
# A step by the specification of its instruction, without `simp` over the goal

`check_step` (TvmLean/Proofs/Check/Tactic.lean) unfolds a step of the model in the goal: the state
is copied into every branch of the gas checks and of the exceptions, and `simp` goes through all of
it; on a contract of Tolk one or two seconds for any instruction, whatever it does. `check_fast_step`
does the same step by one theorem (`Framed.runWith_fine`, TvmLean/Proofs/Exec/FineStep.lean) that
settles the gas, the exceptions and the libraries once for all, and takes the outcome of the
instruction from its specification (`vm_spec`, `Exec.applySpec`):

* a branch whose condition is simplified to `True` or `False`, or that the hypotheses decide
  (`decideByHyps`, `omegaLinked?`), is taken; else a goal for each side, with the condition as a
  hypothesis (one about the gas is dropped: the gas after the step is any);
* a branch that ends with an exception is closed at once (`Fine.error`, `Fine.throwToHandler`);
* a `match` on an optional value the run does not know (the key of an index) is split, and the write or the lookup
  of a dictionary known well-formed has the outcomes of `Framed.Fine.setRun` and the like
  (TvmLean/Proofs/Exec/FineDict.lean): the new root a variable, with what it is as a hypothesis;
* a success leaves the run from the state after the instruction, written out: only what the
  instruction made is simplified (new stack entries, a new register or continuation), by the lemmas of
  `check_step`, so that the terms have the same forms, with the entries it only moved as variables.

After a `COMMIT` the state it committed is shown good once (`commitPath`), and is a hypothesis from then
on: every way the run may end without another commit is closed by it.

It fails, and `check_step` takes the step, where the theorem or a specification does not apply: at
`COMMIT` itself, under a handler (`TRY`), for a continuation with saved registers, an instruction whose
outcome is no `if` of written-out states.
-/

namespace TvmLean.Check

open Lean Meta Elab Tactic

/-- The simplifier of the steps: the lemmas and procedures of `check_step_simp` with the hints. -/
structure StepSimp where
  ctx : Simp.Context
  procs : Simp.SimprocsArray
  /-- The auxiliary lemmas its theorems name (`_simp_1`, ...), made with it in the environment of a
  theorem: another theorem, or a state restored, lacks them, and `simp` would then do without them. -/
  needs : MadeLemmas

/-- The simplifiers made, by the hints: made once, not at each step (0.1 s: some 400 lemmas). -/
initialize stepSimps : IO.Ref (Std.HashMap String StepSimp) ← IO.mkRef {}

/-- What is known of a place of the code: the instruction there and the code after it, the proofs of
the hypotheses of `runWith_fine` about them, the global version it needs. -/
structure CodeFacts where
  instr : Expr
  rest : Expr
  bitsNe : Expr
  /-- `cp0RequiredVersion code.opcode24 = version`. -/
  verEq : Expr
  version : Nat
  dec : Expr
  /-- The place, for the reports (`posTag`). -/
  tag : Name
  /-- The lemmas these proofs name. -/
  made : MadeLemmas

/-- The facts of the places of the code, by the code (a closed slice). -/
initialize codeFactsCache : IO.Ref (Std.HashMap Expr CodeFacts) ← IO.mkRef {}

/-- An instruction by which a contract can check a signature, other than `CHKSIGNU` and `CHKSIGNS`: these two the reports know by the conditions of a path, of the others they say that they are there. -/
def otherSignature? : Instr → Option String
  | .cryptoOp (.ext op) => match op with
    | .ecrecover | .p256ChkSignU | .p256ChkSignS | .secp256k1XonlyPubkeyTweakAdd | .blsVerify | .blsFastAggregateVerify | .blsAggregateVerify | .blsPairing
    | .rist255Mul | .rist255MulBase | .rist255Qmul | .rist255QmulBase => some op.pretty
    | _ => none
  | _ => none

/-- `Exec.framedFacts` without the comparison of the version, kept in `codeFactsCache`. -/
def codeFacts (code : Expr) : MetaM CodeFacts := do
  if let some f := (← codeFactsCache.get)[code]? then
    -- the lemmas it names are those of an environment: another theorem, or a state put back, may lack them, or have
    -- others by these names
    if ← f.made.still then return f
  let some (cellE, _, _) ← Exec.sliceParts? code | throwError "check_fast_step: the code is not a slice"
  let sv ← codeValue code
  if sv.bitsRemaining == 0 then throwError "check_fast_step: no instruction"
  let (decE, some (iE, nE, restE)) ← timed "decodeExprs" (Fast.Decode.decodeExprs cellE sv) | throwError "check_fast_step: no instruction"
  let b := sv.bitsRemaining
  let opcode := mkNatLit sv.opcode24
  -- said once, whether or not anything else is (`contract-check --standard`: an answer on signed messages may not pass it over)
  if let .ok (i, _, _) := decodeCp0WithBits sv then
    if let some name := otherSignature? i then
      let h ← IO.FS.Handle.mk "/dev/stderr" .append
      h.putStrLn s!"[check] [signature] {name}"
      h.flush
  let decodeE ← mkAppM ``decodeCp0WithBits #[code]
  let bitsE ← mkAppM ``Slice.bitsRemaining #[code]
  let opE ← mkAppM ``Slice.opcode24 #[code]
  let all ← timed "code by the kernel" (do
    if let some p ← Fast.Decode.decodeFact? code cellE sv decE then return p
    closedEq (← mkAppM ``Prod.mk #[bitsE, ← mkAppM ``Prod.mk #[opE, decodeE]])
      (← mkAppM ``Prod.mk #[mkNatLit b, ← mkAppM ``Prod.mk #[opcode, decE]]))
  let parts ← mkAppOptM ``Framed.code_facts #[code, mkNatLit b, opcode, decE, all]
  let hbits ← mkAppM ``And.left #[parts]
  let hop ← mkAppM ``And.left #[← mkAppM ``And.right #[parts]]
  let hdec ← mkAppM ``And.right #[← mkAppM ``And.right #[parts]]
  let tyN := mkConst ``Nat
  let dec ← mkAppOptM ``Exists.intro #[tyN,
    some (← withLocalDeclD `n tyN fun n => do
      mkLambdaFVars #[n] (← mkEq decodeE
        (← mkAppOptM ``Except.ok #[mkConst ``Excno, none,
          ← mkAppM ``Prod.mk #[iE, ← mkAppM ``Prod.mk #[n, restE]]]))),
    nE, hdec]
  let bitsNe ← mkAppM ``Framed.ne_zero_of_eq_ne #[hbits, ← Exec.decideProof (← mkAppM ``Ne #[mkNatLit b, mkNatLit 0])]
  let version := cp0RequiredVersion sv.opcode24
  let ranges ← mkAppM ``Array.toList #[mkConst ``cp0VersionedOpcodes]
  let hv ← mkExpectedTypeHint (← mkEqRefl (mkNatLit version))
    (← mkEq (mkApp2 (mkConst ``Framed.versionIn) ranges opcode) (mkNatLit version))
  let verEq ← mkAppOptM ``Framed.version_of_opcode #[code, opcode, mkNatLit version, hop, hv]
  let tag ← placeTag cellE sv
  let f : CodeFacts := { instr := iE, rest := restE, bitsNe, verEq, version, dec, tag, made := ← madeLemmas #[bitsNe, verEq, dec] }
  codeFactsCache.modify (·.insert code f)
  return f

/-- What is known of the end of a cell of the code: the references left, the proofs that no bit and none or
some reference is left; for the implicit `JMPREF` the cell it goes on in, that it is there and ordinary. -/
structure EndFacts where
  bits : Expr
  refs : Expr
  next : Option (Expr × Expr × Expr)
  tag : Name
  /-- The lemmas these proofs name. -/
  made : MadeLemmas

/-- The facts of the ends of cells, by the code (a closed slice). -/
initialize endFactsCache : IO.Ref (Std.HashMap Expr EndFacts) ← IO.mkRef {}

/-- The facts of the end of a cell of the code, kept in `endFactsCache`. -/
def endFacts (code : Expr) : MetaM EndFacts := do
  if let some f := (← endFactsCache.get)[code]? then if ← f.made.still then return f
  let some (cellE, _, _) ← Exec.sliceParts? code | throwError "check_fast_step: the code is not a slice"
  let sv ← codeValue code
  unless sv.bitsRemaining == 0 do throwError "check_fast_step: not the end of a cell"
  let bits ← closedEq (← mkAppM ``Slice.bitsRemaining #[code]) (mkNatLit 0)
  let hrefs ← closedEq (← mkAppM ``Slice.refsRemaining #[code]) (mkNatLit sv.refsRemaining)
  let tag ← placeTag cellE sv
  let f ← if sv.refsRemaining == 0 then pure { bits, refs := hrefs, next := none, tag, made := ← madeLemmas #[bits, hrefs] } else do
    let refs ← mkAppM ``Framed.ne_zero_of_eq_ne
      #[hrefs, ← Exec.decideProof (← mkAppM ``Ne #[mkNatLit sv.refsRemaining, mkNatLit 0])]
    if sv.cell.refs[sv.refPos]!.special then throwError "check_fast_step: a library of the code"
    let c ← mkAppOptM ``getElem! #[none, none, none, none, none, none, ← mkAppM ``Cell.refs #[cellE], mkNatLit sv.refPos]
    let size ← closedEq (← mkAppM ``Array.size #[← mkAppM ``Cell.refs #[cellE]]) (mkNatLit sv.cell.refs.size)
    let pos ← Exec.decideProof (← mkAppM ``LT.lt #[mkNatLit sv.refPos, mkNatLit sv.cell.refs.size])
    let hpos ← mkAppM ``Nat.lt_of_lt_of_eq #[pos, ← mkEqSymm size]
    let special ← closedEq (← mkAppM ``Cell.special #[c]) (mkConst ``Bool.false)
    pure { bits, refs, next := some (c, hpos, special), tag, made := ← madeLemmas #[bits, refs, hpos, special] }
  endFactsCache.modify (·.insert code f)
  return f

/-- The discharger of the steps' lemmas (`check_disch`) as a function of `simp`. -/
def stepDischarge : Simp.Discharge := fun p => dischargeProp? p

/-- The two ends of a message, for `check.debug`. -/
def ends (m : MessageData) : MetaM String := do
  let s ← m.toString
  return if s.length ≤ 500 then s else s.take 250 ++ " ... " ++ s.takeRight 250

/-- `e` simplified by the lemmas of the steps. -/
def StepSimp.run (S : StepSimp) (e : Expr) : MetaM Simp.Result := do
  return (← simp e S.ctx S.procs (discharge? := some stepDischarge)).1

/-- `e` simplified with the stack entries `inert` in it as variables: what the instruction only moves. -/
def StepSimp.runAbstract (S : StepSimp) (inert : Array Expr) (e : Expr) : MetaM Simp.Result := do
  let inert := inert.filter fun x => !x.isFVar && (e.find? (· == x)).isSome
  if inert.isEmpty then return ← S.run e
  let tys ← inert.mapM inferType
  let decls := tys.mapIdx fun i ty => (Name.mkSimple s!"y{i}", fun (_ : Array Expr) => pure ty)
  withLocalDeclsD decls fun ys => do
    let e' := e.replace fun x => (inert.idxOf? x).map (ys[·]!)
    let r ← S.run e'
    let back (x : Expr) : Expr := (x.replaceFVars ys inert).headBeta
    return { expr := back (← instantiateMVars r.expr), proof? := ← r.proof?.mapM fun p => return back (← instantiateMVars p) }

/-- The field `f` of the state term `s`, projections of written-out states reduced and functions
on states unfolded. -/
def stateField (f : Name) (s : Expr) : MetaM Expr := do
  let isProj (e : Expr) : Bool := e.isApp && e.getAppNumArgs == 1 && e.getAppFn.isConst &&
    e.getAppFn.constName!.getPrefix == ``VmState
  let mut e ← projTerm (mkApp (mkConst (``VmState ++ f)) s)
  for _ in [0:32] do
    unless isProj e do return e
    let s' := e.appArg!
    if s'.isFVar then return e
    let some u ← withTransparency .default (unfoldDefinition? s') | throwError "check_fast_step: the state {s'}"
    e ← projTerm (mkApp e.appFn! (← whnfCore u.headBeta))
  throwError "check_fast_step: the state is not written out"

/-- A proof of `mll = none → s.librariesMissed = #[]`: none is noted, or what the loads of the step
(`Framed.Fine.loads`) say of it. -/
def missedProof (mll s : Expr) : MetaM Expr := do
  let e ← mkAppM ``VmState.librariesMissed #[s]
  let noLibs ← whnfR (← mkAppOptM ``Array.empty #[mkConst ``BitString])
  let m ← stateField `librariesMissed s
  let hn ← mkEq mll (← mkAppOptM ``Option.none #[mkConst ``Nat])
  let ty ← mkArrow hn (← mkEq e noLibs)
  if m.isFVar then
    for d in ← getLCtx do
      if d.type.isArrow && d.type.containsFVar m.fvarId! then
        if ← isDefEq d.type ty then return ← mkExpectedTypeHint d.toExpr ty
    throwError "check_fast_step: the libraries noted"
  let pf ← rflProof e noLibs
  return .lam `h hn pf .default

/-- What a fast step works with. -/
structure StepCtx where
  simp : StepSimp
  /-- The state committed before the step: nothing, or that of a `COMMIT`. -/
  cs : Expr
  /-- The goal's predicate of results (`Keeps P`), and `∀ r, r.state.cstate = cs → Calm r → pred r`. -/
  pred : Expr
  predDead : Expr
  /-- The state before the step (a `VmState.mk` application). -/
  state : Expr
  /-- The terms of the state before that the step may move, not read. -/
  inert : Array Expr
  fields : Array Name
  tag : Name
  /-- The conditions the outcome was taken under, each with its proof. -/
  taken : IO.Ref (Array (Expr × Expr))

/-- The constant `n` applied to all its arguments: every one is known and of the type it must have, and
unifying the types again would unfold the run to compare two states. -/
def applied (n : Name) (args : Array Expr) : MetaM Expr := return mkAppN (mkConst n) args

/-- `pf : b` as a proof of `a`, by `h : a = b`. -/
def mprOf (a b h pf : Expr) : Expr := mkApp4 (mkConst ``Eq.mpr [levelZero]) a b h pf

/-- The goal of the run from the state a step leaves, `s gas` as a term and `s' gas` as the theorem has it,
with any gas, loads and count of signatures: `hok` of `Fine.ok`. -/
def okLeafAt (C : StepCtx) (fuel : Expr) (s s' : Expr → MetaM Expr) (out : IO.Ref (Array MVarId)) : MetaM Expr := do
  let natTy := mkConst ``Nat
  let gTy := mkConst ``GasLimits
  let lcTy ← inferType (← mkAppM ``VmState.loadedCells #[C.state])
  let llTy ← inferType (← mkAppM ``VmState.loadedLibraries #[C.state])
  withLocalDeclsD #[(`gas, fun _ => pure gTy), (`loaded, fun _ => pure lcTy), (`loadedLibraries, fun _ => pure llTy),
      (`chksgn, fun _ => pure natTy), (`fuel, fun _ => pure natTy)] fun xs => do
    let s0 := s
    let s ← s0 xs[0]!
    let hTy ← mkAppM ``LT.lt #[xs[4]!, fuel]
    withLocalDeclD `hfuel hTy fun h => do
      let S := C.state
      let mut args := S.getAppArgs
      -- the fields the step changed, with their simplified forms
      -- (`put args e`: the fields with `e` in the place of the changed one)
      let mut changed : Array ((Array Expr → Expr → Array Expr) × Expr × Expr × Option Expr) := #[]
      for i in [0:C.fields.size] do
        let f := C.fields[i]!
        let setTo (e : Expr) (args : Array Expr) := args.set! i e
        if f == `gas then args := setTo xs[0]! args
        else if f == `loadedCells then args := setTo xs[1]! args
        else if f == `loadedLibraries then args := setTo xs[2]! args
        else if f == `chksgnCounter then args := setTo xs[3]! args
        else if f == `librariesRefused || f == `librariesMissed then pure ()
        else
          let e ← instantiateMVars (← stateField f s)
          if e == args[i]! then continue
          -- the registers one by one: an instruction changes one of them
          let parts : Array (Expr × Option Expr × (Array Expr → Expr → Array Expr)) ←
            if f == `regs && e.isAppOfArity ``Regs.mk 7 && (S.getArg! i).isAppOfArity ``Regs.mk 7 then
              (Array.range 7).mapM fun j => do
                return (← projTerm (e.getArg! j), some ((S.getArg! i).getArg! j), fun (args : Array Expr) (r : Expr) =>
                  args.set! i (mkAppN args[i]!.getAppFn (args[i]!.getAppArgs.set! j r)))
            else pure #[(e, none, fun (args : Array Expr) (r : Expr) => args.set! i r)]
          args := setTo e args
          for (p, _, put) in parts do args := put args p
          for (p, old?, put) in parts do
            if old? == some p || p.isFVar || p.isConst || p.isRawNatLit then continue
            let r ← timed "simp of a new part" (C.simp.runAbstract C.inert p)
            if r.expr != p then changed := changed.push (put, p, r.expr, ← r.proof?.mapM pure)
      let runOf (args : Array Expr) : Expr :=
        (mkApp C.pred (mkApp3 (mkConst ``VmState.runWith) (mkConst ``execInstr) xs[4]! (mkAppN S.getAppFn args))).headBeta
      -- from the last form back to the state as the theorem has it
      let mut steps : Array (Expr × Expr × Expr × Option Expr) := #[]
      let mut cur := args
      for (put, p, p', pf?) in changed do
        let next := put cur p'
        let motive ← withLocalDeclD `x (← inferType p) fun x => mkLambdaFVars #[x] (runOf (put cur x))
        steps := steps.push (runOf cur, runOf next, motive, pf?)
        cur := next
      let goal ← mkFreshExprSyntheticOpaqueMVar (runOf cur) C.tag
      out.modify (·.push goal.mvarId!)
      let mut pf := goal
      for (a, b, motive, pf?) in steps.reverse do
        match pf? with
        | none => pf ← mkExpectedTypeHint pf a
        | some h => pf := mprOf a b (← mkCongrArg motive h) pf
      let want := (mkApp C.pred (mkApp3 (mkConst ``VmState.runWith) (mkConst ``execInstr) xs[4]!
        (← mkAppM ``Framed.onward #[← s' xs[0]!, xs[0]!, xs[1]!, xs[2]!, xs[3]!]))).headBeta
      pf ← mkExpectedTypeHint pf want
      mkLambdaFVars (xs.push h) pf

/-- `okLeafAt` for a state `s` that does not depend on the gas. -/
def okLeaf (C : StepCtx) (fuel s : Expr) (out : IO.Ref (Array MVarId)) : MetaM Expr :=
  okLeafAt C fuel (fun _ => pure s) (fun _ => pure s) out

/-- Whether the condition `c` is about the gas. -/
def aboutGas (c : Expr) : Bool :=
  (c.find? fun x => x.isAppOf ``GasLimits.gasRemaining || x.isAppOf ``cellLoadGas || x.isAppOf ``int64Wrap ||
    x.isAppOf ``VmState.gasExhaustedNow || x.isAppOf ``GasLimits.remaining).isSome

/-- `c` or `¬c` from the hypotheses: as they stand, else by linear arithmetic with the bounds of the
numbers read from bits. -/
def decideCond (c : Expr) : MetaM (Option (Bool × Expr)) := do
  if let some r ← decideByHyps c then return some r
  unless isArith c do return none
  let facts := (← timed "readBitsBounds" (Exec.readBitsBounds c)).map (·.1)
  if let some h ← omegaLinked? (mkNot c) facts then return some (false, h)
  if let some h ← omegaLinked? c facts then return some (true, h)
  return none

/-- The theorem `pf` (its last hypotheses the runs that go on: `∀ …, facts → ∀ g lc ll ck k, k < fuel → pred (run)`)
applied to the goals of those runs, the variables and the facts of each in its context. -/
def withLeaves (C : StepCtx) (fuel pf : Expr) (out : IO.Ref (Array MVarId)) : MetaM Expr := do
  let mut pf := pf
  for _ in [0:16] do
    let .forallE _ hTy _ _ ← whnfR (← inferType pf) | break
    let front ← forallTelescope hTy fun xs _ => return xs.size - 6
    let h ← forallBoundedTelescope hTy (some front) fun xs rest => do
      let some s ← forallTelescope rest fun _ b => return (b.find? (·.isAppOfArity ``Framed.onward 5)).map (·.getArg! 0)
        | throwError "check_fast_step: the theorem"
      mkLambdaFVars xs (← okLeaf C fuel s out)
    pf := mkApp pf h
  return pf

/-- The length `n` of a dictionary's key as the outcome has it, and a proof of `key.size = n`: the bits read from a
slice, as many as the condition of the outcome says it has, or the bits of an index. -/
def keyLength? (C : StepCtx) (key : Expr) : MetaM (Option (Expr × Expr)) := do
  if key.isAppOfArity ``Slice.readBits 2 then
    let want ← mkEq (mkApp2 (mkConst ``Slice.haveBits) (key.getArg! 0) (key.getArg! 1)) (mkConst ``Bool.true)
    for (c, h) in ← C.taken.get do
      if ← withReducible (isDefEq c want) then
        return some (key.getArg! 1, mkApp3 (mkConst ``Slice.readBits_size_of_haveBits) (key.getArg! 0) (key.getArg! 1) h)
    return none
  for d in ← getLCtx do
    let some (_, lhs, rhs) := (← instantiateMVars d.type).eq? | continue
    if lhs.isAppOfArity ``dictKeyBits? 3 && rhs.isAppOfArity ``Option.some 2 && rhs.appArg! == key then
      return some (lhs.getArg! 1, ← mkAppM ``dictKeyBits?_size #[d.toExpr])
  return none

/-- A proof of `Dict.WF root n`: a hypothesis, or that of the empty dictionary. -/
def wfProof? (root n : Expr) : MetaM (Option Expr) := do
  let root' ← whnfR root
  if root'.isAppOfArity ``Option.none 1 then return some (← mkAppM ``Dict.WF.empty #[n])
  for d in ← getLCtx do
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Dict.WF 2 do continue
    if ← withReducible (isDefEq (ty.getArg! 0) root') then
      if ← isDefEq (ty.getArg! 1) n then return some d.toExpr
  return none

/-- The outcome `x` of the write or the lookup of a dictionary known well-formed, by its theorem
(TvmLean/Proofs/Exec/FineDict.lean). -/
def dictOutcome? (C : StepCtx) (fuel R mll x : Expr) (out : IO.Ref (Array MVarId)) : MetaM (Option Expr) := do
  unless x.isAppOfArity ``ExceptT.run 5 do return none
  let run := x.getArg! 3
  let s := x.getArg! 4
  let .const f _ := run.getAppFn | return none
  let at0 : MetaM Expr := return mkAppN (mkConst ``Framed.FineAt.mk) #[C.cs, R, mll, s, ← rflProof (← stateFieldOf `cstate s) C.cs,
    ← rflProof (← stateFieldOf `librariesRefused s) R, ← missedProof mll s, ← rflProof (← stateFieldOf `maxLibraryLoads s) mll,
    ← rflProof (← mkAppM ``Regs.c2 #[← stateFieldOf `regs s]) (mkConst ``Continuation.excQuit)]
  let general := #[C.pred, C.cs, fuel, R, mll, s]
  -- the walk to the first or the last key
  if f == ``DictTail.minMaxTail then
    let root ← whnfR (run.getArg! 0)
    unless root.isAppOfArity ``Option.some 2 do return none
    let n := run.getArg! 1
    let some hwf ← wfProof? root n | throwError "check_fast_step: the dictionary not known well-formed"
    let a ← stateField `stack s
    let remove := (run.getArg! 4).isConstOf ``Bool.true
    if remove then sayDead C.pred (mkApp (mkConst ``Excno.toInt) (mkConst ``Excno.cellOv))
    if (run.getArg! 5).isConstOf ``Bool.true then sayDead C.pred (mkApp (mkConst ``Excno.toInt) (mkConst ``Excno.dictErr))
    let thm := if remove then ``Framed.Fine.remMinMax else ``Framed.Fine.minMax
    return some (← withLeaves C fuel (mkAppN (mkConst thm) (general ++ #[root.appArg!, n, run.getArg! 2, run.getArg! 3, run.getArg! 5,
      run.getArg! 6, a, ← at0, hwf, ← rflProof (← stateFieldOf `stack s) a])) out)
  let (thm, set, get) ← match f with
    | ``Dict.setRun => pure (``Framed.Fine.setRun, true, false)
    | ``Dict.setRunSet => pure (``Framed.Fine.setRunSet, true, false)
    | ``Dict.delRun => pure (``Framed.Fine.delRun, false, false)
    | ``Dict.getRun =>
      match (← whnfR (run.getArg! 2)).constName? with
      | some ``Bool.true => pure (``Framed.Fine.getRunRef, false, true)
      | some ``Bool.false => pure (``Framed.Fine.getRun, false, true)
      | _ => return none
    | _ => return none
  let root := run.getArg! 0
  let key := run.getArg! 1
  let h0 ← at0
  let a ← stateField `stack s
  let hs ← rflProof (← stateFieldOf `stack s) a
  let rk ← C.simp.runAbstract C.inert key
  let hkey ← rk.getProof
  if get then
    if thm == ``Framed.Fine.getRunRef then sayDead C.pred (mkApp (mkConst ``Excno.toInt) (mkConst ``Excno.dictErr))
    return some (← withLeaves C fuel (mkAppN (mkConst thm) (general ++ #[root, key, rk.expr, a, h0, hkey, hs])) out)
  -- (the only exception of a write on a well-formed dictionary: `Dict.setRes_codes`, `Dict.delRes_codes`)
  sayDead C.pred (mkApp (mkConst ``Excno.toInt) (mkConst ``Excno.cellOv))
  let some (n, hk) ← keyLength? C key | throwError "check_fast_step: the length of the key {key}"
  let n' ← match ← getNatValue? (← whnf n) with
    | some v => pure (mkNatLit v)
    | none => pure n
  let some hwf ← wfProof? root n' | throwError "check_fast_step: the dictionary not known well-formed"
  let hk ← mkExpectedTypeHint hk (← mkEq (← mkAppM ``Array.size #[key]) n')
  let root' ← whnfR root
  let rv := if root'.isAppOfArity ``Option.none 1 then mkConst ``Value.null
    else if root'.isAppOfArity ``Option.some 2 then mkApp (mkConst ``Value.cell) root'.appArg!
    else mkApp (mkConst ``Framed.rootValue) root
  let hrv ← rflProof (mkApp (mkConst ``Framed.rootValue) root) rv
  let pf ← if set then do
      let vb := run.getArg! 2
      if f == ``Dict.setRun then do
        let mode := run.getArg! 3
        let hm ← mkDecideProof (mkNot (← mkEq mode (mkConst ``DictSetMode.set)))
        pure (mkAppN (mkConst thm) (general ++ #[root, key, rk.expr, vb, mode, n', a, rv, h0, hm, hwf, hk, hkey, hs, hrv]))
      else pure (mkAppN (mkConst thm) (general ++ #[root, key, rk.expr, vb, n', a, h0, hwf, hk, hkey, hs]))
    else pure (mkAppN (mkConst thm) (general ++ #[root, key, rk.expr, n', a, rv, h0, hwf, hk, hkey, hs, hrv]))
  return some (← withLeaves C fuel pf out)
where
  stateFieldOf (n : Name) (s : Expr) : MetaM Expr := return mkApp (mkConst (``VmState ++ n)) s

/-- `x`, a `match` on a value of the inductive type `T` (one argument, or an exception and one): the argument, the
value, and `x` as a function of it. -/
def matchOn? (T : Name) (x : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let some m ← matchMatcherApp? x | return none
  unless m.discrs.size == 1 && m.remaining.isEmpty do return none
  let o := m.discrs[0]!
  let ty ← whnfR (← inferType o)
  unless ty.isAppOf T do return none
  let f ← withLocalDeclD `o ty fun y => mkLambdaFVars #[y] { m with discrs := #[y] }.toExpr
  return some (ty.appArg!, o, f)

/-- The rest after the sender of an internal message whose header is known. -/
theorem IntHeader.rest_eq {msg : Cell} {info : Tx.IntMsgInfo} {gv : Nat} {rest : Slice} (h : Tx.IntHeader msg info)
    (hs : Slice.skipMessageAddr ⟨msg, 4, 0⟩ gv = .ok rest) : rest = ⟨msg, 4 + info.src.size, 0⟩ := by
  rcases h.read.2.2.2 gv with h | h
  · rw [h] at hs; cases hs; rfl
  · rw [h] at hs; cases hs

/-- The slice pushed for it (`IntHeader.prefix_src`). -/
theorem IntHeader.prefix_src {msg : Cell} {info : Tx.IntMsgInfo} (h : Tx.IntHeader msg info) :
    Slice.prefixCell ⟨msg, 4, 0⟩ ⟨msg, 4 + info.src.size, 0⟩ = Cell.mkOrdinary info.src #[] := Tx.IntHeader.prefix_src h

/-- Of a slice `⟨msg, 4, 0⟩` of a message cell whose internal header the run knows (`Tx.IntHeader msg info`), after its flags:
the hypothesis, `msg` and `info`. -/
def headerOf? (sl : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let sl ← whnf sl
  unless sl.isAppOfArity ``Slice.mk 3 do return none
  let c ← whnfR (sl.getArg! 0)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Tx.IntHeader 2 && ty.getArg! 0 == c then
      let p ← whnf (sl.getArg! 1)
      return if p.nat? == some 4 || p.rawNatLit? == some 4 then some (d.toExpr, ty.getArg! 0, ty.getArg! 1) else none
  return none

/-- A proof of `Fine pred fuel R mll x` for the outcome `x`; the goals of the runs that go on in `out`. -/
def fineProof (C : StepCtx) (fuel R mll : Expr) (out : IO.Ref (Array MVarId)) :
    (depth : Nat) → Expr → MetaM Expr
  | 0, _ => throwError "check_fast_step: an outcome too deep"
  | depth + 1, x => do
    let x := (← instantiateMVars x).consumeMData.headBeta
    let fineOf (y : Expr) : MetaM Expr := applied ``Framed.Fine #[C.pred, C.cs, fuel, R, mll, y]
    if x.isLet then return ← fineProof C fuel R mll out depth (x.letBody!.instantiate1 x.letValue!)
    -- a global variable set (`SETGLOB`): the entries of `c7` written out
    if let some (y, h) ← setGlobOutcome? x then
      let pf ← fineProof C fuel R mll out depth y
      let motive ← withLocalDeclD `x (← inferType x) fun z => do mkLambdaFVars #[z] (← fineOf z)
      return mprOf (← fineOf x) (← fineOf y) (← mkCongrArg motive h) pf
    -- a load of a cell: with any gas and loaded cells after it
    if let some l := x.find? fun e => e.isAppOfArity ``VmState.registerCellLoad 2 && !e.hasLooseBVars then
      let f := Expr.lam `s (mkConst ``VmState) (← kabstract x l) .default
      let s := l.getArg! 0
      let lcTy ← inferType (← mkAppM ``VmState.loadedCells #[s])
      let h ← withLocalDeclD `gas (mkConst ``GasLimits) fun g => withLocalDeclD `loaded lcTy fun lc => do
        let mut fs := #[]
        for n in C.fields do
          fs := fs.push (← if n == `gas then pure g else if n == `loadedCells then pure lc else stateField n s)
        let s' := mkAppN C.state.getAppFn fs
        mkLambdaFVars #[g, lc] (← fineProof C fuel R mll out depth (mkApp f s').headBeta)
      return ← applied ``Framed.Fine.load #[C.pred, C.cs, fuel, R, mll, s, l.getArg! 1, f, h]
    -- a signature check counted: with any gas and counters
    if let some l := x.find? fun e => e.isAppOfArity ``VmState.registerChkSgnCall 1 && !e.hasLooseBVars then
      let f := Expr.lam `s (mkConst ``VmState) (← kabstract x l) .default
      let s := l.appArg!
      let h ← withLocalDeclsD #[(`gas, fun _ => pure (mkConst ``GasLimits)), (`chksgn, fun _ => pure (mkConst ``Nat)),
          (`freeGas, fun _ => pure (mkConst ``Int))] fun xs => do
        let mut fs := #[]
        for n in C.fields do
          fs := fs.push (← match n with
            | `gas => pure xs[0]!
            | `chksgnCounter => pure xs[1]!
            | `freeGasConsumed => pure xs[2]!
            | _ => stateField n s)
        mkLambdaFVars xs (← fineProof C fuel R mll out depth (mkApp f (mkAppN C.state.getAppFn fs)).headBeta)
      return ← applied ``Framed.Fine.chkSgn #[C.pred, C.cs, fuel, R, mll, s, f, h]
    -- the loads of cells of the code
    if let some l := x.find? fun e => e.isAppOfArity ``Havoc.loads 2 && !e.hasLooseBVars then
      let s := l.getArg! 1
      let resTy ← inferType l
      let f := Expr.lam `r resTy (← kabstract x l) .default
      let hs ← rflProof (← mkAppM ``VmState.maxLibraryLoads #[s]) mll
      let hm ← rflProof (← mkAppM ``VmState.librariesMissed #[s]) (← stateField `librariesMissed s)
      let lcTy ← inferType (← mkAppM ``VmState.loadedCells #[s])
      let llTy ← inferType (← mkAppM ``VmState.loadedLibraries #[s])
      let lmTy ← inferType (← mkAppM ``VmState.librariesMissed #[s])
      let branch (res : Expr) : MetaM Expr :=
        withLocalDeclsD #[(`gas, fun _ => pure (mkConst ``GasLimits)), (`loaded, fun _ => pure lcTy),
          (`loadedLibraries, fun _ => pure llTy), (`missed, fun _ => pure lmTy)] fun xs => do
        let noLibs ← whnfR (← mkAppOptM ``Array.empty #[mkConst ``BitString])
        let hTy ← mkArrow (← mkEq mll (← mkAppOptM ``Option.none #[mkConst ``Nat])) (← mkEq xs[3]! noLibs)
        withLocalDeclD `hmissed hTy fun h => do
          let mut fs := #[]
          for n in C.fields do
            fs := fs.push (← match n with
              | `gas => pure xs[0]!
              | `loadedCells => pure xs[1]!
              | `loadedLibraries => pure xs[2]!
              | `librariesMissed => pure xs[3]!
              | _ => stateField n s)
          let s' := mkAppN C.state.getAppFn fs
          let y := (mkApp f (← mkAppM ``Prod.mk #[res, s'])).headBeta
          mkLambdaFVars (xs.push h) (← fineProof C fuel R mll out depth y)
      let ok ← branch (← mkAppOptM ``Except.ok #[mkConst ``Excno, none, mkConst ``Unit.unit])
      let err ← branch (← mkAppOptM ``Except.error #[none, mkConst ``Unit, mkConst ``Excno.outOfGas])
      return ← applied ``Framed.Fine.loads #[C.pred, C.cs, fuel, R, mll, l.getArg! 0, s, f, hs, hm, ok, err]
    if x.isAppOfArity ``ite 5 then
      let c := x.getArg! 1
      let a := x.getArg! 3
      let b := x.getArg! 4
      let itePos (hc pf : Expr) : MetaM Expr :=
        applied ``Framed.Fine.ite_pos #[C.pred, C.cs, fuel, R, mll, c, x.getArg! 2, a, b, hc, pf]
      let iteNeg (hc pf : Expr) : MetaM Expr :=
        applied ``Framed.Fine.ite_neg #[C.pred, C.cs, fuel, R, mll, c, x.getArg! 2, a, b, hc, pf]
      let r ← timed "simp of a condition" (C.simp.runAbstract C.inert c)
      let c' := r.expr
      let hc ← r.getProof
      let took (h : Expr) : MetaM Unit := do
        if c.isEq then C.taken.modify (·.push (c, h))
      if c'.isConstOf ``True then
        let h ← mkOfEqTrue hc
        took h
        return ← itePos h (← fineProof C fuel R mll out depth a)
      if c'.isConstOf ``False then
        return ← iteNeg (← mkOfEqFalse hc) (← fineProof C fuel R mll out depth b)
      let gas := aboutGas c'
      unless gas do
        if let some (v, h) ← timed "decideCond" (decideCond c') then
          if v then
            let h ← mkEqMPR hc h
            took h
            return ← itePos h (← fineProof C fuel R mll out depth a)
          let hn ← mkAppM ``Eq.mpr #[← mkCongrArg (mkConst ``Not) hc, h]
          return ← iteNeg (hn) (← fineProof C fuel R mll out depth b)
      let side (p : Expr) (y : Expr) (pos : Bool) : MetaM Expr := withLocalDeclD `h p fun h => do
        let mark := (← out.get).size
        let before ← C.taken.get
        if pos && !gas then took (← mkEqMPR hc h)
        let pf ← fineProof C fuel R mll out depth y
        C.taken.set before
        -- a condition about the gas is no hypothesis of the run
        if gas then
          let gs ← out.get
          out.set (gs.extract 0 mark)
          for g in gs.extract mark gs.size do out.modify (·.push g)
        mkLambdaFVars #[h] pf
      let pa ← side c' a true
      let pb ← side (mkNot c') b false
      return ← applied ``Framed.Fine.ite #[C.pred, C.cs, fuel, R, mll, c, c', x.getArg! 2, a, b, hc, pa, pb]
    if x.isAppOfArity ``Prod.mk 4 then
      let res ← whnfR (x.getArg! 2)
      let s := x.getArg! 3
      let com ← rflProof (← mkAppM ``VmState.cstate #[s]) C.cs
      let refused ← rflProof (← mkAppM ``VmState.librariesRefused #[s]) R
      let missed ← missedProof mll s
      if res.isAppOfArity ``Except.error 3 then
        let e := res.appArg!
        let twoTy ← mkAppM ``LE.le #[toExpr (2 : Int), ← mkAppM ``Excno.toInt #[e]]
        -- (an exception the run does not know, of an update of a dictionary: by what is known of its number)
        let known? ← if e.isFVar then (← getLCtx).findDeclM? fun d => do
            return if (← instantiateMVars d.type) == twoTy then some d.toExpr else none
          else pure none
        let two ← match known? with
          | some h => pure h
          | none => Exec.decideProof twoTy
        let c2 ← rflProof (← mkAppM ``Regs.c2 #[← mkAppM ``VmState.regs #[s]]) (mkConst ``Continuation.excQuit)
        sayDead C.pred (mkApp (mkConst ``Excno.toInt) e)
        return ← applied ``Framed.Fine.error #[C.pred, C.cs, fuel, R, mll, e, s, com, refused, missed, two, c2]
      unless res.isAppOfArity ``Except.ok 3 do throwError "check_fast_step: the result {res}"
      let h ← okLeaf C fuel s out
      return ← applied ``Framed.Fine.ok #[C.pred, C.cs, fuel, R, mll, res.appArg!, s, com, refused, missed, h]
    -- an exception thrown to the handler
    if x.isAppOfArity ``ExceptT.run 5 && (x.getArg! 3).isAppOfArity ``VM.throwToHandler 1 then
      let s := x.getArg! 4
      let raise := (x.getArg! 3).appArg!
      if let .lam _ _ b _ := raise then
        if b.isAppOfArity ``VmState.throwException 2 && !(b.appArg!).hasLooseBVars then
          let e := b.appArg!
          let two ← mkAppM ``LE.le #[toExpr (2 : Int), e]
          let h? ← match ← numeralProp? two with
            | some true => pure (some (← mkDecideProof two))
            | some false => pure none
            | none => omegaLinked? two
          if let some h := h? then
            let com ← rflProof (← mkAppM ``VmState.cstate #[s]) C.cs
            let refused ← rflProof (← mkAppM ``VmState.librariesRefused #[s]) R
            let missed ← missedProof mll s
            let c2 ← rflProof (← mkAppM ``Regs.c2 #[← mkAppM ``VmState.regs #[s]]) (mkConst ``Continuation.excQuit)
            sayDead C.pred e
            return ← applied ``Framed.Fine.throwToHandler #[C.pred, C.cs, fuel, R, mll, e, s, C.predDead, com, refused,
              missed, h, c2]
    -- a dictionary known well-formed written or read
    if let some pf ← dictOutcome? C fuel R mll x out then return pf
    -- a `match` on an optional value the run does not know: split
    if let some (α, o, f) ← matchOn? ``Option x then
      if o.isAppOfArity ``Slice.stdAddr 2 then
        let sl := o.getArg! 0
        let gv ← projTerm (o.getArg! 1)
        let read := mkApp2 (mkConst ``Slice.stdAddr) sl gv
        let branch (v : Expr) : MetaM Expr := do fineProof C fuel R mll out depth (← whnfCore (mkApp f v).headBeta)
        let none' ← mkAppOptM ``Option.none #[α]
        let hn ← withLocalDeclD `haddr (← mkEq read none') fun h => do mkLambdaFVars #[h] (← branch none')
        let hs ← withLocalDeclsD #[(`wc, fun _ => pure (mkConst ``Int)), (`account, fun _ => pure (mkConst ``Nat))] fun xs => do
          let v ← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[xs[0]!, xs[1]!]]
          withLocalDeclD `haddr (← mkEq read v) fun h => do
            withLocalDeclD `haccount (← mkAppM ``LT.lt #[xs[1]!, mkNatLit (2 ^ 256)]) fun h' => do
              mkLambdaFVars (xs ++ #[h, h']) (← branch v)
        return ← applied ``Framed.Fine.stdAddr #[C.pred, C.cs, fuel, R, mll, sl, gv, f, hn, hs]
      let r ← C.simp.runAbstract C.inert o
      unless r.expr.isAppOf ``Option.none || r.expr.isAppOf ``Option.some do
        let side (v : Expr) (xs : Array Expr) : MetaM Expr := do
          withLocalDeclD `ho (← mkEq r.expr v) fun h => do
            mkLambdaFVars (xs.push h) (← fineProof C fuel R mll out depth (← whnfCore (mkApp f v).headBeta))
        let hn ← side (← mkAppOptM ``Option.none #[α]) #[]
        let hs ← withLocalDeclD `key α fun a => do side (← mkAppM ``Option.some #[a]) #[a]
        return ← applied ``Framed.Fine.option #[C.pred, C.cs, fuel, R, mll, α, o, r.expr, f, ← r.getProof, hn, hs]
    -- a `match` on the rest of a slice after the address read (`LDMSGADDR`): computed, or split
    if let some (α, o, f) ← matchOn? ``Except x then
      if o.isAppOfArity ``Slice.skipMessageAddr 2 then
        let o' := mkApp2 (mkConst ``Slice.skipMessageAddr) (o.getArg! 0) (← projTerm (o.getArg! 1))
        let r ← C.simp.runAbstract C.inert o'
        let branch (v : Expr) : MetaM Expr := do fineProof C fuel R mll out depth (← whnfCore (mkApp f v).headBeta)
        if r.expr.isAppOf ``Except.ok || r.expr.isAppOf ``Except.error then
          let pf ← branch r.expr
          let motive ← withLocalDeclD `o (← inferType o) fun y => do mkLambdaFVars #[y] (← fineOf (mkApp f y).headBeta)
          return ← mkExpectedTypeHint (mprOf (← fineOf (mkApp f o').headBeta) (← fineOf (mkApp f r.expr).headBeta)
            (← mkCongrArg motive (← r.getProof)) pf) (← fineOf x)
        let side (v : Expr) (xs : Array Expr) : MetaM Expr := do
          withLocalDeclD `hskip (← mkEq r.expr v) fun h => do mkLambdaFVars (xs.push h) (← branch v)
        let he ← withLocalDeclD `e (mkConst ``Excno) fun e => do
          side (← mkAppOptM ``Except.error #[mkConst ``Excno, α, e]) #[e]
        let hs ← withLocalDeclD `rest α fun a => do
          let ok ← mkAppOptM ``Except.ok #[mkConst ``Excno, α, a]
          -- the sender in the message cell: the bits of `info.src`, not some address there
          if let some (h, msg, info) ← (if C.pred.isAppOf ``MapsTo then pure none else headerOf? (o.getArg! 0)) then
            withLocalDeclD `hskip (← mkEq r.expr ok) fun hskip => do
              let hskip' ← mkEqTrans (← r.getProof) hskip
              let src ← projTerm (mkApp (mkConst ``Tx.IntMsgInfo.src) info)
              let there := mkApp3 (mkConst ``Slice.mk) msg (← mkAppM ``HAdd.hAdd #[mkNatLit 4, ← mkAppM ``Array.size #[src]]) (mkNatLit 0)
              let hrest ← mkExpectedTypeHint (← mkAppM ``IntHeader.rest_eq #[h, hskip']) (← mkEq a there)
              let y ← whnfCore (mkApp f (← mkAppOptM ``Except.ok #[mkConst ``Excno, α, there])).headBeta
              -- the slice pushed
              let cellTy := mkConst ``Cell
              let (y', hy) ← match y.find? fun e => e.isAppOfArity ``Slice.prefixCell 2 && !e.hasLooseBVars with
                | some p => do
                  let q ← mkAppM ``Cell.mkOrdinary #[src, ← mkArrayLit cellTy []]
                  let hp ← mkExpectedTypeHint (← mkAppM ``IntHeader.prefix_src #[h]) (← mkEq p q)
                  let g := Expr.lam `p cellTy (← kabstract y p) .default
                  pure ((mkApp g q).headBeta, some (g, hp))
                | none => pure (y, none)
              let pf ← fineProof C fuel R mll out depth y'
              let pf ← match hy with
                | some (g, hp) => do
                  let motive := Expr.lam `p cellTy (← fineOf (mkApp g (.bvar 0)).headBeta) .default
                  pure (mprOf (← fineOf y) (← fineOf y') (← mkCongrArg motive hp) pf)
                | none => pure pf
              let motive ← withLocalDeclD `a α fun b => do mkLambdaFVars #[b] (← fineOf (mkApp f (← mkAppOptM ``Except.ok #[mkConst ``Excno, α, b])).headBeta)
              let pf := mprOf (← fineOf (mkApp f ok).headBeta) (← fineOf (mkApp f (← mkAppOptM ``Except.ok #[mkConst ``Excno, α, there])).headBeta)
                (← mkCongrArg motive hrest) pf
              mkLambdaFVars #[a, hskip] pf
          else side ok #[a]
        return ← applied ``Framed.Fine.except #[C.pred, C.cs, fuel, R, mll, α, o, r.expr, f, ← r.getProof, he, hs]
    -- anything else: computed by the lemmas of the steps (a call, a jump, a `match`)
    let r ← timed "simp of an outcome" (C.simp.runAbstract C.inert x)
    if r.expr == x then throwError "check_fast_step: the outcome {x}"
    let pf ← fineProof C fuel R mll out depth r.expr
    match r.proof? with
    | none => mkExpectedTypeHint pf (← fineOf x)
    | some h =>
      let motive ← withLocalDeclD `x (← inferType x) fun y => do mkLambdaFVars #[y] (← fineOf y)
      return mprOf (← fineOf x) (← fineOf r.expr) (← mkCongrArg motive h) pf

/-- The simplifier for the hints `args`: that of `check_step_simp`, its macro expanded to the `simp` it
is. A hint that is a hypothesis of the goal (the bound of the global version) is left to the
discharger: the simplifier is kept for other goals. -/
def stepSimp (args : Array Syntax) : TacticM StepSimp := do
  let isLocal (a : Syntax) : TacticM Bool := do
    let some id := a.find? (·.isIdent) | return false
    return ((← getLCtx).findFromUserName? id.getId).isSome
  let mut hints : Array Syntax := #[]
  for a in args do
    if a.isAtom then continue
    unless ← isLocal a do hints := hints.push a
  let key := toString hints
  if let some s := (← stepSimps.get)[key]? then
    if ← s.needs.still then return s
  let hs : Syntax.TSepArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase,
    `Lean.Parser.Tactic.simpLemma] "," := .ofElems (hints.map (⟨·⟩))
  let mut stx : Syntax := (← `(tactic| check_step_simp [$hs,*])).raw
  for _ in [0:16] do
    if (stx.find? (·.isOfKind ``Lean.Parser.Tactic.simp)).isSome then break
    let some stx' ← liftMacroM (Macro.expandMacro? stx) | throwError "check_fast_step: check_step_simp"
    stx := stx'
  let some simpStx := stx.find? (·.isOfKind ``Lean.Parser.Tactic.simp) | throwError "check_fast_step: no simp"
  let r ← mkSimpContext simpStx (eraseLocal := false)
  let mut proofs : Array Expr := #[]
  for ts in r.ctx.simpTheorems do
    for th in ts.pre.values ++ ts.post.values do proofs := proofs.push th.proof
  let needs ← madeLemmas proofs
  -- (a read of a slice once in a step: TvmLean/Proofs/Check/ReadOnce.lean)
  let once ← ({} : Simprocs).add ``readOnce (post := false)
  let s : StepSimp := { ctx := r.ctx, procs := r.simprocs.push once, needs }
  stepSimps.modify (·.insert key s)
  return s

/-- Whether `v` is a constructor of `Value`. -/
def isValueCtor (v : Expr) : MetaM Bool := do
  let .const n _ := v.getAppFn | return false
  let some (.ctorInfo c) := (← getEnv).find? n | return false
  return c.induct == ``Value

/-- The outcomes of instructions on stacks without a specification, once computed: theorems over any state
and any arguments of the entries (`derivedSpec`), by their statement's left side. -/
initialize derivedSpecs : IO.Ref (Std.HashMap Expr (Expr × Expr × MadeLemmas)) ← IO.mkRef {}

theorem run_bind_error {α β : Type} {m : ExceptT Excno (StateM VmState) α} {f : α → ExceptT Excno (StateM VmState) β}
    {s s' : VmState} {e : Excno} (h : ExceptT.run m s = (.error e, s')) : ExceptT.run (m >>= f) s = (.error e, s') := by
  have hb : ExceptT.run (m >>= f) s = ExceptT.bindCont f (ExceptT.run m s).1 (ExceptT.run m s).2 := rfl
  rw [hb, h]; rfl

theorem run_bind_ok {α β : Type} {m : ExceptT Excno (StateM VmState) α} {f : α → ExceptT Excno (StateM VmState) β}
    {s s' : VmState} {a : α} {r : Except Excno β × VmState} (h : ExceptT.run m s = (.ok a, s'))
    (h' : ExceptT.run (f a) s' = r) : ExceptT.run (m >>= f) s = r := by
  have hb : ExceptT.run (m >>= f) s = ExceptT.bindCont f (ExceptT.run m s).1 (ExceptT.run m s).2 := rfl
  rw [hb, h, ← h']; rfl

/-- The outcome `(.ok a, s')` or `(.error e, s')` of the program `m` from the state `s` (written out), with the proof, if
it has one that does not depend on the values: its operations one after another by the lemmas of the steps, what
follows an operation looked at only once its outcome is known. -/
def runProgram (simps : StepSimp) (α m s : Expr) : (depth : Nat) → MetaM (Option (Expr × Expr))
  | 0 => return none
  | depth + 1 => do
    let m ← whnfCore m
    -- `ExceptT.run m s`, as the lemmas of the steps have it
    let runOf (m : Expr) : Expr := mkApp5 (mkConst ``ExceptT.run [0, 0]) (mkConst ``Excno)
      (mkApp (mkConst ``StateM [0]) (mkConst ``VmState)) α m s
    if m.isAppOfArity ``Bind.bind 6 then
      let f := m.appArg!
      let some (r, h) ← runProgram simps (m.getArg! 2) (m.getArg! 4) s depth | return none
      let res := r.getArg! 2
      let s' := r.getArg! 3
      if res.isAppOfArity ``Except.ok 3 then
        let some (r', h') ← runProgram simps α (mkApp f res.appArg!).headBeta s' depth | return none
        return some (r', ← mkAppOptM ``run_bind_ok #[none, none, m.getArg! 4, f, s, s', res.appArg!, r', h, h'])
      let h ← mkAppOptM ``run_bind_error #[none, none, m.getArg! 4, f, s, s', res.appArg!, h]
      let some (_, _, rhs) := (← instantiateMVars (← inferType h)).eq? | return none
      return some (rhs, h)
    if m.isAppOfArity ``ite 5 then
      let c ← simps.run (m.getArg! 1)
      let lem ← if c.expr.isConstOf ``True then mkAppOptM ``if_pos #[none, m.getArg! 2, ← mkOfEqTrue (← c.getProof), none, m.getArg! 3, m.getArg! 4]
        else if c.expr.isConstOf ``False then mkAppOptM ``if_neg #[none, m.getArg! 2, ← mkOfEqFalse (← c.getProof), none, m.getArg! 3, m.getArg! 4]
        else return none
      let some (r, h) ← runProgram simps α (if c.expr.isConstOf ``True then m.getArg! 3 else m.getArg! 4) s depth | return none
      let motive ← withLocalDeclD `m (← inferType m) fun x => mkLambdaFVars #[x] (runOf x)
      return some (r, ← mkEqTrans (← mkCongrArg motive lem) h)
    let e := runOf m
    let r ← simps.run e
    let some (x, h) ← ends r.expr (← r.getProof) 8
      | if check.debug.get (← getOptions) then progressLine s!"  the program goes on with {r.expr.isMData} {r.expr.getAppFn.constName?} {r.expr.getAppNumArgs} {← Check.ends m!"{← ppExpr r.expr}"}"
        return none
    return some (x, ← mkExpectedTypeHint h (← mkEq e x))
where
  /-- The outcome `x`, `h : _ = x`, as one pair: the conditions left in it decided. -/
  ends (x h : Expr) : (depth : Nat) → MetaM (Option (Expr × Expr))
    | 0 => return none
    | depth + 1 => do
      let x := (← instantiateMVars x).consumeMData
      if x.isAppOfArity ``ite 5 then
        let c := x.getArg! 1
        if let some p ← dischargeProp? c then
          return ← ends (x.getArg! 3) (← mkEqTrans h (← mkAppOptM ``if_pos #[c, x.getArg! 2, p, none, x.getArg! 3, x.getArg! 4])) depth
        if let some p ← dischargeProp? (mkNot c) then
          return ← ends (x.getArg! 4) (← mkEqTrans h (← mkAppOptM ``if_neg #[c, x.getArg! 2, p, none, x.getArg! 3, x.getArg! 4])) depth
        return none
      unless x.isAppOfArity ``Prod.mk 4 do return none
      let res ← whnfR (x.getArg! 2)
      unless res.isAppOfArity ``Except.ok 3 || res.isAppOfArity ``Except.error 3 do return none
      return some (mkAppN x.getAppFn (x.getAppArgs.set! 2 res), h)

/-- The outcome of the run `lhs` (`ExceptT.run (execInstr i) S`), if it is an exception whatever the values are. -/
def refusal? (simps : StepSimp) (lhs : Expr) : MetaM (Option (Expr × Expr)) := do
  let args := lhs.getAppArgs
  unless args.size == 5 do return none
  let some (e, first) ← dispatched? lhs | return none
  let m := e.getArg! 3
  let some (r, h) ← runProgram simps args[2]! m args[4]! 64 | return none
  unless (r.getArg! 2).isAppOfArity ``Except.error 3 do return none
  let pf ← mkEqTrans first (← mkExpectedTypeHint h (← mkEq e r))
  return some (r, ← mkExpectedTypeHint pf (← mkEq lhs r))

/-- The runs (`derivedSpec`: any state, any arguments of the entries) that are not an exception for the types of the
entries: not simplified again. -/
initialize notRefused : IO.Ref (Std.HashSet Expr) ← IO.mkRef {}

/-- The outcome of the instruction `i` from the state `S` by its handler, when it is an exception: an
instruction on a stack no specification is about, as an integer where it takes a slice. It is
computed by the lemmas of the steps once, for the kinds of the six entries on top of any stack and
any state, as a theorem (`derivedSpecs`) that every other path with such entries uses. `run i S'` is
`ExceptT.run (execInstr i) S'`. -/
def derivedSpec (simps : StepSimp) (run : Expr → Expr) (S : Expr) : MetaM (Option Simp.Result) := do
  let stack := S.getArg! 0
  -- the entries on top, taken apart: the constructor applied and its argument
  let mut wraps : Array ((Expr → Expr) × Option Expr) := #[]
  let mut stk := stack
  for _ in [0:6] do
    unless stk.isAppOfArity ``Array.push 3 do break
    let v ← whnfR stk.appArg!
    -- (a constant, a small number of the code: as they are)
    let w ← if v.isConst || (v.isAppOfArity ``Value.int 1 && !v.hasFVar && !v.hasMVar) then pure ((fun _ : Expr => v), none)
      else if v.isAppOfArity ``Value.int 1 then
        let iv ← whnfR v.appArg!
        if iv.isConst then pure ((fun _ : Expr => mkApp v.appFn! iv), none)
        else if iv.isAppOfArity ``IntVal.num 1 then
          pure ((fun x : Expr => mkApp v.appFn! (mkApp iv.appFn! x)), some iv.appArg!)
        else pure ((fun x : Expr => mkApp v.appFn! x), some iv)
      else if v.getAppNumArgs == 1 && (← isValueCtor v) then pure ((fun x : Expr => mkApp v.appFn! x), some v.appArg!)
      else pure ((fun x : Expr => x), some v)
    wraps := wraps.push w
    stk := stk.appFn!.appArg!
  if wraps.isEmpty then return none
  let args := wraps.filterMap (·.2)
  let stackTy ← inferType stack
  let decls := #[(`st, fun (_ : Array Expr) => pure (mkConst ``VmState)), (`s, fun _ => pure stackTy)] ++
    (← args.mapM fun a => do
      let ty ← inferType a
      return (`x, fun (_ : Array Expr) => pure ty))
  withLocalDeclsD decls fun xs => do
    let mut X := xs[1]!
    let mut k := args.size
    for (w, a?) in wraps.reverse do
      if a?.isSome then k := k - 1
      X := mkApp3 stack.appFn!.appFn!.getAppFn stack.appFn!.appFn!.appArg! X (w (xs[2 + k]?.getD X))
    let fields := getStructureFields (← getEnv) ``VmState
    let S' := mkAppN S.getAppFn (#[X] ++ (fields.extract 1 fields.size).map fun f => mkApp (mkConst (``VmState ++ f)) xs[0]!)
    let lhs := run S'
    let key ← mkLambdaFVars xs lhs
    let actual := #[S, stk] ++ args
    let use (rhs lem : Expr) : MetaM (Option Simp.Result) := do
      let pf ← mkExpectedTypeHint (mkAppN lem actual) (← mkEq (run S) (rhs.beta actual))
      return some { expr := rhs.beta actual, proof? := some pf }
    if let some (rhs, lem, made) := (← derivedSpecs.get)[key]? then
      if ← made.still then return ← use rhs lem
    if (← notRefused.get).contains key then return none
    if let some (rhs, pf) ← timed "refusal" (refusal? simps lhs) then
      let lem := mkConst (← withOptions (Elab.async.set · true) do
        mkAuxLemma [] (← mkForallFVars xs (← mkEq lhs rhs)) (← mkLambdaFVars xs pf))
      let rhs ← mkLambdaFVars xs rhs
      let made ← madeLemmas #[lem]
      derivedSpecs.modify (·.insert key (rhs, lem, made))
      return ← use rhs lem
    notRefused.modify (·.insert key)
    return none

/-- The cases of the value `v` (of `Value` or `IntVal`) in the goal, with the equation of each. -/
def valueCases (g : MVarId) (v : Expr) : MetaM (List MVarId) := g.withContext do
  if v.isFVar then
    return ((← g.cases v.fvarId!).map (·.mvarId)).toList
  let (fvs, g) ← g.generalize #[{ expr := v, xName? := `v, hName? := `hv }]
  return ((← g.cases fvs[0]!).map (·.mvarId)).toList

/-- `Framed.Ends (PaysIf A) cs S` for the state `S` of a run at the continuation `cc` (`hcc : S.cc = cc`): it is not in front of an
`ACCEPT` or a `SETGASLIMIT`. `none` if it is. -/
def paysEnds? (A cs S cc hcc : Expr) : MetaM (Option Expr) := do
  let no ← if cc.isAppOfArity ``Continuation.ordinary 4 then do
      let code := cc.getArg! 0
      unless Exec.isClosed code do throwError "check_fast_step: the code is not known"
      if (← codeValue code).bitsRemaining == 0 then
        pure (mkAppN (mkConst ``notAt_end) #[S, code, cc.getArg! 1, cc.getArg! 2, cc.getArg! 3, hcc, (← endFacts code).bits])
      else
        let facts ← codeFacts code
        let pays := mkApp (mkConst ``Instr.paysGas) facts.instr
        if (← whnfR (← whnf pays)).isConstOf ``Bool.true then return none
        pure (mkAppN (mkConst ``notAt_instr) #[S, code, facts.rest, cc.getArg! 1, cc.getArg! 2, cc.getArg! 3, facts.instr, hcc, facts.dec,
          ← rflProof pays (mkConst ``Bool.false)])
    else mkAppOptM ``notAt_other #[S, cc, hcc, ← rflProof (mkApp (mkConst ``Continuation.isCode) cc) (mkConst ``Bool.false)]
  return some (← mkAppOptM ``paysIf_ends #[A, cs, S, no])

/-- The goal `g : PaysIf A r` of a run that ended: a halt, or stopped, its steps used up, at a state written out; `A` is left to show
if that is in front of an `ACCEPT`. -/
def payHalted (g : MVarId) (A r : Expr) : MetaM (List MVarId) := g.withContext do
  let r ← whnfR r
  let fatal := mkApp (mkConst ``Excno.toInt) (mkConst ``Excno.fatal)
  if r.isAppOfArity ``VmState.haltResult 2 then
    let ne ← mkDecideProof (← mkAppM ``Ne #[r.getArg! 0, fatal])
    g.assign (← mkAppOptM ``paysIf_halt #[A, r.getArg! 0, ne, r.getArg! 1])
    return []
  unless r.isAppOfArity ``StepResult.halt 2 do throwError "check_fast_step: not a run"
  let ec := r.getArg! 0
  let S := r.getArg! 1
  if (← whnfD (← mkDecide (← mkAppM ``Ne #[ec, fatal]))).isConstOf ``Bool.true then
    g.assign (← mkAppOptM ``paysIf_ne #[A, ec, ← mkDecideProof (← mkAppM ``Ne #[ec, fatal]), S])
    return []
  let cc ← whnfR (← projTerm (mkApp (mkConst ``VmState.cc) S))
  let cs ← projTerm (mkApp (mkConst ``VmState.cstate) S)
  if let some ends ← paysEnds? A cs S cc (← rflProof (mkApp (mkConst ``VmState.cc) S) cc) then
    g.assign (← mkExpectedTypeHint (← mkAppM ``Framed.Ends.here #[ends]) (← g.getType))
    return []
  let goal ← mkFreshExprSyntheticOpaqueMVar A (← g.getTag)
  g.assign (← mkAppM ``paysIf_of #[goal, r])
  return [goal.mvarId!]

/-- For the continuation `cc` at the end of the condition or of the body of a loop: the theorem of the step
(TvmLean/Proofs/Exec/FineStep.lean), the continuation it runs again, and whether a number on the stack decides. -/
def loopRule? (cc : Expr) : Option (Name × Array Expr × Bool) :=
  if cc.isAppOfArity ``Continuation.whileCond 3 then some (``Framed.runWith_whileCond, #[cc.getArg! 1], true)
  else if cc.isAppOfArity ``Continuation.whileBody 3 then some (``Framed.runWith_whileBody, #[cc.getArg! 0], false)
  else if cc.isAppOfArity ``Continuation.untilBody 2 then some (``Framed.runWith_untilBody, #[cc.getArg! 0], true)
  else if cc.isAppOfArity ``Continuation.againBody 1 then some (``Framed.runWith_againBody, #[cc.getArg! 0], false)
  else if cc.isAppOfArity ``Continuation.repeatBody 3 then some (``Framed.runWith_repeatBody, #[cc.getArg! 0], false)
  else none

/-- The names of the implicit hypotheses of the theorem `n`, in order. -/
def getImplicits (n : Name) : MetaM (Array Name) := do
  forallTelescope (← getConstInfo n).type fun xs _ => do
    let mut out := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      if d.binderInfo.isImplicit then out := out.push d.userName
    return out

/-- The variables `xs` of the goal `g` that nothing reads, cleared: not in the goal nor in a hypothesis kept. A fact
about them alone goes with them. -/
def clearUnread (g : MVarId) (xs : Array FVarId) : MetaM MVarId := g.withContext do
  let mut used := (collectFVars {} (← instantiateMVars (← g.getType))).fvarSet
  let mut drop : Array FVarId := #[]
  for x in xs.reverse do
    let d ← x.getDecl
    let ty ← instantiateMVars d.type
    if used.contains x || (← isProp ty) then
      used := (collectFVars { fvarSet := used } ty).fvarSet
    else drop := drop.push x
  if drop.isEmpty then return g
  g.tryClearMany (drop.reverse)

/-- The step of the run in the main goal by `Framed.runWith_fine` and the specification of its
instruction, with the hints `args`: the goals of the runs that go on. At most `depth` values of
unknown kind are taken apart in it. -/
def fastStep (args : Array Syntax) : (depth : Nat := 4) → TacticM Unit
  | 0 => throwError "check_fast_step: too many values of an unknown kind"
  | depth + 1 => withMainContext do
  forgetReads
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  let some (_, r) ← keepsParts? t | throwError "check_fast_step: not a run"
  if t.isAppOfArity ``PaysIf 2 && !r.isAppOfArity ``VmState.runWith 3 then
    replaceMainGoal (← payHalted g (t.getArg! 0) r)
    return
  unless r.isAppOfArity ``VmState.runWith 3 do throwError "check_fast_step: not a run"
  let fuel := r.getArg! 1
  let S := r.getArg! 2
  unless Exec.isVmStateMk S do throwError "check_fast_step: the state is not written out"
  let fields := getStructureFields (← getEnv) ``VmState
  let field (n : Name) : MetaM Expr := do
    let some i := fields.idxOf? n | throwError "check_fast_step: no field {n}"
    return S.getArg! i
  let cc ← whnfR (← field `cc)
  let regs ← field `regs
  let fieldOf (n : Name) (e : Expr) : Expr := mkApp (mkConst n) e
  let ccEq (c : Expr) : MetaM Expr := rflProof (fieldOf ``VmState.cc S) c
  let cs ← field `cstate
  let hcom ← rflProof (fieldOf ``VmState.cstate S) cs
  let chain ← whnfCore (← field `chainJumps)
  let hchain ← Exec.decideProof (← mkAppM ``LT.lt #[chain, mkConst ``freeNestedContJump])
  let noLibs ← whnfR (← mkAppOptM ``Array.empty #[mkConst ``BitString])
  let hr ← rflProof (fieldOf ``VmState.librariesRefused S) noLibs
  let hm ← rflProof (fieldOf ``VmState.librariesMissed S) noLibs
  let pred := t.appFn!
  -- what a result that commits nothing more satisfies: nothing was committed, or what a `COMMIT` did
  -- is good, shown once and kept as a hypothesis
  let mut known? : Option Expr := none
  if t.isAppOfArity ``PaysIf 2 then
    -- who pays for the gas: known, or to be shown now, or the run goes on
    let A := t.getArg! 0
    if let some d := (← getLCtx).findDecl? fun d => if !d.isImplementationDetail && d.type == A then some d else none then
      g.assign (← mkAppM ``paysIf_of #[d.toExpr, r])
      replaceMainGoal []
      return
    known? ← paysEnds? A cs S cc (← ccEq cc)
    if known?.isNone then
      let goal ← mkFreshExprSyntheticOpaqueMVar A (← g.getTag)
      g.assign (← mkAppM ``paysIf_of #[goal, r])
      replaceMainGoal [goal.mvarId!]
      return
  else if let some dead ← deadOf? t cs args then
    known? := some (← mkAppOptM ``ends_of_all #[cs, S, pred, dead, hcom])
  let some predEnds := known? | do
    -- the state committed, shown good for the first time: a hypothesis from now on
    let (ty, pf) ← committedGood t cs args
    let (_, g') ← (← g.assert `hcommitted ty pf).intro1P
    replaceMainGoal [g']
    fastStep args depth
  let predDead ← mkAppM ``Framed.Ends.dead #[predEnds]
  let setField (args : Array Expr) (n : Name) (v : Expr) : Array Expr :=
    match fields.idxOf? n with
    | some i => args.set! i v
    | none => args
  let counted := mkNatLit ((← getNatValue? chain).getD 0 + 1)
  -- the halt with the exit code `~n`, a numeral if `n` is one
  let halted (n : Expr) (args : Array Expr) : MetaM Expr := do
    let ec ← match ← getIntValue? n with
      | some v => pure (toExpr (-v - 1))
      | none => mkAppM ``Complement.complement #[n]
    return mkApp pred (mkApp2 (mkConst ``VmState.haltResult) ec (mkAppN S.getAppFn (setField args `chainJumps counted)))
  -- of a run that halts `PaysIf` holds
  let close (goal : Expr) : TacticM Unit := do
    if t.isAppOfArity ``PaysIf 2 then
      let h := (← instantiateMVars (← inferType goal)).appArg!
      let ec := h.getArg! 0
      let ne ← mkDecideProof (← mkAppM ``Ne #[ec, mkApp (mkConst ``Excno.toInt) (mkConst ``Excno.fatal)])
      goal.mvarId!.assign (← mkAppOptM ``paysIf_halt #[t.getArg! 0, ec, ne, h.getArg! 1])
      replaceMainGoal []
    else replaceMainGoal [goal.mvarId!]
  -- the ends of the run: `quit n`, the exception handler `excQuit` on a number that is a normal exit
  if cc.isAppOfArity ``Continuation.quit 1 then
    let goal ← mkFreshExprSyntheticOpaqueMVar (← halted cc.appArg! S.getAppArgs) (← g.getTag)
    g.assign (← mkAppOptM ``Framed.runWith_quit #[cs, S, cc.appArg!, ← ccEq cc, hchain, hcom, hr, hm, pred, predEnds, fuel, goal])
    close goal
    return
  if cc.isConstOf ``Continuation.excQuit then
    let stk ← field `stack
    unless stk.isAppOfArity ``Array.push 3 && stk.appArg!.isAppOfArity ``Value.int 1 &&
      stk.appArg!.appArg!.isAppOfArity ``IntVal.num 1 do throwError "check_fast_step: the number of the exception"
    let e := stk.appArg!.appArg!.appArg!
    let s0 := stk.appFn!.appArg!
    let he ← Exec.decideProof (← mkAppM ``And #[← mkAppM ``LE.le #[toExpr (0 : Int), e], ← mkAppM ``LE.le #[e, toExpr (65535 : Int)]])
    let hs ← rflProof (fieldOf ``VmState.stack S) stk
    let goal ← mkFreshExprSyntheticOpaqueMVar (← halted e (setField S.getAppArgs `stack s0)) (← g.getTag)
    g.assign (← mkAppOptM ``Framed.runWith_excQuit #[cs, S, s0, e, ← ccEq cc, hs, he, hchain, hcom, hr, hm, pred, predEnds, fuel, goal])
    close goal
    return
  let simps ← timed "stepSimp" (stepSimp args)
  let mut inert : Array Expr := #[]
  let mut stk ← field `stack
  for _ in [0:100000] do
    unless stk.isAppOfArity ``Array.push 3 do break
    inert := inert.push stk.appArg!
    stk := stk.appFn!.appArg!
  let out ← IO.mkRef #[]
  let known := (← getLCtx).decls.size
  let finish (pf : Expr) : TacticM Unit := do
    g.assign pf
    -- the gas, the loads and the count of the step before are gone from the state
    let mut old : Array FVarId := #[]
    for n in [`gas, `loadedCells, `loadedLibraries, `chksgnCounter] do
      let e ← field n
      if e.isFVar then old := old.push e.fvarId!
    let mut gs : List MVarId := []
    for g' in ← out.get do
      let g' ← Exec.joinFuel (← g'.tryClearMany old)
      -- and what the step made on its way (its own gas, the libraries it refused, what it only read)
      let made ← g'.withContext do
        return (← getLCtx).foldl (init := #[]) fun a d => if d.index < known || d.isImplementationDetail then a else a.push d.fvarId
      gs := gs ++ [← clearUnread g' made]
    replaceMainGoal gs
  -- the end of the condition or of the body of a loop
  if let some (rule, conts, byNumber) := loopRule? cc then
    let ctx ← IO.mkRef #[]
    let C : StepCtx := { simp := simps, cs, pred, predDead, state := S, inert, fields, tag := ← g.getTag, taken := ctx }
    let again := conts[0]!
    let hb ← Exec.decideProof (← mkEq (← mkAppM ``Continuation.hasC0 #[again]) (mkConst ``Bool.false))
    let hcc ← ccEq cc
    let head ← if byNumber then do
        let top ← field `stack
        unless top.isAppOfArity ``Array.push 3 && top.appArg!.isAppOfArity ``Value.int 1 &&
          top.appArg!.appArg!.isAppOfArity ``IntVal.num 1 do throwError "check_fast_step: the number of a loop"
        let hs ← rflProof (fieldOf ``VmState.stack S) top
        pure #[some hcc, some hs, some hb]
      else pure #[some hcc, some hb]
    let implicit ← getImplicits rule
    let rule ← mkAppOptM rule (implicit.map (fun n => if n == `cs then some cs else if n == `st then some S else
      if n == `P then some pred else if n == `fuel then some fuel else none) ++
      head ++ #[some hchain, some hcom, some hr, some hm, some predEnds])
    let .forallE _ hexTy _ _ ← whnfR (← inferType rule) | throwError "check_fast_step: the theorem"
    let hex ← forallBoundedTelescope hexTy (some 1) fun xs body => do
      mkLambdaFVars xs (← fineProof C fuel xs[0]! (body.getArg! 4) out 256 (body.getArg! 5))
    finish (mkApp rule hex)
    return
  unless cc.isAppOfArity ``Continuation.ordinary 4 do throwError "check_fast_step: not an ordinary continuation"
  let code := cc.getArg! 0
  unless Exec.isClosed code do throwError "check_fast_step: the code is not known"
  -- a continuation with saved registers (the return from an `IF` or a call): entered first
  let cregs ← whnfR (cc.getArg! 2)
  unless cregs.isConstOf ``OrdCregs.empty do
    let cregs ← if cregs.isAppOfArity ``OrdCregs.mk 7 then pure cregs else whnfD cregs
    unless cregs.isAppOfArity ``OrdCregs.mk 7 && regs.isAppOfArity ``Regs.mk 7 do
      throwError "check_fast_step: the saved registers"
    let mut rs := regs.getAppArgs
    let mut saved := false
    for j in [0:7] do
      -- (a field of `OrdCregs.empty`, of the code after a loop, `loopAfter`: unfolded)
      let c ← whnfR (cregs.getArg! j)
      let c ← if c.isAppOf ``Option.some || c.isAppOf ``Option.none then pure c else whnfD c
      if c.isAppOfArity ``Option.some 2 then
        rs := rs.set! j c.appArg!
        saved := true
      else unless c.isAppOfArity ``Option.none 1 do throwError "check_fast_step: the saved registers"
    if saved then
      let hcc ← ccEq (mkApp4 (mkConst ``Continuation.ordinary) code (mkApp (mkConst ``Continuation.quit) (toExpr (0 : Int)))
        cregs (mkConst ``OrdCdata.empty))
      let S' := mkAppN S.getAppFn
        (setField (setField S.getAppArgs `cc (mkApp (mkConst ``Continuation.plain) code)) `regs (mkAppN regs.getAppFn rs))
      let run (s : Expr) : Expr := mkApp pred (mkApp3 (mkConst ``VmState.runWith) (mkConst ``execInstr) fuel s)
      let goal ← mkFreshExprSyntheticOpaqueMVar (run S') (← g.getTag)
      let h ← mkExpectedTypeHint goal (run (mkApp3 (mkConst ``Framed.entered) S code cregs))
      g.assign (← applied ``Framed.runWith_entered #[cs, S, code, cregs, hcc, hchain, hcom, pred, predEnds, fuel, h])
      replaceMainGoal [goal.mvarId!]
      return ← fastStep args depth
  unless regs.isAppOfArity ``Regs.mk 7 && (regs.getArg! 2).isConstOf ``Continuation.excQuit do
    throwError "check_fast_step: the handler is not excQuit"
  let hcc ← ccEq (mkApp (mkConst ``Continuation.plain) code)
  -- the state an instruction (or the end of a cell) runs from, written out, for `xs` = `g`, `R`
  let before (rest : Expr) (xs : Array Expr) : MetaM Expr := do
    let mut args := S.getAppArgs
    args := setField args `cc (mkApp (mkConst ``Continuation.plain) rest)
    args := setField args `gas xs[0]!
    args := setField args `chainJumps (mkNatLit 0)
    args := setField args `handlingExc (mkConst ``Bool.false)
    args := setField args `steps (← mkAppM ``HAdd.hAdd #[← field `steps, mkNatLit 1])
    args := setField args `librariesRefused xs[1]!
    return mkAppN S.getAppFn args
  -- a proof of `hex` of a theorem of FineStep.lean, by the outcome `outcome e` of the run `e`
  let outcomes (rule rest : Expr) (tag : Name) (outcome : Expr → MetaM Simp.Result) : MetaM Expr := do
    let C : StepCtx := { simp := simps, cs, pred, predDead, state := S, inert, fields, tag, taken := ← IO.mkRef #[] }
    let .forallE _ hexTy _ _ ← whnfR (← inferType rule) | throwError "check_fast_step: the theorem"
    let hex ← forallBoundedTelescope hexTy (some 2) fun xs body => do
      let x := body.appArg!
      let e := mkApp x.appFn! (← before rest xs)
      let res ← timed "outcome" (outcome e)
      let pf ← timed "fineProof" (fineProof C fuel xs[1]! (body.getArg! 4) out 256 res.expr)
      let motive ← withLocalDeclD `x (← inferType x) fun y => mkLambdaFVars #[y] (mkApp body.appFn! y)
      let pf := mprOf (mkApp body.appFn! e) (mkApp body.appFn! res.expr) (← mkCongrArg motive (← res.getProof)) pf
      mkLambdaFVars xs (← mkExpectedTypeHint pf body)
    return mkApp rule hex
  -- the end of a cell: the implicit `RET`, the implicit `JMPREF`
  if (← codeValue code).bitsRemaining == 0 then
    let f ← timed "endFacts" (endFacts code)
    match f.next with
    | none =>
      let rule ← mkAppOptM ``Framed.runWith_implicitRet #[cs, S, code, hcc, f.bits, f.refs, hchain, hcom, hr, hm, pred, predEnds, fuel]
      finish (← outcomes rule code f.tag fun e => return { expr := e })
    | some (c, hpos, hs) =>
      let C : StepCtx := { simp := simps, cs, pred, predDead, state := S, inert, fields, tag := f.tag, taken := ← IO.mkRef #[] }
      let hc ← mkEqRefl c
      let rule ← mkAppOptM ``Framed.runWith_implicitJmpRef #[cs, S, code, c, hcc, f.bits, f.refs, hpos, hc, hs, hchain, hcom,
        hr, hm, pred, predEnds, fuel]
      -- the state it goes on from: at the start of `c`, any gas and loads
      let h ← okLeafAt C fuel (fun gas => do before (mkApp3 (mkConst ``Slice.mk) c (mkNatLit 0) (mkNatLit 0)) #[gas, noLibs])
        (fun gas => do mkAppM ``Framed.before #[S, ← mkAppM ``Slice.ofCell #[c], gas, noLibs]) out
      finish (mkApp rule h)
    return
  let facts ← timed "codeFacts" (codeFacts code)
  if check.debug.get (← getOptions) then progressLine s!"  fast step of {facts.instr}"
  let some hk ← Exec.versionLe? facts.version (← field `globalVersion)
    -- not known whether the run's global version has the instruction: the run split on it, the step taken
    -- where it has it (the invalid opcode is left to the steps of the run)
    | let p ← mkAppM ``LE.le #[mkNatLit facts.version, ← whnfR (← field `globalVersion)]
      if let some hk ← omegaLinked? (mkNot p) then
        -- the run's global version does not have it: the invalid opcode
        let hcp ← rflProof (fieldOf ``VmState.cp S) (toExpr (0 : Int))
        let hc2 ← rflProof (fieldOf ``Regs.c2 (fieldOf ``VmState.regs S)) (mkConst ``Continuation.excQuit)
        sayDead pred (toExpr (6 : Int))
        g.assign (← mkAppOptM ``Framed.runWith_oldVersion #[cs, S, code, mkNatLit facts.version, hcc, hcp, facts.bitsNe,
          facts.verEq, hk, hchain, hcom, hr, hm, hc2, pred, predEnds, fuel])
        replaceMainGoal []
        return
      let (pos, neg) ← g.byCases p `hver
      replaceMainGoal [pos.mvarId, neg.mvarId]
      return
  -- the probe is told that the path accepts the gas
  if (← whnfR (← whnf (mkApp (mkConst ``Instr.paysGas) facts.instr))).isConstOf ``Bool.true then
    if (pred.find? (·.isConstOf `TvmLean.Tx.Probe)).isSome && !((← getLCtx).any fun d => d.type.isConstOf ``Accepted) then
      let (_, g') ← (← g.assert `haccepted (mkConst ``Accepted) (mkConst ``True.intro)).intro1P
      replaceMainGoal [g']
      return ← fastStep args depth
  let ver ← mkAppM ``Framed.le_of_eq_le #[facts.verEq, hk]
  let hcp ← rflProof (fieldOf ``VmState.cp S) (toExpr (0 : Int))
  let hat ← mkAppOptM ``Framed.AtFine.mk #[cs, facts.instr, S, code, facts.rest, hcc, hcp, facts.bitsNe, ver, facts.dec,
    hchain, hcom]
  -- an instruction on a dictionary the run does not know: the runs from each stack it may leave (`foundStep`), for the
  -- behaviour map always, for an invariant after a `COMMIT` (before one `check_framed` runs it), but on a dictionary known
  -- well formed, the empty one too, of which the specifications say more
  let isMap := t.isAppOfArity ``MapsTo 3
  if isMap || !(← whnfR (← projTerm (mkApp (mkConst ``CommittedState.committed) cs))).isConstOf ``Bool.false then
    if let some (i, _) ← nextInstr? t then
      let known ← match topEntries (← field `stack) 2 with
        | #[_, (root, _)] => if isMap then pure false else if root.isAppOfArity ``Value.cell 1 then wfKnown root.appArg! else pure true
        | _ => pure false
      if !known then
        if let some hF ← framedOf? i (← field `stack) isMap then
          replaceMainGoal (← foundStep g pred S fuel facts.instr facts.rest hat hF hr hm predEnds facts.tag)
          return
  -- `COMMIT`: `c4` and `c5` are committed, shown good now, or an exception
  if (facts.instr.find? (·.isConstOf ``TonEnvInstr.commit)).isSome then
    let cs' := mkApp3 (mkConst ``CommittedState.mk) (regs.getArg! 4) (regs.getArg! 5) (mkConst ``Bool.true)
    let (dead?, g') ← if t.isAppOfArity ``PaysIf 2 then
        pure (some (← mkAppOptM ``paysIf_calm #[t.getArg! 0, cs']), g)
      else do
        let (ty, pf) ← committedGood t cs' args
        let (_, g') ← (← g.assert `hcommitted ty pf).intro1P
        pure (none, g')
    g'.withContext do
      let dead' ← match dead? with
        | some d => pure d
        | none => do
          let some d := (← getLCtx).lastDecl | throwError "check_fast_step: the state committed"
          mkAppM ``dead_of_all #[← deadOfGood t cs' d.toExpr]
      let hc2 ← rflProof (fieldOf ``Regs.c2 (fieldOf ``VmState.regs S)) (mkConst ``Continuation.excQuit)
      let rule ← mkAppOptM ``Framed.runWith_commit #[cs, S, code, facts.rest, hat, hr, hm, hc2, pred, predEnds, dead', fuel]
      let .forallE _ hokTy _ _ ← whnfR (← inferType rule) | throwError "check_fast_step: the theorem"
      let taken ← IO.mkRef #[]
      let C : StepCtx := { simp := simps, cs := cs', pred, predDead := dead', state := S, inert, fields, tag := facts.tag, taken }
      let h ← okLeafAt C fuel
        (fun gas => do return mkAppN S.getAppFn (setField (← before facts.rest #[gas, noLibs]).getAppArgs `cstate cs'))
        (fun gas => forallBoundedTelescope hokTy (some 5) fun xs body => do
          -- the state of the theorem, with this gas
          let some o := body.find? (·.isAppOfArity ``Framed.onward 5) | throwError "check_fast_step: the theorem"
          return ((o.getArg! 0).replaceFVar xs[0]! gas)) out
      let pf := mkApp rule h
      g'.assign pf
      replaceMainGoal (← out.get).toList
    return
  let rule ← mkAppOptM ``Framed.runWith_fine #[facts.instr, cs, S, code, facts.rest, hat, hr, hm, pred, predEnds, fuel]
  let methods := Simp.mkMethods simps.procs stepDischarge false
  -- the specifications of this module's own (`REWRITESTDADDR`: by the address the slice has; `DICT*MIN`, `DICT*REMMIN`, ...
  -- on a dictionary known well-formed)
  let ownSpec? (e : Expr) : MetaM (Option Simp.Result) := do
    if let some i := facts.instr.find? (·.isAppOfArity ``Instr.dictGetMinMax 1) then
      let some args5 ← getNatValue? i.appArg! | return none
      let stk ← field `stack
      unless stk.isAppOfArity ``Array.push 3 && stk.appArg!.isAppOfArity ``Value.int 1 &&
        stk.appArg!.appArg!.isAppOfArity ``IntVal.num 1 do return none
      let under := stk.appFn!.appArg!
      unless under.isAppOfArity ``Array.push 3 && under.appArg!.isAppOfArity ``Value.cell 1 do return none
      let nE := stk.appArg!.appArg!.appArg!
      let some n ← getIntValue? nE | return none
      let root := under.appArg!.appArg!
      if n < 0 || Exec.isClosed root then return none
      let nN := mkNatLit n.toNat
      let some _ ← wfProof? (← mkAppM ``Option.some #[root]) nN | return none
      let s := e.appArg!
      let a := under.appFn!.appArg!
      let hs ← rflProof (fieldOf ``VmState.stack s) stk
      let pf ← mkAppM ``Framed.run_minMax #[s, a, root, nE, i.appArg!, hs]
      let .forallE _ hn _ _ ← whnfR (← inferType pf) | return none
      let pf := mkApp pf (← mkDecideProof hn)
      let some (_, _, rhs) := (← inferType pf).eq? | return none
      -- the flags as they are
      let walk := rhs.getArg! 3
      let flag (k : Nat) : Expr := toExpr (args5 &&& k == k)
      let walk := mkAppN walk.getAppFn #[walk.getArg! 0, nN, flag 8, toExpr (args5 &&& 2 != 2), flag 16, flag 1, flag 4]
      let rhs := mkAppN rhs.getAppFn (rhs.getAppArgs.set! 3 walk)
      return some { expr := rhs, proof? := some (← mkExpectedTypeHint pf (← mkEq e rhs)) }
    let some q := facts.instr.find? (·.isAppOfArity ``TonEnvInstr.rewriteStdAddr 1) | return none
    let stk ← field `stack
    unless stk.isAppOfArity ``Array.push 3 && stk.appArg!.isAppOfArity ``Value.slice 1 do return none
    let sl := stk.appArg!.appArg!
    if Exec.isClosed sl then return none
    let s := e.appArg!
    let hs ← rflProof (fieldOf ``VmState.stack s) stk
    let pf ← mkAppM ``run_rewriteStdAddr #[s, stk.appFn!.appArg!, sl, q.appArg!, hs]
    let some (_, _, rhs) := (← inferType pf).eq? | return none
    return some { expr := rhs, proof? := some pf }
  let noSpec ← IO.mkRef false
  let mark ← deadMark
  try
    finish (← outcomes rule facts.rest facts.tag fun e => do
      if let some res ← ownSpec? e then return res
      let (r?, _) ← Simp.SimpM.run simps.ctx {} methods (Exec.applySpec e)
      let some res := r? | noSpec.set true; throwError "check_fast_step: no specification"
      return res)
  catch ex =>
    if check.debug.get (← getOptions) then progressLine s!"  {← ends ex.toMessageData}"
    unless ← noSpec.get do throw ex
    out.set #[]
    deadReset mark
    -- no specification for such a stack: the instruction's own exception, whatever the entries unknown are
    let s ← saveState
    try
      let pf ← outcomes rule facts.rest facts.tag fun e => do
        let some r ← timed "derivedSpec" (derivedSpec simps (mkApp e.appFn!) e.appArg!)
          | throwError "check_fast_step: no exception for {facts.instr}"
        return r
      finish pf
      return
    catch ex =>
      s.restore
      deadReset mark
      if check.debug.get (← getOptions) then progressLine s!"  {← ends ex.toMessageData}"
    out.set #[]
    -- a value of a kind the run does not know among those the instruction takes: its cases, the step
    -- taken in each (most end at once: the instruction takes one kind)
    for v in inert.extract 0 4 do
      let v ← whnfR v
      let unknown? ← if v.isAppOfArity ``Value.int 1 then do
          let iv ← whnfR v.appArg!
          pure (if iv.isAppOf ``IntVal.num || iv.isConstOf ``IntVal.nan then none else some iv)
        else pure (if ← isValueCtor v then none else some v)
      if let some u := unknown? then
        if check.debug.get (← getOptions) then progressLine s!"  the cases of {← ppExpr u} for {← ppExpr facts.instr}"
        let mut gs : List MVarId := []
        for g' in ← timed "valueCases" (valueCases g u) do
          let s ← saveState
          let mark ← deadMark
          let r ← try
              setGoals [g']
              fastStep args depth
              getUnsolvedGoals
            catch ex =>
              s.restore
              deadReset mark
              if check.debug.get (← getOptions) then progressLine s!"  {← ends ex.toMessageData}"
              pure [g']
          gs := gs ++ r
        setGoals gs
        return
    throwError "check_fast_step: no specification, nor an exception, for {facts.instr} on {(inert.extract 0 3).toList}"

register_option check.fastStep : Bool := {
  defValue := true
  descr := "whether the steps of a run are taken by the specifications of the instructions \
    (`check_fast_step`, TvmLean/Proofs/Check/FastStep.lean) before `check_step` is tried"
}

/-- `check_fast_step [hints]`: `fastStep` (see the module docstring). With `check.debug`, why it does not
apply is said on the checker's output. -/
@[tactic checkFastStep] def evalCheckFastStep : Tactic := fun stx => do
  let `(tactic| check_fast_step [$args,*]) := stx | throwUnsupportedSyntax
  unless check.fastStep.get (← getOptions) do throwError "check_fast_step: off"
  evalTactic (← `(tactic| vm_not_at_loop_head))
  let mark ← deadMark
  try fastStep args.elemsAndSeps
  catch ex =>
    deadReset mark
    if check.debug.get (← getOptions) then progressLine s!"  {← ends ex.toMessageData}"
    throw ex

end TvmLean.Check
