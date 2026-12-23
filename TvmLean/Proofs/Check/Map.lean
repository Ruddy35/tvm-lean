import TvmLean.Proofs.Check.Tactic
import TvmLean.Proofs.Check.Framed
import TvmLean.Proofs.Check.Loops
import TvmLean.Proofs.Check.InMsg
import TvmLean.Proofs.Check.StackNorm
import TvmLean.Proofs.Check.MsgAddr
import TvmLean.Proofs.Check.BuilderNorm
import TvmLean.Proofs.Check.KnownErrors

/-!
# The behaviour map of a contract: every path of a run, collected

`ran_case` (TvmLean/Proofs/Check/Tactic.lean) runs a contract to the end of every path and closes each
end against an invariant. The command `contract_map` runs it the same way, step by step
(`map_one_step`: the steps of `check_one_step`), and collects the ends instead: the result is an
inductive predicate `Path` with one constructor per path and the theorem that every run that commits
is an instance of one (`complete`), both checked by the kernel.

How the statement is found. The goal is `MapsTo κ (Q x⃗) r` (TvmLean/Proofs/Check/MapsTo.lean): what the
run `r` commits satisfies `Q`, a variable predicate of the inputs `x⃗`, the exit code, the committed
data `c4` and the committed actions `c5`. At the end of a path the case `Q` must have there (`Leaf`: the
variables and conditions of the path, the outcome) is added as a hypothesis (`leafHyp`) and closes
the path. When every path is done, `Q` is the least predicate with these cases: an inductive with
one constructor per case (`finishNode`), put in the place of `Q` and of the hypotheses in the proof.
So no path can be left out or merged without the theorem failing: a case is either in the inductive or the
proof has a hole.

* A path is cut every `check.cut` steps and where another path was, as in `ran_case` (`cutNode`): the
  rest of the run from there is a *node*, an inductive and a theorem of its own, over its gas,
  loaded cells, counters, action list and steps as variables; the path that was cut has the case "and
  the rest is one of the node". Paths that meet share the node, each with its own arguments: nothing
  is lost.
* A loop is a node that refers to itself (`loopNode`): its head, a state with the parts an iteration
  changes as variables (found by comparing the state when the run is back at the head,
  `antiUnify`), its cases the ways out of the loop and the ways around it ("again, from this state"),
  the theorem by induction on the steps left. The number of iterations need not be known, no loop
  invariant is needed.
* A place the exploration does not go on from (an instruction it cannot run, a loop inside a loop,
  its budget of steps used up) is a case too, `unmapped`: "the state is this one, and the run commits what it
  commits from there". The map says where, and the theorem holds with it.
* `flattenNode`: the nodes unfolded into the paths from the start of the run (the nodes of loops
  stay), if there are not more than `map.maxPaths`; `Path` and `complete` are stated with them, the
  proof by cases on the nodes.

What is not kept: conditions on the gas (a run has enough of it on every path that commits), on the
limits of library loads, and facts that hold of every value (`isNoise`). Paths that commit nothing
are not in the theorem (it is about runs that commit); the map lists them for the report (`fail`).
-/

namespace TvmLean.Check

open Lean Meta Elab Tactic

register_option map.maxPaths : Nat := {
  defValue := 2000
  descr := "the most paths `contract_map` (TvmLean/Proofs/Check/Map.lean) unfolds its nodes into; with \
    more, the map is the inductives of the nodes"
}

/-- One step of the exploration (`check_one_step` without the loop rules, which the exploration takes
itself, `loopNode`). -/
syntax "map_one_step" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic
macro_rules
  | `(tactic| map_one_step [$args,*]) => `(tactic| set_option maxRecDepth 100000 in first
      | check_known_error
      | check_std_shape
      | (check_known_cell; vm_fuel <;> try simp only [VmState.runWith_zero, ↓ excnoToIntStop, Excno.toInt])
      | (check_known_cell; check_mark_pos; check_step [$args,*])
      | check_extra_step [$args,*]
      | check_havoc
      | check_step_finish
      | (check_split <;> (try vm_prune_cheap) <;> (try check_dict_facts))
      | (vm_not_at_loop_head; check_mark_pos; check_step [$args,*])
      | (vm_not_at_loop_head; vm_fuel <;> try simp only [VmState.runWith_zero, ↓ excnoToIntStop, Excno.toInt])
      | (vm_has_run; check_step_simp [$args,*]))

/-- The first step from a loop head (as `check_one_step` after the loop rule). -/
syntax "map_loop_step" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic
macro_rules
  | `(tactic| map_loop_step [$args,*]) => `(tactic| set_option maxRecDepth 100000 in
      (check_mark_pos; vm_fuel <;> first
        | (simp only [VmState.runWith_zero, ↓ excnoToIntStop, Excno.toInt]; done)
        | simp only [VmState.runWith_zero, ↓ excnoToIntStop, Excno.toInt]
        | check_step [$args,*]))

/-! ## What the exploration collects -/

/-- Something a path did: an instruction worth a word in the report (`ACCEPT`, `COMMIT`, ...), at the
time `time` (the conditions of the path are numbered by the same clock), at the code position `pos`. -/
structure MapEvent where
  time : Nat
  what : String
  pos : String
  deriving Inhabited, BEq, Repr

/-- The end of a path in its node. -/
inductive LeafKind where
  /-- The run commits; in the theorem. -/
  | commit
  /-- The rest of the run is the node; in the theorem. -/
  | call (node : Name)
  /-- Back at the head of the loop of this node; in the theorem. -/
  | again
  /-- The exploration stops here, for the reason; in the theorem. -/
  | unmapped (why : String)
  /-- The run ends here and commits nothing; for the report only. -/
  | fail
  deriving Inhabited, BEq, Repr

/-- An end of a path: its type, `∀ (variables) (conditions), outcome` over the variable `Q` of the node,
the hypothesis of that type the proof uses (none for `fail`), the times of the conditions. -/
structure Leaf where
  kind : LeafKind
  type : Expr
  hyp : Option MVarId
  nvars : Nat
  nconds : Nat
  times : Array Nat
  events : Array MapEvent
  pos : String
  deriving Inhabited

/-- An end of a path in the finished node: its constructor (`fail`: none), its type closed,
`∀ (parameters) (variables) (conditions), outcome`. -/
structure NodeLeaf where
  kind : LeafKind
  ctor : Name
  type : Expr
  nvars : Nat
  nconds : Nat
  times : Array (Option Nat)
  events : Array MapEvent
  pos : String
  deriving Inhabited

/-- A node: the inductive `name` (with `nparams` parameters and `nidx` indices before the exit code
and the committed `c4` and `c5`), its theorem, whether it is a loop. -/
structure MapNode where
  name : Name
  thm : Name
  params : Array Name
  nparams : Nat
  nidx : Nat
  loop : Bool
  leaves : Array NodeLeaf
  pos : String
  deriving Inhabited

/-- What the exploration remembers over all its nodes. -/
structure MapMemo where
  /-- The namespace of the inductives. -/
  ns : Name
  nodes : IO.Ref (Array MapNode)
  /-- The theorems of the nodes by their runs with the variables abstracted (`cutKey`). -/
  thms : IO.Ref (Std.HashMap UInt64 (Array (Expr × Name)))
  positions : IO.Ref (Std.HashSet UInt64)
  visited : IO.Ref (Std.HashSet UInt64)
  hits : IO.Ref Nat
  clock : IO.Ref Nat
  budget : IO.Ref Nat
  args : Array Syntax

/-- The node being explored: its predicate `Q` (a variable), the ends of paths found, and, of a loop,
the state of its head over its variables, with a more general one if the run came back with
another. -/
structure MapSeg where
  q : Expr
  leaves : IO.Ref (Array Leaf)
  loop : Option (Expr × Array Expr) := none
  widen : IO.Ref (Option Expr)

/-! ## Conditions of a path

The conditions are hypotheses of the goal, named by the time they came up (`condName`): a name
survives what steps do to the context. -/

/-- The name of a condition of the path that came up at the time `n`. -/
def condName (n : Nat) : Name := .num `mapCond n

/-- The time of a condition of the path (`condName`), if `n` is the name of one. -/
def condTime? : Name → Option Nat
  | .num `mapCond n => some n
  | _ => none

/-- The name of a condition of the path before the node: known, not of the node. -/
def outerName : Name := .num `mapOuter 0

/-- The names of the variables of a run's start and of the variables steps make whose values no
report shows: gas, limits, loaded cells and libraries, counters, the steps left. -/
def noiseNames : List Name :=
  [`gl, `gm, `gc, `gas, `lc, `loaded, `libs, `missed, `mdd, `mll, `fuel, `steps, `loadedLibraries]

/-- A variable whose value no report shows (`noiseNames`, or gas limits or loaded cells by its type). -/
def isNoiseVar (d : LocalDecl) : MetaM Bool := do
  let ty ← instantiateMVars d.type
  if ty.isConstOf ``GasLimits then return true
  if ty.isAppOfArity ``Array 1 then
    let a := ty.appArg!
    if a.isAppOfArity ``Array 1 && a.appArg!.isConstOf ``UInt8 then return true
    if a.isConstOf ``BitString || a.isAppOfArity ``Array 1 then return true
  return noiseNames.contains d.userName.eraseMacroScopes

/-- Gas in a term: the gas limits (`gl`, `gm`, `gc`, a variable of `GasLimits`), the gas of a load, the gas
left. -/
def mentionsGas (ty : Expr) : MetaM Bool := do
  let lctx ← getLCtx
  return (ty.find? fun x =>
    x.isAppOf ``cellLoadGas || x.isAppOf ``GasLimits.gasRemaining || x.isAppOf ``int64Wrap ||
    x.isConstOf ``freeNestedContJump ||
    (x.isFVar && match lctx.find? x.fvarId! with
      | some d => [`gl, `gm, `gc].contains d.userName.eraseMacroScopes || d.type.isConstOf ``GasLimits
      | none => false)).isSome

/-- A fact that holds of every value: a number read from `n` bits is below `2 ^ n` (or a larger number; `n` a
literal, or a length read from `k` bits times a literal), an exception's number is at least 0. A comparison of
a number read with a smaller one is a condition of the contract, no fact. -/
def isFact (ty : Expr) : Bool :=
  let lit (e : Expr) : Option Nat := e.rawNatLit? <|> e.nat?
  let bitsRead (e : Expr) : Option Expr :=
    if e.isAppOfArity ``bitsToNat 1 && e.appArg!.isAppOfArity ``Slice.readBits 2 then some (e.appArg!.getArg! 1) else none
  if ty.isAppOfArity ``LT.lt 4 then
    match bitsRead (ty.getArg! 2), lit (ty.getArg! 3) with
    | some nE, some b =>
      match lit nE with
      | some n => n ≤ 1024 && 2 ^ n ≤ b
      | none =>
        if nE.isAppOfArity ``HMul.hMul 6 then
          match (bitsRead (nE.getArg! 4)).bind lit, lit (nE.getArg! 5) with
          | some k, some c => k ≤ 10 && (2 ^ k - 1) * c ≤ 2048 && 2 ^ ((2 ^ k - 1) * c) ≤ b
          | _, _ => false
        else false
    | _, _ => false
  else if ty.isAppOfArity ``And 2 && (ty.getArg! 0).isAppOfArity ``LE.le 4 then
    let a := (ty.getArg! 0).getArg! 2
    let x := (ty.getArg! 0).getArg! 3
    x.isAppOfArity ``Excno.toInt 1 && x.appArg!.isFVar && (a.nat? == some 0 || a.int? == some 0)
  else false

/-- A number written with `Nat.succ` over a variable, or `Nat.zero`: the steps left, as `vm_fuel` splits them
(no value of a run is written so). -/
def isFuelTerm : Expr → Bool
  | .app (.const ``Nat.succ _) e => e.isFVar || isFuelTerm e
  | .const ``Nat.zero _ => true
  | _ => false

/-- An equation or a comparison of numbers of steps left (`isFuelTerm` on a side, a variable on the other, or both). -/
def isFuelFact (ty : Expr) : Bool :=
  let sides := if ty.isAppOfArity ``Eq 3 || ty.isAppOfArity ``LT.lt 4 || ty.isAppOfArity ``LE.le 4 then
    some (ty.appFn!.appArg!, ty.appArg!) else none
  match sides with
  | some (a, b) => (isFuelTerm a && (isFuelTerm b || b.isFVar)) || (isFuelTerm b && a.isFVar)
  | none => false

/-- A hypothesis that is no condition of the path for the map: about runs (`ih`), the gas, the steps left
(`fuel`: the variables of the fuel of the run in the goal), variables no report shows, a fact of every
value. -/
def isNoise (ty : Expr) (fuel : Array FVarId := #[]) : MetaM Bool := do
  if isFuelFact ty then return true
  if fuel.any ty.containsFVar then return true
  if (ty.find? fun x => x.isAppOf ``VmState.runWith || x.isAppOf ``MapsTo).isSome then return true
  if ← mentionsGas ty then return true
  if isFact ty then return true
  let fvs := (collectFVars {} ty).fvarIds
  if fvs.isEmpty then return true
  let lctx ← getLCtx
  for f in fvs do
    let some d := lctx.find? f | return false
    -- (the steps left by the name the framed instructions give them)
    if d.userName.eraseMacroScopes == `fuel then return true
    unless ← isNoiseVar d do return false
  return true

/-- The variables of the fuel of the run in `t`. -/
def fuelVars (t : Expr) : Array FVarId :=
  match t.find? (·.isAppOfArity ``VmState.runWith 3) with
  | some r => (collectFVars {} (r.getArg! 1)).fvarIds
  | none => match t.find? (·.isAppOfArity ``VmState.runCont 3) with
    | some r => (collectFVars {} (r.getArg! 1)).fvarIds
    | none => #[]

/-- The conditions of the path in the context, by their times. -/
def pathConds : MetaM (Array (Nat × LocalDecl)) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some n := condTime? d.userName then out := out.push (n, d)
  return out.qsort fun a b => a.1 < b.1

/-- The goal `g` with the hypotheses that came up since `old` (the variables of the goal before) named
as conditions of the path (`condName`), but those of `isNoise`; and the variables of its conditions
kept in the goal (`Kept`). (`hgv`, the condition on the global version that the steps name, stays.) -/
def markConds (clock : IO.Ref Nat) (old : LocalContext) (g : MVarId) : MetaM MVarId := do
  let mut g := g
  let mut news : Array FVarId := #[]
  let fuel := fuelVars (← instantiateMVars (← g.getType))
  let known ← g.withContext do
    let mut known : Array Expr := #[]
    for d in ← getLCtx do
      if (condTime? d.userName).isSome || d.userName == outerName then
        known := known.push (← instantiateMVars d.type)
    return known
  for d in (← g.getDecl).lctx do
    if d.isImplementationDetail || old.contains d.fvarId then continue
    if (condTime? d.userName).isSome || d.userName == outerName || d.userName == `hgv then continue
    let keep ← g.withContext do
      let ty ← instantiateMVars d.type
      unless ← isProp ty do return false
      if known.contains ty then return false
      return !(← isNoise ty fuel)
    if keep then news := news.push d.fvarId
  unless news.isEmpty do
    let mut lctx := (← g.getDecl).lctx
    for f in news do
      let n ← clock.modifyGet fun n => (n, n + 1)
      lctx := lctx.setUserName f (condName n)
    let m ← withLCtx lctx (← g.getDecl).localInstances do
      mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
    g.assign m
    g := m.mvarId!
  g.withContext do
    let t0 ← instantiateMVars (← g.getType)
    let t := t0.consumeMData
    unless t.isAppOfArity ``MapsTo 3 do return g
    let mut vars : Array FVarId := #[]
    for (_, d) in ← pathConds do
      for f in (collectFVars {} (← instantiateMVars d.type)).fvarIds do
        unless vars.contains f do vars := vars.push f
    let mut κ := mkConst ``Kept.nil
    for f in vars do
      let α ← instantiateMVars (← f.getType)
      if (← getLevel α) == levelOne then κ := mkApp3 (mkConst ``Kept.var) α (mkFVar f) κ
    if κ == t.getArg! 0 && !t0.isMData then return g
    g.replaceTargetDefEq (mkApp3 t.getAppFn κ (t.getArg! 1) (t.getArg! 2))

/-! ## The end of a path -/

/-- The parts of the goal `MapsTo κ (Q x⃗) r`: `Q x⃗` and `r`. -/
def mapsToParts? (t : Expr) : Option (Expr × Expr) :=
  if t.isAppOfArity ``MapsTo 3 then some (t.getArg! 1, t.getArg! 2) else none

/-- The variables of `es`, and of their types, but `Q`, in the order of the context. -/
def closeVars (q : Expr) (es : Array Expr) : MetaM (Array FVarId) := do
  let mut st : CollectFVars.State := {}
  for e in es do st := collectFVars st e
  let mut i := 0
  for _ in [0:100000] do
    if h : i < st.fvarIds.size then
      let d ← st.fvarIds[i].getDecl
      st := collectFVars st (← instantiateMVars d.type)
      i := i + 1
    else break
  let lctx ← getLCtx
  let fvs := st.fvarIds.filter (· != q.fvarId!)
  let ds := (fvs.filterMap lctx.find?).qsort fun a b => a.index < b.index
  return ds.map (·.fvarId)

/-- The end of the path at the goal `g` with the outcome `concl` (over `Q`; `extra`: conditions of the
outcome itself): the case `Q` must have there added to the node (`Leaf`; the same case only once)
and the proof of it for this path. `upTo`: only the conditions up to that time. -/
def leafHyp (seg : MapSeg) (g : MVarId) (kind : LeafKind) (concl : Expr) (events : Array MapEvent)
    (upTo : Option Nat := none) (varsLast : Array Expr := #[]) : MetaM Expr := g.withContext do
  let conds := (← pathConds).filter fun (n, _) => upTo.all (n < ·)
  let concl ← zetaReduce (← instantiateMVars concl)
  let mut types : Array Expr := #[]
  for (_, d) in conds do types := types.push (← zetaReduce (← instantiateMVars d.type))
  let vars ← closeVars seg.q (types.push concl)
  let vars := (vars.map mkFVar).filter (!varsLast.contains ·) ++ varsLast
  let mut body := concl
  for i in [0:conds.size] do
    let j := conds.size - 1 - i
    body := mkForall (Name.mkSimple s!"h{conds[j]!.1}") .default types[j]! body
  let ty ← instantiateMVars (← mkForallFVars vars body)
  if ty.hasExprMVar || (collectFVars {} ty).fvarIds.any (· != seg.q.fvarId!) then
    throwError "contract_map: the end of a path is not closed{indentExpr ty}"
  let args := vars ++ conds.map fun (_, d) => d.toExpr
  -- (`fail`: for the report only, no hypothesis)
  for l in ← seg.leaves.get do
    if l.kind == kind && l.type == ty then
      return match l.hyp with
        | some h => mkAppN (.mvar h) args
        | none => mkConst ``True
  let hyp ← if kind == .fail then pure none else do
    let lctx := (LocalContext.empty).addDecl (← seg.q.fvarId!.getDecl)
    let m ← mkFreshExprMVarAt lctx #[] ty .syntheticOpaque `mapLeaf
    pure (some m.mvarId!)
  let pos ← describePos (← g.getTag)
  seg.leaves.modify (·.push {
    kind, type := ty, hyp, nvars := vars.size, nconds := conds.size, times := conds.map (·.1), events, pos })
  return match hyp with
    | some h => mkAppN (.mvar h) args
    | none => mkConst ``True

/-- The value of the literal integer `e`. -/
def intLitVal? (e : Expr) : MetaM (Option Int) := do
  if let some n := Exec.intLit? e then return some n
  let e ← instantiateMVars e
  if e.isAppOfArity ``Excno.toInt 1 && e.appArg!.isConst then
    let v ← withTransparency .default <| whnf e
    return Exec.intLit? v
  return none

/-- The end of the run in the goal `g` (`MapsTo κ (Q x⃗) r`, `r` a halt): the case of `Q` added
(`leafHyp`) and the goal closed. Whether `g` is the end of a run. -/
def finishMapLeaf (seg : MapSeg) (g : MVarId) (events : Array MapEvent) : TacticM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some (Q, r) := mapsToParts? t | return false
  -- a jump counted at the end changes nothing the run commits
  if r.isAppOfArity ``VmState.haltResult 2 && (r.getArg! 1).isAppOfArity ``VmState.countJump 1 then
    let m ← mkFreshExprSyntheticOpaqueMVar
      (mkApp3 t.getAppFn (t.getArg! 0) Q (mkApp2 r.getAppFn (r.getArg! 0) (r.getArg! 1).appArg!)) (← g.getTag)
    g.assign (← mkAppM ``mapsTo_haltResult_countJump #[m])
    return ← finishHalt m.mvarId! 1
  finishHalt g 0
where
  /-- `finishMapLeaf` once the jumps counted are peeled off. -/
  finishHalt (g : MVarId) (_ : Nat) : TacticM Bool := g.withContext do
    let t ← instantiateMVars (← g.getType)
    let some (Q, r) := mapsToParts? t | return false
    let κ := t.getArg! 0
    let isHaltResult := r.isAppOfArity ``VmState.haltResult 2
    unless isHaltResult || r.isAppOfArity ``StepResult.halt 2 do return false
    let ec := r.getArg! 0
    let st := r.getArg! 1
    let field (f g : Name) : MetaM Expr := do projTerm (← mkAppM f #[← mkAppM g #[st]])
    let committed ← withTransparency .default <| whnf (← field ``CommittedState.committed ``VmState.cstate)
    let ecV? ← intLitVal? ec
    -- does the exit commit (`-1`, `-2`)
    let normal? : Option Bool ← match ecV? with
      | some v => pure (some (v == -1 || v == -2))
      | none => do
        let p := mkNot (← mkOr' (← mkEq ec (toExpr (-1 : Int))) (← mkEq ec (toExpr (-2 : Int))))
        let s ← saveState
        let ok := (← Exec.assertByOmega? (← mkFreshExprSyntheticOpaqueMVar (mkConst ``True)).mvarId! p).isSome
        s.restore
        pure (if ok then some false else none)
    let fail : TacticM Unit := do
      let _ ← leafHyp seg g .fail (mkApp3 Q ec (mkConst ``Cell.empty) (mkConst ``Cell.empty)) events
    let exitProp ← mkOr' (← mkEq ec (toExpr (-1 : Int))) (← mkEq ec (toExpr (-2 : Int)))
    -- the proof of the exit's case, `ec = -1 ∨ ec = -2 → Q ec c4 c5`
    let normalCase : TacticM Expr := do
      if normal? == some false then
        fail
        withLocalDeclD `hex exitProp fun hex => do
          let c4 ← projTerm (← mkAppM ``Regs.c4 #[← mkAppM ``VmState.regs #[st]])
          let c5 ← projTerm (← mkAppM ``Regs.c5 #[← mkAppM ``VmState.regs #[st]])
          let m ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
          let ok ← tryTac m.mvarId! (← `(tactic| (revert $(mkIdent `hex):ident; first | decide | omega))) 20000
          unless ok matches some [] do throwError "contract_map: the exit code {ec}"
          mkLambdaFVars #[hex] (← mkFalseElim (mkApp3 Q ec c4 c5) (← instantiateMVars m))
      else
        let c4 ← projTerm (← mkAppM ``Regs.c4 #[← mkAppM ``VmState.regs #[st]])
        let c5 ← projTerm (← mkAppM ``Regs.c5 #[← mkAppM ``VmState.regs #[st]])
        if normal?.isSome then
          let h ← leafHyp seg g .commit (mkApp3 Q ec c4 c5) events
          withLocalDeclD `hex exitProp fun hex => mkLambdaFVars #[hex] h
        else
          -- an exit code the run does not know: the case has it as a condition
          leafHyp seg g .commit (← mkArrow exitProp (mkApp3 Q ec c4 c5)) events
    if committed.isConstOf ``Bool.false then
      if isHaltResult then
        let h ← normalCase
        g.assign (mkAppN (mkConst ``mapsTo_haltResult) #[κ, Q, ec, st,
          ← mkEqRefl (mkConst ``Bool.false), h])
      else
        -- (`fatal`: the run out of steps, which no run of the compute phase is, its bound being the gas)
        unless ecV? == some 12 do fail
        g.assign (mkApp4 (mkConst ``mapsTo_of_not_committed) κ Q r (← mkEqRefl (mkConst ``Bool.false)))
      return true
    unless committed.isConstOf ``Bool.true do return false
    -- after a `COMMIT`: what was committed stays whatever the exit
    let upTo := (events.filter (·.what == "COMMIT")).back?.map (·.time)
    let k4 ← field ``CommittedState.c4 ``VmState.cstate
    let k5 ← field ``CommittedState.c5 ``VmState.cstate
    let h1 ← withLocalDeclD `exit (mkConst ``Int) fun x => do
      -- (the goal in the context with `x`)
      let m ← mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
      let h ← leafHyp seg m.mvarId! .commit (mkApp3 Q x k4 k5)
        (events.push { time := 0, what := "the state of COMMIT stays", pos := "" }) (upTo := upTo) (varsLast := #[x])
      mkLambdaFVars #[x] h
    if isHaltResult then
      let h ← normalCase
      g.assign (mkAppN (mkConst ``mapsTo_haltResult_committed) #[κ, Q, ec, st, h, h1])
    else
      g.assign (mkAppN (mkConst ``mapsTo_halt_committed) #[κ, Q, ec, st, h1])
    return true
  /-- `a ∨ b`. -/
  mkOr' (a b : Expr) : MetaM Expr := pure (mkApp2 (mkConst ``Or) a b)

/-- The goal `g` closed as a place the exploration does not go on from, for the reason `why`: the
case "the run commits what it commits from here". -/
def unmappedLeaf (seg : MapSeg) (g : MVarId) (why : String) (events : Array MapEvent) : MetaM Unit :=
  g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some (Q, r) := mapsToParts? t | throwError "contract_map: not a run"
  let κ := t.getArg! 0
  let st ← mkAppM ``StepResult.state #[r]
  let cst ← mkAppM ``VmState.cstate #[st]
  let hc ← mkEq (← mkAppM ``CommittedState.committed #[cst]) (mkConst ``Bool.true)
  let concl ← mkArrow hc (mkApp3 Q (← mkAppM ``StepResult.exitCode #[r]) (← mkAppM ``CommittedState.c4 #[cst])
    (← mkAppM ``CommittedState.c5 #[cst]))
  let where_ := (← stuckAt t).getD ""
  let h ← leafHyp seg g (.unmapped (if where_.isEmpty then why else s!"{why}: {where_}")) concl events
  g.assign (mkAppN (mkConst ``mapsTo_of_run) #[κ, Q, r, h])

/-! ## A node finished: its inductive and its theorem -/

/-- The parts of the end of a path `l` of a node with `n` arguments of `Q`: its variables, the
hypotheses of its conditions, the arguments of `Q` there, the terms of its outcome, for `again` the arguments of
`Q` at the head it goes back to, and its body. -/
def viewLeaf {α : Type} [Inhabited α] (n : Nat) (l : Leaf)
    (k : (xs hs pats outs : Array Expr) → (self : Option (Array Expr)) → (body : Expr) → MetaM α) : MetaM α :=
  forallBoundedTelescope l.type (some (l.nvars + l.nconds)) fun fs body => do
    let xs := fs.extract 0 l.nvars
    let hs := fs.extract l.nvars fs.size
    let parts (e : Expr) := (e.getAppArgs.extract 0 n, e.getAppArgs.extract n e.getAppNumArgs)
    match l.kind with
    | .call _ => forallBoundedTelescope body (some 4) fun es concl => do
        let h ← inferType es[3]!
        k xs hs (parts concl).1 (h.getAppArgs.extract 0 (h.getAppNumArgs - 3)) none body
    | .again => forallBoundedTelescope body (some 4) fun es concl => do
        let h ← inferType es[3]!
        k xs hs (parts concl).1 #[] (some (parts h).1) body
    | _ => forallTelescope body fun es concl => do
        let mut outs := (parts concl).2
        for e in es do outs := outs.push (← inferType e)
        k xs hs (parts concl).1 outs none body

/-- Which arguments of `Q` a node keeps: those a condition or an outcome of one of its paths depends
on (`noise`: arguments no report shows). -/
def neededParams (n : Nat) (noise : Array Bool) (leaves : Array Leaf) : MetaM (Array Bool) := do
  let mut kept : Array Bool := .replicate n false
  for _ in [0:n + 1] do
    let before := kept
    for l in leaves do
      kept ← viewLeaf n l fun xs hs pats outs self _ => do
        let mut kept := kept
        let mut es := outs
        for h in hs do es := es.push (← inferType h)
        for j in [0:n] do
          if kept[j]! then
            unless pats[j]!.isFVar do es := es.push pats[j]!
            if let some s := self then es := es.push s[j]!
        let used := (es.foldl collectFVars {}).fvarSet
        for j in [0:n] do
          if kept[j]! then continue
          let p := pats[j]!
          if p.isFVar && xs.contains p then
            if used.contains p.fvarId! then kept := kept.set! j true
          else
            let fvs := (collectFVars {} p).fvarIds
            if fvs.any used.contains || (fvs.isEmpty && !noise[j]!) then kept := kept.set! j true
        return kept
    if kept == before then break
  return kept

/-- What puts the inductive in the place of `Q` and its constructors in that of the hypotheses. -/
structure Plug where
  q : FVarId
  qval : Expr
  hyps : Std.HashMap MVarId Expr

/-- `e` with `Q` replaced (`Plug`), applications reduced. -/
def Plug.apply (p : Plug) (e : Expr) : Expr :=
  e.replace fun t =>
    match t.getAppFn with
    | .fvar f => if f == p.q then some (p.qval.beta t.getAppArgs) else none
    | _ => none

/-- The inductive `name` of the paths found in a node: the arguments `params` of `Q` it keeps
(`neededParams`, or those of `forced`) its parameters (the last `nloop`, the variables of a loop, its
indices), one constructor `p1`, `p2`, ... per end of a path. An argument of `Q` that is not a variable
on a path is an equation there. Returns the node (its theorem not yet), and what to put in the
place of `Q` and the hypotheses. -/
def finishNode (seg : MapSeg) (name : Name) (params : Array Expr) (forced : Option (Array Expr)) (nloop : Nat)
    (pos : String) : MetaM (MapNode × Plug) := do
  let n := params.size
  let leaves ← seg.leaves.get
  let mut noise : Array Bool := #[]
  for p in params do noise := noise.push (← isNoiseVar (← p.fvarId!.getDecl))
  let kept ← match forced with
    | some f => pure (params.map f.contains)
    | none => neededParams n noise leaves
  let idxOf := (Array.range n).filter (kept[·]!)
  let pIdx := idxOf.filter (· < n - nloop)
  let lIdx := idxOf.filter (· ≥ n - nloop)
  let outTy := mkForall `exit .default (mkConst ``Int) (mkForall `c4 .default (mkConst ``Cell)
    (mkForall `c5 .default (mkConst ``Cell) (mkSort levelZero)))
  let keptParams := idxOf.map (params[·]!)
  let indTy ← mkForallFVars keptParams outTy
  let indTy ← instantiateMVars indTy
  if indTy.hasFVar then throwError "contract_map: a parameter whose type is not closed"
  let node := mkConst name
  let mut ctors : List Constructor := []
  let mut out : Array NodeLeaf := #[]
  let mut hyps : Std.HashMap MVarId Expr := {}
  let mut k := 0
  let pick (a : Array Expr) (ix : Array Nat) := ix.map (a[·]!)
  -- `Q x⃗` as the inductive applied to the arguments it keeps
  let qval ← mkLambdaFVars params (mkAppN node keptParams)
  for l in leaves do
    let isFail := l.kind == .fail
    let ctor := if isFail then .anonymous else name ++ Name.mkSimple s!"p{k + 1}"
    let (ty, nv, nc, times, hv) ← viewLeaf n l fun xs hs pats outs self body => do
      -- the parameters: a variable of the path itself, or a new one with an equation
      let decls ← pIdx.mapM fun j => do
        let d ← params[j]!.fvarId!.getDecl
        return (d.userName.eraseMacroScopes, fun (_ : Array Expr) => (pure d.type : MetaM Expr))
      withLocalDeclsD decls fun ys => do
        let mut leading : Array Expr := #[]
        let mut eqs : Array (Name × Expr) := #[]
        let mut eqVals : Array Expr := #[]
        for (j, i) in pIdx.zipIdx do
          let p := pats[j]!
          if p.isFVar && xs.contains p && !leading.contains p then leading := leading.push p
          else
            leading := leading.push ys[i]!
            eqs := eqs.push (← ys[i]!.fvarId!.getUserName, ← mkEq ys[i]! p)
            eqVals := eqVals.push (← mkEqRefl p)
        -- the other variables the conditions or the outcome need
        let mut es := outs ++ eqs.map (·.2) ++ pick pats lIdx
        for h in hs do es := es.push (← inferType h)
        if let some s := self then es := es ++ pick s idxOf
        let used ← closeVars seg.q es
        let rest := xs.filter fun x => used.contains x.fvarId! && !leading.contains x
        let plug : Plug := { q := seg.q.fvarId!, qval, hyps := {} }
        let body := plug.apply body
        -- the parameters of the conclusion written as the parameters
        let body ← if eqs.isEmpty then pure body else do
          -- (the conclusion only: the outcome keeps the path's terms)
          let old := mkAppN node (pick pats pIdx)
          let new := mkAppN node leading
          pure (body.replace fun t =>
            if t.isAppOf name && t.getAppNumArgs ≥ pIdx.size && t.getAppArgs.extract 0 pIdx.size == old.getAppArgs
            then some (mkAppN new (t.getAppArgs.extract pIdx.size t.getAppNumArgs)) else none)
        let mut b := body
        for i in [0:hs.size] do
          let h := hs[hs.size - 1 - i]!
          b := mkForall (← h.fvarId!.getUserName) .default (← inferType h) b
        for i in [0:eqs.size] do
          let (nm, e) := eqs[eqs.size - 1 - i]!
          b := mkForall (Name.mkSimple s!"h_{nm}") .default e b
        let ty ← instantiateMVars (← mkForallFVars (leading ++ rest) b)
        let vals := pick pats pIdx
        let hv ← mkLambdaFVars (xs ++ hs) (mkAppN (mkConst ctor) (vals ++ rest ++ eqVals ++ hs))
        let times : Array (Option Nat) := (eqs.map fun _ => none) ++ l.times.map some
        return (ty, rest.size, eqs.size + hs.size, times, hv)
    if ty.hasFVar || ty.hasExprMVar then throwError "contract_map: a constructor is not closed{indentExpr ty}"
    out := out.push { kind := l.kind, ctor, type := ty, nvars := nv, nconds := nc, times, events := l.events,
                      pos := l.pos }
    unless isFail do
      ctors := ctors ++ [{ name := ctor, type := ty }]
      k := k + 1
      if let some h := l.hyp then hyps := hyps.insert h hv
  addDecl (.inductDecl [] pIdx.size [{ name, type := indTy, ctors }] false)
  mkRecOn name
  mkCasesOn name
  let names ← keptParams.mapM fun p => return (← p.fvarId!.getUserName).eraseMacroScopes
  let nodeInfo : MapNode := {
    name, thm := .anonymous, params := names, nparams := pIdx.size, nidx := lIdx.size, loop := nloop > 0 || seg.loop.isSome,
    leaves := out, pos }
  return (nodeInfo, { q := seg.q.fvarId!, qval, hyps })

/-- The proof `pf` of `ty` in a node, with the inductive in the place of `Q`, as a theorem
(`mkAuxTheorem`: over the variables and hypotheses it uses, checked by the kernel). -/
def nodeTheorem (plug : Plug) (ty pf : Expr) : MetaM Expr := do
  -- (assigned, not replaced in the proof: a metavariable with an open part in its value is not instantiated)
  for (h, v) in plug.hyps do h.assign v
  let pf ← instantiateMVars pf
  let ty := plug.apply (← instantiateMVars ty)
  let pf := plug.apply pf
  if pf.hasExprMVar then
    let left ← getMVarsNoDelayed pf
    let msgs ← left.mapM fun m => return m!"{(← m.getTag)}: {m}"
    throwError "contract_map: {left.size} parts of the proof left open{MessageData.joinSep msgs.toList "\n"}"
  if (collectFVars {} pf).fvarSet.contains plug.q then throwError "contract_map: `Q` left in the proof"
  mkAuxTheorem ty pf (zetaDelta := true)

/-! ## Cuts -/

/-- The run `r` (`VmState.runWith exec f S`) with its gas, its loaded cells, its counter of steps, its
loaded libraries, its action list and its fuel made variables (with `jumps` its counter of jumps too),
as a function of them, with their values in `r`. -/
def genRun (r : Expr) (fuel : Bool := true) (jumps : Bool := false) : MetaM (Expr × Array Expr) := do
  let exec := r.getArg! 0
  let f := r.getArg! 1
  let S := r.getArg! 2
  unless S.isAppOfArity ``VmState.mk 20 do throwError "contract_map: the state is not written out"
  let fields := getStructureFields (← getEnv) ``VmState
  let idx (n : Name) : MetaM Nat := do
    let some i := fields.idxOf? n | throwError "contract_map: no field {n}"
    return i
  let args := S.getAppArgs
  let iRegs ← idx `regs
  let regs := args[iRegs]!
  unless regs.isAppOfArity ``Regs.mk 7 do throwError "contract_map: the registers are not written out"
  let mut names : Array Name := #[]
  let mut vals : Array Expr := #[]
  let mut at_ : Array (Option Nat) := #[]
  for (n, nm) in [(`gas, `gas), (`loadedCells, `loaded), (`steps, `steps), (`loadedLibraries, `loadedLibraries)] ++
      (if jumps then [(`chainJumps, `jumps)] else []) do
    let i ← idx n
    -- (a variable already: as it is; at the head of a loop, whose rounds change it, a variable of the head)
    unless args[i]!.isFVar && !jumps do
      names := names.push nm; vals := vals.push args[i]!; at_ := at_.push (some i)
  let c5 := regs.getArg! 5
  let genC5 := !c5.isFVar || jumps
  if genC5 then names := names.push `acts; vals := vals.push c5; at_ := at_.push none
  if fuel then names := names.push `fuel; vals := vals.push f
  let decls ← names.zip vals |>.mapM fun (n, v) => do
    let ty ← inferType v
    return (n, fun (_ : Array Expr) => (pure ty : MetaM Expr))
  let lam ← withLocalDeclsD decls fun xs => do
    let mut a := args
    let mut rg := regs
    for (o, j) in at_.zipIdx do
      match o with
      | some i => a := a.set! i xs[j]!
      | none => rg := mkAppN regs.getAppFn (regs.getAppArgs.set! 5 xs[j]!)
    a := a.set! iRegs rg
    let mut S' := mkAppN S.getAppFn a
    -- the gas and the loaded cells wherever they are (a term of the gas before)
    for (o, j) in at_.zipIdx do
      if o.isSome && (names[j]! == `gas || names[j]! == `loaded) then
        let v := vals[j]!
        S' := S'.replace fun t => if t == v then some xs[j]! else none
    mkLambdaFVars xs (mkApp3 r.getAppFn exec (if fuel then xs.back! else f) S')
  return (lam, vals)

/-- The hypotheses of the context `g` that a node does not need cleared (about the gas, about runs),
the conditions of the path before it kept as known (`outerName`). -/
def nodeContext (g : MVarId) : MetaM MVarId := do
  let clear ← g.withContext do
    let mut clear := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      unless ← isProp ty do continue
      if (condTime? d.userName).isSome || d.userName == outerName then continue
      if ← isNoise ty then clear := clear.push d.fvarId
    return clear
  let g ← g.tryClearMany clear
  let mut lctx := (← g.getDecl).lctx
  for d in lctx do
    if (condTime? d.userName).isSome then lctx := lctx.setUserName d.fvarId outerName
  let m ← withLCtx lctx (← g.getDecl).localInstances do
    mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
  g.assign m
  return m.mvarId!

/-- The theorem `thm` of a node applied to the run `r` of the goal's context: its run unified with `r`
(reducible), its hypotheses found in the context (as `reuseCut`). Its proof and the node applied. -/
def useNode? (thm : Name) (r : Expr) (side : Bool := false) : TacticM (Option (Expr × Expr)) := do
  let s ← saveState
  try
    let c := mkConst thm
    let (ms, _, concl) ← forallMetaTelescope (← inferType c)
    let some (Qn, r') := mapsToParts? concl | throwError "contract_map: a node's theorem"
    unless ← withReducible (isDefEq r' r) do throwError "contract_map: another run"
    for m in ms do
      if ← m.mvarId!.isAssigned then continue
      let mty ← instantiateMVars (← inferType m)
      unless ← isProp mty do continue
      let mut found := false
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let s1 ← saveState
        if ← withReducible (isDefEq mty d.type) then
          m.mvarId!.assign d.toExpr
          found := true
          break
        s1.restore
      if !found && side then
        found := (← tryTac m.mvarId! (← `(tactic| first | omega | decide)) 20000) matches some []
      unless found do throwError "contract_map: a hypothesis {← ppExpr mty}"
    for m in ms do
      if ← m.mvarId!.isAssigned then continue
      let mty ← instantiateMVars (← inferType m)
      let some v ← observing? (mkAppOptM ``Inhabited.default #[mty, none])
        | throwError "contract_map: a variable {← ppExpr mty}"
      m.mvarId!.assign v
    let pf ← instantiateMVars (mkAppN c ms)
    if pf.hasExprMVar then throwError "contract_map: left"
    return some (pf, ← instantiateMVars Qn)
  catch _ =>
    s.restore
    return none

/-- The goal `g` (`MapsTo κ (Q x⃗) r`) closed by `pf : MapsTo _ (N args) r`, with the case "the rest is
one of the node `N`" added to `Q`. -/
def callLeaf (seg : MapSeg) (g : MVarId) (pf Qn : Expr) (kind : LeafKind) (events : Array MapEvent) : MetaM Unit :=
  g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some (Q, r) := mapsToParts? t | throwError "contract_map: not a run"
  let concl ← withLocalDeclD `exit (mkConst ``Int) fun e => withLocalDeclD `c4 (mkConst ``Cell) fun a =>
    withLocalDeclD `c5 (mkConst ``Cell) fun b => do
      mkForallFVars #[e, a, b] (mkForall `rest .default (Qn.beta #[e, a, b]) (mkApp3 Q e a b))
  let h ← leafHyp seg g kind concl events
  let some (_, _) := mapsToParts? (← instantiateMVars (← inferType pf)) | throwError "contract_map: a node"
  let κ' := (← instantiateMVars (← inferType pf)).getArg! 0
  g.assign (mkAppN (mkConst ``MapsTo.mono) #[κ', t.getArg! 0, Qn, Q, r, pf, h])

/-- Whether the state of the run holds a loop's continuation. -/
def holdsLoop (r : Expr) : Bool :=
  (r.find? fun x =>
    x.isAppOf ``Continuation.whileCond || x.isAppOf ``Continuation.whileBody ||
    x.isAppOf ``Continuation.untilBody || x.isAppOf ``Continuation.repeatBody ||
    x.isAppOf ``Continuation.againBody).isSome

/-- A new name `ns.n1`, `ns.n2`, ... of a node. -/
def newNodeName (memo : MapMemo) : MetaM Name := do
  let k := (← memo.nodes.get).size
  let mut i := k + 1
  for _ in [0:100000] do
    let nm := memo.ns ++ Name.mkSimple s!"n{i}"
    unless (← getEnv).contains nm do return nm
    i := i + 1
  throwError "contract_map: no name for a node"

/-- What runs the paths of a node: its segment, the goals, the code position of its start. -/
abbrev Sub := MapSeg → List MVarId → (first : Bool) → Option UInt64 → TacticM Unit

/-- A node explored: the goal `MapsTo ∅ (Q x⃗) r` for a new variable `Q` of the variables `x⃗` of the
run `r`, its paths by `sub`, its inductive and its theorem. The proof (the theorem applied) and the
node applied to its arguments. -/
def exploreNode (memo : MapMemo) (r : Expr) (sub : Sub) (tag : Name) (root : Option UInt64) :
    TacticM (Expr × Expr) := do
  let vars ← closeVars (mkFVar ⟨`none⟩) #[r]
  let params := vars.map mkFVar
  let outTy := mkForall `exit .default (mkConst ``Int) (mkForall `c4 .default (mkConst ``Cell)
    (mkForall `c5 .default (mkConst ``Cell) (mkSort levelZero)))
  let qTy ← instantiateMVars (← mkForallFVars params outTy)
  if qTy.hasFVar then throwError "contract_map: a variable whose type is not closed"
  withLocalDeclD `Q qTy fun q => do
    let ty := mkApp3 (mkConst ``MapsTo) (mkConst ``Kept.nil) (mkAppN q params) r
    let m ← mkFreshExprSyntheticOpaqueMVar ty tag
    let g ← nodeContext m.mvarId!
    let seg : MapSeg := { q, leaves := ← IO.mkRef #[], widen := ← IO.mkRef none }
    sub seg [g] false root
    let name ← newNodeName memo
    let pos ← describePos tag
    let (node, plug) ← finishNode seg name params none 0 pos
    let thm ← nodeTheorem plug ty m
    memo.nodes.modify (·.push { node with thm := thm.getAppFn.constName! })
    return (thm, plug.apply (mkAppN q params))

/-- The run `r` of the goal `g` (`key`, `h`: with its variables abstracted) closed by the node of an earlier
path that met here, if there is one. -/
def reuseNode (memo : MapMemo) (seg : MapSeg) (g : MVarId) (events : Array MapEvent) (r key : Expr)
    (h : UInt64) : TacticM Bool := g.withContext do
  for (k, thm) in (← memo.thms.get).getD h #[] do
    if k == key then
      if let some (pf, Qn) ← useNode? thm r (side := true) then
        memo.hits.modify (· + 1)
        callLeaf seg g pf Qn (.call Qn.getAppFn.constName!) events
        progressLine s!"a cut at {← describePos (← g.getTag)}: the node {Qn.getAppFn.constName!} again"
        return true
  return false

/-- Cuts the path at the goal `g`: the rest of its run as a node (`exploreNode`), of an earlier path
that met here if there is one (`useNode?`), and the case of `Q` "the rest is one of the node". -/
def cutNode (memo : MapMemo) (seg : MapSeg) (g : MVarId) (events : Array MapEvent) (sub : Sub)
    (root : Option UInt64) : TacticM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some (_, r) := mapsToParts? t | throwError "contract_map: not a run"
  let (lam, vals) ← genRun r
  let (key, h) ← lambdaTelescope lam fun _ body => cutKey body
  if ← reuseNode memo seg g events r key h then return
  let mctx0 ← getMCtx
  let (pfLam, qLam) ← lambdaTelescope lam fun xs body => do
    let (pf, Qn) ← exploreNode memo body sub (← g.getTag) root
    return (← mkLambdaFVars xs pf, ← mkLambdaFVars xs Qn)
  setMCtx mctx0
  let some thm ← lambdaTelescope pfLam fun _ b => return b.getAppFn.constName?
    | throwError "contract_map: a node's theorem"
  memo.thms.modify fun m => m.insert h ((m.getD h #[]).push (key, thm))
  let Qn := qLam.beta vals
  callLeaf seg g (pfLam.beta vals) Qn (.call Qn.getAppFn.constName!) events
  progressLine s!"a cut at {← describePos (← g.getTag)}: the node {Qn.getAppFn.constName!} made"

/-! ## Loops -/

/-- Whether the run `r` (`VmState.runWith exec f S`) is at the head of a loop (`vm_not_at_loop_head`). -/
def atLoopHead (r : Expr) : MetaM Bool := do
  let S := r.getArg! 2
  let cc ← whnfCore (← whnfR (← mkAppM ``VmState.cc #[S]))
  let c0 ← whnfCore (← whnfR (← mkAppM ``Regs.c0 #[← mkAppM ``VmState.regs #[S]]))
  let looped? : Option Expr :=
    if c0.isAppOfArity ``Continuation.whileCond 3 then some (c0.getArg! 0)
    else if c0.isAppOfArity ``Continuation.untilBody 2 then some (c0.getArg! 0)
    else if c0.isAppOfArity ``Continuation.repeatBody 3 then some (c0.getArg! 0)
    else if c0.isAppOfArity ``Continuation.againBody 1 then some (c0.getArg! 0)
    else none
  match looped? with
  | some k => withReducible (isDefEq k cc)
  | none => return false

/-- The types of the parts of a state that a loop may change (`antiUnify`). -/
def loopHoleTypes : List Name :=
  [``Nat, ``Int, ``Bool, ``Cell, ``Slice, ``Builder, ``Value, ``IntVal, ``GasLimits]

/-- The state `a` (over the variables `xs`) with the parts where it differs from `b` made new unknowns
(metavariables, collected with the pair they stand for): the same constructors, the same terms, a new unknown elsewhere if its
type is that of a value (`loopHoleTypes`, an array of bytes or bits). Fails where the shapes differ (a continuation,
a stack of another size). -/
def antiUnify (xs : Array Expr) : (depth : Nat) → (a b : Expr) → (name : Name) →
    StateRefT (Array (Expr × Expr × Expr)) MetaM Expr
  | 0, _, _, _ => throwError "contract_map: too deep"
  | depth + 1, a, b, name => do
    if a == b || xs.contains a then return a
    let env ← getEnv
    if let (.const f _, .const f' _) := (a.getAppFn, b.getAppFn) then
      if f == f' && a.getAppNumArgs == b.getAppNumArgs &&
          (env.isConstructor f || f == ``Array.push || f == ``List.toArray) then
        let mut args := #[]
        for ((x, y), i) in (a.getAppArgs.zip b.getAppArgs).zipIdx do
          -- the names a report shows: the position of a slice, the action list
          let nm := if f == ``Slice.mk && i == 1 then `pos else if f == ``Slice.mk && i == 2 then `ref
            else if f == ``Regs.mk && i == 5 then `acts else if f == ``Regs.mk && i == 4 then `newData else `x
          args := args.push (← antiUnify xs depth x y nm)
        return mkAppN a.getAppFn args
    if ← withReducible (isDefEq a b) then return a
    if let some (_, _, u) := (← get).find? fun (x, y, _) => x == a && y == b then return u
    let ty ← instantiateMVars (← inferType a)
    let ok := match ty.getAppFn with
      | .const n _ => loopHoleTypes.contains n || (n == ``Array &&
          (ty.appArg!.isConstOf ``UInt8 || ty.appArg!.isConstOf ``Bool ||
            (ty.appArg!.isAppOfArity ``Array 1 && !ty.appArg!.appArg!.isConstOf ``Value))) || n == ``BitString
      | _ => false
    unless ok && !ty.hasFVar do
      let short (e : Expr) : MetaM String := do
        let t := toString (← ppExpr e)
        return (" ".intercalate ((t.split Char.isWhitespace).filter (· ≠ ""))).take 160
      throwError "the state at its head changes its shape: `{← short a}`, then `{← short b}`"
    let u ← mkFreshExprMVar ty (userName := name)
    modify (·.push (a, b, u))
    return u

/-- The side conditions of a loop's hypothesis: the steps left, the bound of the jump counter. -/
def loopSide (m : MVarId) : TacticM Bool := do
  let gs ← tryTac m (← `(tactic| first | assumption | omega | decide | (simp only [freeNestedContJump] at *; omega))) 50000
  return gs matches some []

/-- The `i`-th binder of the function `e` named `n`. -/
def renameBinder (e : Expr) : (i : Nat) → (n : Name) → Expr
  | 0, n => match e with
    | .lam _ t b bi => .lam n t b bi
    | e => e
  | i + 1, n => match e with
    | .lam m t b bi => .lam m t (renameBinder b i n) bi
    | e => e

/-- The run `r` is back at the head of the loop of its node: by the hypothesis `ih` of the loop, with
the case "again, from this state"; if its state is not one of the head's over its variables, the more
general head is noted (`MapSeg.widen`) and the node is explored again. Whether it is this loop's
head. -/
def againLeaf (seg : MapSeg) (g : MVarId) (events : Array MapEvent) : TacticM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some (_, r) := mapsToParts? t | return false
  let some ih := (← getLCtx).findFromUserName? `ih | return false
  let s ← saveState
  let (ms, _, concl) ← forallMetaTelescope (← instantiateMVars ih.type)
  let some (Qn, r') := mapsToParts? concl | return false
  if ← withReducible (isDefEq r' r) then
    let mut ok := true
    for m in ms do
      if ← m.mvarId!.isAssigned then continue
      if ← isProp (← inferType m) then ok := ok && (← loopSide m.mvarId!) else ok := false
    if ok then
      callLeaf seg g (← instantiateMVars (mkAppN ih.toExpr ms)) (← instantiateMVars Qn) .again events
      return true
  s.restore
  -- the head of this loop with other parts: the more general head
  let some (lam, _) := seg.loop | return false
  let S' := r.getArg! 2
  let r? ← lambdaTelescope lam fun xs body => do
    let S := body.getArg! 2
    let cc ← whnfR (← mkAppM ``VmState.cc #[S])
    let cc' ← whnfR (← mkAppM ``VmState.cc #[S'])
    unless ← withReducible (isDefEq cc cc') do return none
    let (P, st) ← (antiUnify xs 100000 S S' `x).run #[]
    if st.isEmpty then throwError "contract_map: a loop's head"
    let us := st.map (·.2.2)
    let body' := mkApp3 body.getAppFn (body.getArg! 0) (body.getArg! 1) P
    let olds := xs.filter fun x => P.containsFVar x.fvarId!
    let lam ← instantiateMVars (← mkLambdaFVars (olds ++ us) body')
    -- each variable a name of its own
    let mut names : Array Name := #[]
    for x in olds do names := names.push (← x.fvarId!.getUserName)
    for u in us do
      let n := (← u.mvarId!.getDecl).userName
      let mut m := n
      for i in [2:100] do
        if names.contains m then m := n.appendIndexAfter i else break
      names := names.push m
    return some (names.zipIdx.foldl (fun e (n, i) => renameBinder e i n) lam)
  let some lam' := r? | return false
  seg.widen.set (some lam')
  return true

/-- The run at the head of a loop as a node that refers to itself (see the module docstring): the
head over its variables (first the gas, the counters and the action list), its paths by `sub` with the hypothesis `ih` of
the induction on the steps left, explored again with a more general head as long as the run comes
back with a state that is none of them. -/
def loopNode (memo : MapMemo) (seg : MapSeg) (g : MVarId) (events : Array MapEvent) (sub : Sub)
    (root : Option UInt64) : TacticM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some (_, r) := mapsToParts? t | throwError "contract_map: not a run"
  let (lamF, _) ← genRun r (jumps := true)
  let (key, h) ← lambdaTelescope lamF fun _ body => cutKey body
  if ← reuseNode memo seg g events r key h then return
  let (lam0, _) ← genRun r (fuel := false) (jumps := true)
  let mut lam := lam0
  let tag ← g.getTag
  for _ in [0:24] do
    let mctx0 ← getMCtx
    let res ← lambdaTelescope lam fun xs body => do
      let exec := body.getArg! 0
      let S := body.getArg! 2
      let vars := (← closeVars (mkFVar ⟨`none⟩) (#[S] ++ xs)).map mkFVar
      let params := vars.filter (!xs.contains ·) ++ xs
      let outTy := mkForall `exit .default (mkConst ``Int) (mkForall `c4 .default (mkConst ``Cell)
        (mkForall `c5 .default (mkConst ``Cell) (mkSort levelZero)))
      let qTy ← instantiateMVars (← mkForallFVars params outTy)
      if qTy.hasFVar then throwError "contract_map: a variable whose type is not closed"
      let jumps? ← xs.findM? fun x => return (← x.fvarId!.getUserName) == `jumps
      withLocalDeclD `Q qTy fun q => do
        -- `P n`: every run of `n` steps from a state of the head
        let stmt (n : Expr) : MetaM Expr := do
          let b := mkApp3 (mkConst ``MapsTo) (mkConst ``Kept.nil) (mkAppN q params) (mkApp3 body.getAppFn exec n S)
          let b ← match jumps? with
            | some x => mkArrow (← mkAppM ``LT.lt #[x, mkConst ``freeNestedContJump]) b
            | none => pure b
          mkForallFVars xs b
        let nat := mkConst ``Nat
        let P ← withLocalDeclD `n nat fun n => do mkLambdaFVars #[n] (← stmt n)
        let hTy ← withLocalDeclD `n nat fun n => do
          let ihTy ← withLocalDeclD `m nat fun m => do
            mkForallFVars #[m] (← mkArrow (← mkAppM ``LT.lt #[m, n]) (← stmt m))
          mkForallFVars #[n] (mkForall `ih .default ihTy (← stmt n))
        let hm ← mkFreshExprSyntheticOpaqueMVar hTy tag
        let (_, g1) ← (← nodeContext hm.mvarId!).introNP (2 + xs.size)
        let g1 ← if jumps?.isSome then pure (← g1.introN 1 [`hjumps]).2 else pure g1
        let seg' : MapSeg := {
          q, leaves := ← IO.mkRef #[], loop := some (lam, xs), widen := ← IO.mkRef none }
        sub seg' [g1] true root
        if let some lam' ← seg'.widen.get then return .inr lam'
        let name ← newNodeName memo
        let pos ← describePos tag
        let (node, plug) ← finishNode seg' name params none xs.size pos
        let (ty, pf) ← withLocalDeclD `fuel nat fun n => do
          return (← mkForallFVars #[n] (← stmt n),
            ← mkLambdaFVars #[n] (mkApp3 (mkConst ``fuel_rec) P hm n))
        let thm ← nodeTheorem plug ty pf
        memo.nodes.modify (·.push { node with thm := thm.getAppFn.constName! })
        return .inl thm.getAppFn.constName!
    setMCtx mctx0
    match (res : Name ⊕ Expr) with
    | .inr lam' =>
      progressLine s!"the loop at {← describePos tag}: its head made more general"
      lam := lam'
    | .inl thm =>
      memo.thms.modify fun m => m.insert h ((m.getD h #[]).push (key, thm))
      let some (pf, Qn) ← useNode? thm r (side := true) | throwError "contract_map: the node of a loop does not apply"
      callLeaf seg g pf Qn (.call Qn.getAppFn.constName!) events
      progressLine s!"the loop at {← describePos tag}: the node {Qn.getAppFn.constName!} made"
      return
  throwError "contract_map: the head of the loop does not settle"

/-! ## The exploration -/

/-- The instructions a report names on a path. -/
def eventOf? : Instr → Option String
  | .tonEnvOp .accept => some "ACCEPT"
  | .tonEnvOp .setGasLimit => some "SETGASLIMIT"
  | .tonEnvOp .commit => some "COMMIT"
  | .tonEnvOp .setCode => some "SETCODE"
  -- what the run does with the gas it reads is not in the conditions
  | .tonEnvOp .gasConsumed => some "GASCONSUMED"
  | _ => none

/-- Every path from the goals `goals` of the node `seg` to its end (see the module docstring), a step at a time
(`step`, the first from a loop head `loopStep`), cut every `cut` steps and where another path was, at
most `depth` nodes deep. `first`: the goals are at the head of the node's loop. `root`: the code position of the
node. -/
def exploreMap (memo : MapMemo) (step loopStep : TSyntax `tactic) (cut : Nat) (stepHb : Nat) : (depth : Nat) → Sub
  | depth, seg, goals, first, root => do
    let mut work : Array (MVarId × Nat × Array MapEvent × Bool) :=
      goals.toArray.reverse.map (·, 0, #[], first)
    let progress := check.progress.get (← getOptions)
    let t0 ← IO.monoMsNow
    for i in [0:100000000] do
      let some (g, n, events, first) := work.back? | break
      work := work.pop
      if (← seg.widen.get).isSome then break
      if ← g.isAssigned then continue
      let t ← instantiateMVars (← g.getType)
      let some (_, r) := mapsToParts? t
        | throwError "contract_map: a goal that is not a run at {← describePos (← g.getTag)}\n{g}"
      let isRun := (t.find? fun x => x.isAppOfArity ``VmState.runWith 3 || x.isAppOfArity ``VmState.runCont 3).isSome
      if progress then
        progressLine s!"{(← IO.monoMsNow) - t0} ms, step {i}, depth {depth}, {work.size + 1} open: \
          {← describePos (← g.getTag)}"
      unless isRun do
        unless ← finishMapLeaf seg g events do unmappedLeaf seg g "the end of the run is not a halt" events
        continue
      -- an exception that ends the run with nothing committed
      if isDeadRun r then
        let x := ((r.getArg! 2).getArg! 2).getArg! 1
        if (← tryTac g (← `(tactic| check_dead)) stepHb) matches some [] then
          let _ ← g.withContext do
            -- (the goal is closed: the case for the report, from its context)
            let m ← mkFreshExprSyntheticOpaqueMVar t (← g.getTag)
            leafHyp seg m.mvarId! .fail (mkApp3 (t.getArg! 1) x (mkConst ``Cell.empty) (mkConst ``Cell.empty)) events
          continue
      let clean := r.isAppOfArity ``VmState.runWith 3
      -- loops
      let atHead ← if clean && !first then g.withContext (atLoopHead r) else pure false
      if atHead then
        if seg.loop.isSome then
          let s ← saveState
          let done ← try againLeaf seg g events catch ex => do
            s.restore
            unmappedLeaf seg g s!"a loop whose state does not settle ({← ex.toMessageData.toString})" events
            pure true
          unless done do unmappedLeaf seg g "a loop inside a loop" events
        else
          match depth with
          | d + 1 =>
            let s ← saveState
            try loopNode memo seg g events (exploreMap memo step loopStep cut stepHb d) none
            catch ex =>
              s.restore
              unmappedLeaf seg g s!"a loop ({← ex.toMessageData.toString})" events
          | 0 => unmappedLeaf seg g "too many loops one after another" events
        continue
      -- cuts
      let posKey? ← if cut != 0 then runPosKey? g else pure none
      let positions ← memo.positions.get
      let inLoop := seg.loop.isSome && holdsLoop r
      let mut atJoin := false
      if let some k := posKey? then
        if clean && root != some k && !inLoop && !first then
          let seen := (← memo.visited.get).contains k
          memo.visited.modify (·.insert k)
          atJoin := (n ≥ 1 && positions.contains k) || (n ≥ max 2 (cut / 4) && seen)
      let leftLoop := seg.loop.isSome && !holdsLoop r && clean && !first
      if !inLoop && clean && ((cut != 0 && n ≥ cut) || atJoin || leftLoop) then
        match depth with
        | d + 1 =>
          if let some k := posKey? then memo.positions.modify (·.insert k)
          cutNode memo seg g events (exploreMap memo step loopStep cut stepHb d) posKey?
          continue
        | 0 => pure ()
      -- out of steps
      let b ← memo.budget.get
      if b == 0 then
        unmappedLeaf seg g "the steps of `check.maxSteps` used up" events
        continue
      memo.budget.set (b - 1)
      -- what the step runs, for the report
      let mut events := events
      if clean then
        let pos ← describePos (← g.getTag)
        if let some (instr, _) ← g.withContext (nextInstr? t) then
          if let some w := eventOf? instr then
            -- (the split of the fuel stands at the instruction too)
            let time ← memo.clock.get
            let e : MapEvent := { time, what := w, pos := pos }
            if (r.getArg! 1).isFVar then pure () else events := events.push e
      let old ← g.withContext getLCtx
      match ← tryTac g (if first then loopStep else step) stepHb with
      | some gs =>
        let mut new := #[]
        for g' in gs do
          if ← g'.isAssigned then continue
          new := new.push (← markConds memo.clock old g', n + 1, events, false)
        work := work ++ new.reverse
      | none =>
        if progress then progressLine s!"the run stops here:\n{← ppGoal g}"
        -- with `check.debug`, why each alternative of the step fails
        let hints : Syntax.TSepArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase,
          `Lean.Parser.Tactic.simpLemma] "," := ⟨memo.args⟩
        let hgv := mkIdent `hgv
        debugStep g #[("check_extra_step", ← `(tactic| check_extra_step [$hints,*])),
          ("check_split", ← `(tactic| check_split)),
          ("check_step", ← `(tactic| (vm_not_at_loop_head; check_mark_pos; check_step [$hgv:ident, $hints,*]))),
          ("check_step_simp", ← `(tactic| (vm_has_run; check_step_simp [$hgv:ident, $hints,*])))] stepHb
        unmappedLeaf seg g "an instruction the exploration cannot run, or not within `check.stepHeartbeats`" events

/-! ## The nodes unfolded into paths -/

/-- A path of the finished map: its constructor (`fail`: none), its type `∀ (parameters) (variables and
conditions), outcome`, which binders are conditions with their times, the constructors of the nodes it goes
through. -/
structure MapPath where
  kind : LeafKind
  ctor : Name
  type : Expr
  /-- After the parameters: whether the binder is a condition, and its time. -/
  binders : Array (Bool × Option Nat)
  /-- The conditions (`inl`: the number of the binder) and the events of the path in their order. -/
  trail : Array (Nat ⊕ MapEvent)
  via : Array Name
  pos : String
  deriving Inhabited

/-- The map of the runs of one kind of transaction. -/
structure MapRun where
  /-- Its namespace: `Path`, `complete`, the nodes. -/
  ns : Name
  /-- The parameters of `Path`. -/
  params : Array Name
  /-- The predicate of the paths, `ns.Path`. -/
  path : Name
  root : Name
  /-- Whether the nodes are unfolded into the paths; if not (more than `map.maxPaths`), `ns.Path` is the root node, and every
  node is listed as a loop is. -/
  flat : Bool
  paths : Array MapPath
  nodes : Array MapNode
  steps : Nat
  reused : Nat
  /-- Milliseconds. -/
  time : Nat
  deriving Inhabited

/-- What a path has gathered on its way through the nodes. -/
structure MapAcc where
  fs : Array Expr := #[]
  binders : Array (Bool × Option Nat) := #[]
  trail : Array (Nat ⊕ MapEvent) := #[]
  via : Array Name := #[]

/-- The conditions and the events of an end of a node in their order (the times of one node are of one
clock), the binders of the path counted from `base`. -/
def NodeLeaf.trail (l : NodeLeaf) (base : Nat) : Array (Nat ⊕ MapEvent) := Id.run do
  let mut out : Array (Nat ⊕ MapEvent) := #[]
  let mut evs := l.events.toList
  for i in [0:l.nconds] do
    if let some t := (l.times[i]?).join then
      for _ in [0:evs.length] do
        match evs with
        | e :: rest =>
          if e.time ≤ t && e.time != 0 then
            out := out.push (.inr e)
            evs := rest
          else break
        | [] => break
    out := out.push (.inl (base + l.nvars + i))
  return out ++ evs.toArray.map .inr

/-- What a path has gathered with the end `l` of a node added, its variables and conditions `fs`. -/
def NodeLeaf.acc (l : NodeLeaf) (acc : MapAcc) (fs : Array Expr) : MapAcc :=
  { fs := acc.fs ++ fs
    binders := acc.binders ++ (Array.range fs.size).map fun i =>
      (decide (i ≥ l.nvars), if i ≥ l.nvars then (l.times[i - l.nvars]?).join else none)
    trail := acc.trail ++ l.trail acc.fs.size
    via := if l.ctor.isAnonymous then acc.via else acc.via.push l.ctor }

/-- The node (not a loop) that the end `l` with the outcome `body` goes on in, with its arguments. -/
def NodeLeaf.rest? (l : NodeLeaf) (nodes : Std.HashMap Name MapNode) (body : Expr) :
    MetaM (Option (Name × Array Expr)) := do
  let .call c := l.kind | return none
  unless (nodes[c]?).any (!·.loop) do return none
  let args ← forallBoundedTelescope body (some 4) fun es _ => do
    let h ← inferType es[3]!
    return h.getAppArgs.extract 0 (h.getAppNumArgs - 3)
  return some (c, args)

/-- The ends of the node `name` applied to `args` gone through, one after another: `k` of the path so
far (with the variables and conditions of the end added), the end and its outcome, for every end that
is not another node (not a loop), which is gone through in its place. -/
def walkNode (nodes : Std.HashMap Name MapNode) (k : MapAcc → NodeLeaf → Expr → MetaM Unit) :
    (depth : Nat) → (name : Name) → (args : Array Expr) → MapAcc → MetaM Unit
  | 0, _, _, _ => throwError "contract_map: the nodes are too deep"
  | depth + 1, name, args, acc => do
    let some node := nodes[name]? | throwError "contract_map: no node {name}"
    for l in node.leaves do
      let ty ← instantiateForall l.type (args.extract 0 node.nparams)
      forallBoundedTelescope ty (some (l.nvars + l.nconds)) fun fs body => do
        let acc := l.acc acc fs
        match ← l.rest? nodes body with
        | some (c, args') => walkNode nodes k depth c args' acc
        | none => k acc l body

/-- `body`, the outcome of an end of a node, with the inductive `path` applied to `ps` in the place of
the node in its conclusion. -/
def pathOutcome (path : Name) (ps : Array Expr) (body : Expr) : MetaM Expr :=
  forallTelescope body fun es concl => do
    let a := concl.getAppArgs
    mkForallFVars es (mkAppN (mkConst path) (ps ++ a.extract (a.size - 3) a.size))

/-- Proves that the node `name` applied to `args` is in `path` applied to `ps`: by cases, the ends in
the order of `walkNode`, the constructors of `path` numbered by `count`. -/
def pathProof (nodes : Std.HashMap Name MapNode) (path : Name) (ps : Array Expr) (count : IO.Ref Nat) :
    (depth : Nat) → (name : Name) → (args : Array Expr) → (acc : Array Expr) → MetaM Expr
  | 0, _, _, _ => throwError "contract_map: the nodes are too deep"
  | depth + 1, name, args, acc => do
    let some node := nodes[name]? | throwError "contract_map: no node {name}"
    let int := mkConst ``Int
    let cell := mkConst ``Cell
    withLocalDeclD `exit int fun e => withLocalDeclD `c4 cell fun a => withLocalDeclD `c5 cell fun b =>
      withLocalDeclD `h (mkAppN (mkConst name) (args ++ #[e, a, b])) fun h => do
        let motive ← mkLambdaFVars #[e, a, b, h] (mkAppN (mkConst path) (ps ++ #[e, a, b]))
        let mut minors := #[]
        for l in node.leaves do
          if l.kind == .fail then continue
          let ty ← instantiateForall l.type args
          let minor ← forallBoundedTelescope ty (some (l.nvars + l.nconds)) fun fs body => do
            let sub? := match l.kind with
              | .call c => if (nodes[c]?).any (!·.loop) then some c else none
              | _ => none
            match sub? with
            | some c => forallBoundedTelescope body (some 4) fun es _ => do
                let ht ← inferType es[3]!
                let args' := ht.getAppArgs.extract 0 (ht.getAppNumArgs - 3)
                let p ← pathProof nodes path ps count depth c args' (acc ++ fs)
                mkLambdaFVars (fs ++ es) (p.beta es)
            | none => forallTelescope body fun es _ => do
                let k ← count.modifyGet fun k => (k + 1, k + 1)
                mkLambdaFVars (fs ++ es) (mkAppN (mkConst (path ++ Name.mkSimple s!"p{k}")) (ps ++ acc ++ fs ++ es))
          minors := minors.push minor
        let casesOn := mkCasesOnName name
        let lvls := (← getConstInfo casesOn).levelParams.map fun _ => levelZero
        let pf := mkAppN (mkConst casesOn lvls) (args ++ #[motive, e, a, b, h] ++ minors)
        mkLambdaFVars #[e, a, b, h] pf

/-- The ends of the root node with the nodes in `nodes` that are not loops unfolded, as paths to the predicate `path` over the
parameters `ps`; `none` if there are more than `limit`. `named`: the constructors are to be `path.p1`, ..., else they are
those of the root. -/
def collectPaths (nodes : Std.HashMap Name MapNode) (root path : Name) (ps : Array Expr) (named : Bool)
    (limit : Nat) : MetaM (Option (Array MapPath)) := do
  let out ← IO.mkRef (#[] : Array MapPath)
  let over ← IO.mkRef false
  let count ← IO.mkRef 0
  try
    walkNode nodes (fun acc l body => do
      if (← out.get).size ≥ 20 * limit || (← count.get) ≥ limit then
        over.set true
        throwError "contract_map: more than {limit} paths"
      let ty ← instantiateMVars (← mkForallFVars (ps ++ acc.fs) (← pathOutcome path ps body))
      if ty.hasFVar then throwError "contract_map: a path is not closed"
      let ctor ← if l.kind == .fail then pure Name.anonymous else do
        let k ← count.modifyGet fun k => (k + 1, k + 1)
        pure (if named then path ++ Name.mkSimple s!"p{k}" else l.ctor)
      out.modify (·.push { kind := l.kind, ctor, type := ty, binders := acc.binders, trail := acc.trail,
                           via := acc.via, pos := l.pos })) 1000 root ps {}
  catch ex => unless ← over.get do throw ex
  if ← over.get then return none
  return some (← out.get)

/-- The nodes unfolded into the paths of the run, from the root node: the inductive `path` with a constructor
for each and the proof that the root node is in it, a function of the parameters `ps`. With more than
`map.maxPaths` paths, `none`. -/
def flattenNode (nodes : Std.HashMap Name MapNode) (root path : Name) (ps : Array Expr) :
    MetaM (Option (Array MapPath × Expr)) := do
  let some paths ← collectPaths nodes root path ps true (map.maxPaths.get (← getOptions)) | return none
  let outTy := mkForall `exit .default (mkConst ``Int) (mkForall `c4 .default (mkConst ``Cell)
    (mkForall `c5 .default (mkConst ``Cell) (mkSort levelZero)))
  let indTy ← mkForallFVars ps outTy
  let ctors := paths.toList.filterMap fun p =>
    if p.kind == .fail then none else some ({ name := p.ctor, type := p.type } : Constructor)
  addDecl (.inductDecl [] ps.size [{ name := path, type := indTy, ctors }] false)
  mkRecOn path
  mkCasesOn path
  let pf ← pathProof nodes path ps (← IO.mkRef 0) 1000 root ps #[]
  return some (paths, ← mkLambdaFVars ps pf)

/-- The maps made (`contract_map`), for the report (TvmLean/Proofs/Check/MapReport.lean). -/
initialize mapExt : SimplePersistentEnvExtension MapRun (Array MapRun) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- `contract_map name [hints] keeping x y z := fun (inputs) (hypotheses) => run`: the behaviour map of the
run (a `VmState.runWith` of a state over the inputs, as `ran_case` runs it: a hypothesis `hP` is taken apart, the
hints are those of `tools/contract-check`): the inductive `name.Path` over the inputs `x y z`, a constructor per
path, and the theorem `name.complete`: what the run commits, for every inputs that satisfy the
hypotheses, is an instance of one. -/
syntax (name := contractMap) (docComment)? "contract_map " ident " [" Lean.Parser.Tactic.simpArg,* "]"
  " keeping " ident* " := " term : command

open Command in
@[command_elab contractMap] def elabContractMap : CommandElab := fun stx => do
  match stx with
  | `(command| $[$_doc]? contract_map $nm:ident [$args,*] keeping $ks:ident* := $run) => liftTermElabM do
    let ns := (← getCurrNamespace) ++ nm.getId
    let t0 ← IO.monoMsNow
    let e ← Term.elabTermAndSynthesize run none
    let e ← instantiateMVars e
    let opts ← getOptions
    let maxSteps := check.maxSteps.get opts
    let hb := match check.stepHeartbeats.get opts with | 0 => 400000 | h => h
    let budget0 := if maxSteps == 0 then 1000000000 else maxSteps
    let memo : MapMemo := {
      ns, nodes := ← IO.mkRef #[], thms := ← IO.mkRef {}, positions := ← IO.mkRef {},
      visited := ← IO.mkRef {}, hits := ← IO.mkRef 0, clock := ← IO.mkRef 1, budget := ← IO.mkRef budget0,
      args := args.elemsAndSeps }
    lambdaTelescope e fun xs r => do
      let mut params := #[]
      for x in xs do unless ← isProp (← inferType x) do params := params.push x
      let keep ← ks.mapM fun k => do
        let some x ← params.findM? fun x => return (← x.fvarId!.getUserName).eraseMacroScopes == k.getId
          | throwErrorAt k "contract_map: no input {k.getId}"
        return x
      let outTy := mkForall `exit .default (mkConst ``Int) (mkForall `c4 .default (mkConst ``Cell)
        (mkForall `c5 .default (mkConst ``Cell) (mkSort levelZero)))
      let qTy ← instantiateMVars (← mkForallFVars params outTy)
      if qTy.hasFVar then throwError "contract_map: an input whose type is not closed"
      let mapsTo (Q : Expr) := mkApp3 (mkConst ``MapsTo) (mkConst ``Kept.nil) Q r
      let (node, thm) ← withLocalDeclD `Q qTy fun q => do
        let ty := mapsTo (mkAppN q params)
        let m ← mkFreshExprSyntheticOpaqueMVar ty
        let seg : MapSeg := { q, leaves := ← IO.mkRef #[], widen := ← IO.mkRef none }
        let left ← Tactic.run m.mvarId! <| withEnableInfoTree false do
          let hP := mkIdent `hP
          let hgv := mkIdent `hgv
          evalTactic (← `(tactic| try dsimp only at $hgv:ident))
          -- (the steps take the condition on the global version by its name: a copy is the condition)
          evalTactic (← `(tactic| have $(mkIdent `hgvCond):ident := $hgv))
          if ((← getLCtx).findFromUserName? `hP).isSome then
            evalTactic (← `(tactic| check_destruct $hP [$args,*]))
          evalTactic (← `(tactic| all_goals try simp only [Nat.reducePow] at *))
          evalTactic (← `(tactic| all_goals simp only [TvmLean.Check.start, computePhaseInit, VmState.initial,
            computePhaseStack, TvmLean.Check.tickTockStack, Regs.initial, Option.getD_some, reduceIte, $args,*]))
          let step ← `(tactic| map_one_step [$hgv:ident, $args,*])
          let loopStep ← `(tactic| map_loop_step [$hgv:ident, $args,*])
          let goals ← (← getUnsolvedGoals).mapM fun g => markConds memo.clock .empty g
          exploreMap memo step loopStep (check.cut.get opts) hb 10000 seg goals false none
          setGoals []
        unless left.isEmpty do throwError "contract_map: goals left"
        let (node, plug) ← finishNode seg (ns ++ `root) params (some keep) 0 "the start of the run"
        let thm ← nodeTheorem plug ty m
        return (node, thm)
      let nodes := (← memo.nodes.get).push { node with thm := thm.getAppFn.constName! }
      let table := nodes.foldl (fun t n => t.insert n.name n) ({} : Std.HashMap Name MapNode)
      let path := ns ++ `Path
      let flat? ← flattenNode table (ns ++ `root) path keep
      let rootQ := mkAppN (mkConst (ns ++ `root)) keep
      let Q := mkAppN (mkConst path) keep
      let (paths, nodes, pf) ← match flat? with
        | some (paths, conv) =>
          pure (paths, nodes, mkAppN (mkConst ``MapsTo.mono)
            #[mkConst ``Kept.nil, mkConst ``Kept.nil, rootQ, Q, r, thm, conv.beta keep])
        | none =>
          -- too many paths: the root node by the name `Path`, every node listed by itself
          let ty := (← getConstInfo (ns ++ `root)).type
          addDecl (.defnDecl { name := path, levelParams := [], type := ty, value := mkConst (ns ++ `root),
                               hints := .abbrev, safety := .safe })
          let nodes := nodes.map ({ · with loop := true })
          let table := nodes.foldl (fun t n => t.insert n.name n) ({} : Std.HashMap Name MapNode)
          let some paths ← collectPaths table (ns ++ `root) path keep false 1000000 | throwError "contract_map: the root node"
          pure (paths, nodes.filter (·.name != ns ++ `root), thm)
      let ty := mapsTo Q
      let ty ← instantiateMVars (← mkForallFVars xs ty)
      let pf ← instantiateMVars (← mkLambdaFVars xs pf)
      addDecl (.thmDecl { name := ns ++ `complete, levelParams := [], type := ty, value := pf })
      let t1 ← IO.monoMsNow
      let steps := budget0 - (← memo.budget.get)
      modifyEnv (mapExt.addEntry · {
        ns, params := ks.map (·.getId), path, root := ns ++ `root, flat := flat?.isSome,
        paths, nodes, steps,
        reused := ← memo.hits.get, time := t1 - t0 })
      let nc := (paths.filter (·.kind != .fail)).size
      logInfo m!"{ns}: {nc} paths that commit ({(paths.filter (·.kind matches .unmapped _)).size} unmapped), \
        {paths.size - nc} ends that commit nothing, {nodes.size} nodes, {steps} steps, \
        {(t1 - t0) / 1000} s"
  | _ => throwUnsupportedSyntax

end TvmLean.Check
