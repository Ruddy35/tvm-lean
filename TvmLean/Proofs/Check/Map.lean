import TvmLean.Proofs.Check.ReduceMatch
import TvmLean.Proofs.Check.Tactic
import TvmLean.Proofs.Check.Framed
import TvmLean.Proofs.Check.Loops
import TvmLean.Proofs.Check.InMsg
import TvmLean.Proofs.Check.StackNorm
import TvmLean.Proofs.Check.MsgAddr
import TvmLean.Proofs.Check.BuilderNorm
import TvmLean.Proofs.Check.KnownErrors
import TvmLean.Proofs.Check.FastStep
import TvmLean.Proofs.Check.CodeBits
import TvmLean.Proofs.Check.SliceView
import TvmLean.Proofs.Check.TailView
import TvmLean.Proofs.Check.DictVals
import TvmLean.Proofs.Check.Rules
import TvmLean.Proofs.Layout.Header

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
* A node in a loop (a cut of its body, a loop inside it) has the predicate of the loop as a parameter, for the
  paths that come back to the loop's head: the inductive of the loop is then a nested one.
* A place the exploration does not go on from (an instruction it cannot run, its budget of steps used up) is a case too, `unmapped`: "the state is this one, and the run commits what it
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
  defValue := 200
  descr := "the most paths `contract_map` (TvmLean/Proofs/Check/Map.lean) unfolds its nodes into; with \
    more, the map is the inductives of the nodes"
}

-- the flags of a message's header read as one number (`load_uint(4)`), and its last bit, the flag `bounced`
attribute [check_run_simp] Layout.msgFlags_mod Layout.land_msgFlags Layout.msgFlags_mod_two

register_option map.seconds : Nat := {
  defValue := 0
  descr := "the time in seconds the maps of a module (`contract_map`, TvmLean/Proofs/Check/Map.lean) are explored for, from the \
    first one on: the places open after it are `unmapped`, so that the map is one of a part, with its theorem (0: no limit)"
}

register_option map.share : Nat := {
  defValue := 1
  descr := "a map takes at most one part in so many of what is left of `map.seconds`"
}

/-- The time (ms) the first map of the module was begun. -/
initialize mapsBegun : IO.Ref (Option Nat) ← IO.mkRef none

/-- `check_map_ref`: `CTOS` of a reference `c.refs[i]!` of a cell `c` the run knows (of the message's body, a slice at any
of its references): the reference a variable, ordinary or not, its bits and its references variables, so that the
run knows which cell it reads (`check_layout_ctos` then loads it). Fails for any other instruction or cell. -/
elab "check_map_ref" : tactic => withMainContext do
  let (g, i, S) ← mainNextInstr "check_map_ref"
  unless i matches .ctos do throwError "check_map_ref: not CTOS"
  let some top ← stackEntry? S 0 | throwError "check_map_ref: the stack"
  unless top.isAppOfArity ``Value.cell 1 do throwError "check_map_ref: no cell"
  let e := top.appArg!
  unless e.isAppOfArity ``getElem! 8 && (e.getArg! 6).isAppOfArity ``Cell.refs 1 && (e.getArg! 6).appArg!.isFVar do
    throwError "check_map_ref: not a reference"
  -- (one the run took before: that one)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, l, r) := (← instantiateMVars d.type).eq? | continue
    if l == e && r.isFVar then
      replaceMainGoal [← g.replaceTargetEq (← rewriteWith (← instantiateMVars (← g.getType)) e r) (← eqWith (← instantiateMVars (← g.getType)) e d.toExpr)]
      return
  let (fvs, g) ← g.generalize #[{ expr := e, xName? := `cell, hName? := `href }]
  let some c := fvs[0]? | throwError "check_map_ref: the reference"
  let gs ← g.withContext do
    let p ← mkEq (mkApp (mkConst ``Cell.special) (mkFVar c)) (mkConst ``Bool.false)
    let (pos, neg) ← g.byCases p `hspecial
    let gPos ← pos.mvarId.withContext do
      let pf ← mkAppM ``parts_any #[mkFVar c]
      let (_, g') ← (← pos.mvarId.assert `hparts (← inferType pf) pf).intro1P
      return g'
    setGoals [gPos]
    let h := mkIdent `hparts
    evalTactic (← `(tactic| obtain ⟨⟨rest, hbits⟩, ⟨restRefs, hrefs⟩⟩ := $h))
    return (← getGoals) ++ [neg.mvarId]
  setGoals gs

/-- What the run knows of an address of the header of the message (`IntHeader.layout`) at the slice `sl` (written out): the
hypothesis `∀ gv, MsgAddrOk gv a ∧ skipMessageAddr s gv = .ok s' ∨ skipMessageAddr s gv = .error cell_und` with `s` this slice. -/
def headerAddr? (sl : Expr) : MetaM (Option Expr) := do
  let sl ← whnf sl
  unless sl.isAppOfArity ``Slice.mk 3 do return none
  let c ← whnfR (sl.getArg! 0)
  unless c.isFVar && (← linOf (sl.getArg! 2)).isZero do return none
  let p ← linOf (sl.getArg! 1)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let .forallE _ _ b _ := ← instantiateMVars d.type | continue
    unless b.isAppOfArity ``Or 2 do continue
    let some (_, l, _) := (b.getArg! 1).eq? | continue
    unless l.isAppOfArity ``Slice.skipMessageAddr 2 && (l.getArg! 0).isAppOfArity ``Slice.mk 3 do continue
    if (l.getArg! 0).getArg! 0 == c && (← linOf ((l.getArg! 0).getArg! 1)).beq p then return some d.toExpr
  return none

/-- `check_map_addr`: a hypothesis says what the read of an address of the header of the message gives
(`Slice.skipMessageAddr s gv = r`, of `LDMSGADDR`), which the run knows (`headerAddr?`): the global version reads it in full
(`MsgAddrOk`), and `r` is the slice after it, or it is cell_und. -/
elab "check_map_addr" : tactic => withMainContext do
  let g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, l, _) := (← instantiateMVars d.type).eq? | continue
    unless l.isAppOfArity ``Slice.skipMessageAddr 2 do continue
    let some h ← headerAddr? (l.getArg! 0) | continue
    let inst := mkApp h (l.getArg! 1)
    let (hc, g1) ← (← g.assert `haddr (← instantiateMVars (← inferType inst)).headBeta inst).intro1P
    let gs ← g1.cases hc #[{ varNames := [`haddr] }, { varNames := [`haddr] }]
    let mut out : List MVarId := []
    for s in gs do
      let new ← s.mvarId.withContext do
        let some x := s.fields[0]? | throwError "check_map_addr: cases"
        let x ← if (← whnfR (← inferType x)).isAppOfArity ``And 2 then mkAppM ``And.right #[x] else pure x
        let some (α, _, r) := (← instantiateMVars (← inferType x)).eq? | throwError "check_map_addr"
        let old := s.subst.apply d.toExpr
        let some (_, _, r') := (← instantiateMVars (← inferType old)).eq? | throwError "check_map_addr"
        -- (the two slices are the same, their positions written in another way)
        let some (_, l0, _) := (← instantiateMVars (← inferType x)).eq? | throwError "check_map_addr"
        let some (_, l1, _) := (← instantiateMVars (← inferType old)).eq? | throwError "check_map_addr"
        let p0 := (l0.getArg! 0).getArg! 1
        let p1 := (← whnf (l1.getArg! 0)).getArg! 1
        let f ← withLocalDeclD `x (mkConst ``Nat) fun y => do
          mkLambdaFVars #[y] (mkApp2 (mkConst ``Slice.skipMessageAddr) (mkApp3 (mkConst ``Slice.mk) ((l0.getArg! 0).getArg! 0) y (mkNatLit 0)) (l0.getArg! 1))
        let e ← mkCongrArg f (← linEq p0 p1)
        let old' ← mkExpectedTypeHint old (← mkAppOptM ``Eq #[α, f.beta #[p1], r'])
        let pf ← mkEqTrans (← mkEqSymm x) (← mkEqTrans e old')
        let (hn, g') ← (← s.mvarId.assert `hread (← mkEq r r') pf).intro1P
        let g' ← g'.tryClear old.fvarId!
        return (hn, g')
      let cs ← new.2.cases new.1
      out := out ++ (cs.toList.map (·.mvarId))
    replaceMainGoal out
    evalTactic (← `(tactic| all_goals try dsimp only))
    return
  throwError "check_map_addr: no address of the header"

/-- The name of what the run knows of its environment (`check_map_env`): the parameters `c7[0]`, the header of the message,
the widths of its fields. True of every run of the map, no condition of a path. -/
def envName : Name := .num `mapEnv 0

/-- `check_map_env`: what the run knows of its environment, named so (`envName`): the parameters `c7[0]` (`Env.Params`), the
header of an internal message (`IntHeader msg info`) as the layout of the message cell (`IntHeader.layout`). -/
elab "check_map_env" : tactic => withMainContext do
  let mut g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Tx.IntHeader 2 && (ty.getArg! 0).isFVar do continue
    let pf ← mkAppM ``Layout.IntHeader.layout #[d.toExpr]
    let (h, g') ← (← g.assert `hhdr (← inferType pf) pf).intro1P
    let g' ← g'.tryClear d.fvarId
    replaceMainGoal [g']
    let _ := h
    let hh := mkIdent `hhdr
    evalTactic (← `(tactic| obtain ⟨lv, le, lf, rest, restRefs, ⟨hEnv1, hEnv2⟩, ⟨hEnv3, hEnv4⟩, ⟨hEnv5, hEnv6⟩, hEnv7, hEnv8, hbits, hrefs,
      hEnv9, hEnv10⟩ := $hh))
    evalTactic (← `(tactic| dsimp only at *))
    g ← getMainGoal
    break
  let mut lctx := (← g.getDecl).lctx
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← g.withContext <| instantiateMVars d.type
    if ty.isAppOfArity ``Tx.Env.Params 3 || ty.isAppOfArity ``Tx.ExtHeader 2 || "hEnv".isPrefixOf (d.userName.eraseMacroScopes.toString) then
      lctx := lctx.setUserName d.fvarId envName
  let m ← withLCtx lctx (← g.getDecl).localInstances do mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
  g.assign m
  replaceMainGoal [m.mvarId!]

/-- One step of the exploration (`check_one_step` without the loop rules, which the exploration takes
itself, `loopNode`). -/
syntax (name := mapOneStep) "map_one_step" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic

@[tactic mapOneStep] def evalMapOneStep : Tactic := fun stx => do
  let `(tactic| map_one_step [$args,*]) := stx | throwUnsupportedSyntax
  let alts : Array (String × TSyntax `tactic) := #[
    ("check_known_error", ← `(tactic| check_known_error)),
    ("check_std_shape", ← `(tactic| check_std_shape)),
    ("check_map_ref", ← `(tactic| check_map_ref)),
    ("check_map_addr", ← `(tactic| check_map_addr)),
    ("check_extra_step", ← `(tactic| check_extra_step [$args,*])),
    ("check_havoc", ← `(tactic| check_havoc)),
    ("check_step_finish", ← `(tactic| check_step_finish)),
    ("check_reduce_match", ← `(tactic| check_reduce_match)),
    ("check_split", ← `(tactic| (check_split <;> (try vm_prune_cheap) <;> (try check_dict_facts)))),
    ("check_fast_step", ← `(tactic| check_fast_step [$args,*])),
    ("check_step", ← `(tactic| (vm_not_at_loop_head; check_mark_pos; check_step [$args,*]))),
    ("vm_fuel", ← `(tactic| (vm_not_at_loop_head; vm_fuel <;> try simp only [VmState.runWith_zero, ↓ excnoToIntStop, Excno.toInt]))),
    ("check_step_simp", ← `(tactic| (vm_has_run; check_step_simp [$args,*])))]
  withTheReader Core.Context ({ · with maxRecDepth := 100000 }) do
    -- (as `first`, with the time each takes, `partTimes`)
    for (name, tac) in alts do
      let s ← saveState
      let ok ← timed name do
        try evalTactic tac; pure true
        catch ex => if ex.isMaxHeartbeat then throw ex else s.restore; pure false
      if ok then
        timed s!"{name}: done" (pure ())
        return
    throwError "map_one_step: no step"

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
  /-- Back at the head of a loop around this node; in the theorem. -/
  | outer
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
  /-- The names of its arguments but the predicates of loops. -/
  params : Array Name
  nparams : Nat
  nidx : Nat
  /-- How many of its parameters are the predicates of loops around it, which its paths go back to. -/
  nloops : Nat := 0
  /-- How many of `params` a round of the loop does not change. -/
  nfixed : Nat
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
  /-- The time (ms) the map was begun. -/
  start : Nat
  /-- The time (ms) after which the open places are `unmapped` (`map.seconds`). -/
  deadline : Option Nat := none

/-- The nodes as they are now, to go back to with the environment that has them. -/
def MapMemo.save (memo : MapMemo) : IO (IO Unit) := do
  let nodes ← memo.nodes.get
  let thms ← memo.thms.get
  return do
    memo.nodes.set nodes
    memo.thms.set thms

/-- A loop being explored: its predicate `Q` (a variable), the name of its hypothesis (a run from its head with
fewer steps left satisfies `Q`), the state of its head over its variables, a more general one if the run came
back with another. -/
structure LoopCtx where
  q : Expr
  ih : Name
  lam : Expr
  xs : Array Expr
  widen : IO.Ref (Option Expr)

/-- The node being explored: its predicate `Q` (a variable), the ends of paths found, the loops it is in
(the innermost first; of the node of a loop, that loop itself, `isLoop`). -/
structure MapSeg where
  q : Expr
  leaves : IO.Ref (Array Leaf)
  loops : List LoopCtx := []
  isLoop : Bool := false
  /-- The variables of the path before the node that are none of its arguments: a condition of the node on one holds of
  some value of it, not of that of the path (`addLeaf` says so in the log: the map is then weaker than it could be). -/
  forgotten : FVarIdSet := {}

/-- The predicates in the context of a node: those of the loops around it, its own last. -/
def MapSeg.qs (seg : MapSeg) : Array Expr :=
  ((seg.loops.map (·.q)).reverse.toArray.filter (· != seg.q)).push seg.q

/-- Whether a loop around (or the loop of the node) is to be explored again with a more general head. -/
def MapSeg.widened (seg : MapSeg) : IO Bool := seg.loops.anyM fun l => return (← l.widen.get).isSome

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
  [`gl, `gm, `gc, `gas, `lc, `loaded, `libs, `missed, `mdd, `mll, `fuel, `steps, `loadedLibraries, `chksgn, `freeGas, `jumps]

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
    if (condTime? d.userName).isSome || d.userName == outerName || d.userName == envName || d.userName == `hgv || d.userName == `hcommitted then continue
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

/-- Closes the goal `g` if one of the hypotheses that came up since `old` is a closed proposition that is false (a
condition on numbers the path has fixed): no run is on this path. -/
def closeFalse (old : LocalContext) (g : MVarId) : MetaM Bool := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail || old.contains d.fvarId then continue
    let ty ← instantiateMVars d.type
    if ty.hasFVar || ty.hasMVar || !(← isProp ty) then continue
    if let some pf ← observing? (Exec.decideProof (mkNot ty)) then
      g.assign (← mkAbsurd (← g.getType) d.toExpr pf)
      return true
  return false

/-- The parts of the goal `MapsTo κ (Q x⃗) r`: `Q x⃗` and `r`. -/
def mapsToParts? (t : Expr) : Option (Expr × Expr) :=
  if t.isAppOfArity ``MapsTo 3 then some (t.getArg! 1, t.getArg! 2) else none

/-- The variables of `es`, and of their types, but those of `qs`, in the order of the context. -/
def closeVars (qs : Array Expr) (es : Array Expr) : MetaM (Array FVarId) := do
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
  let fvs := st.fvarIds.filter fun f => !qs.contains (mkFVar f)
  let ds := (fvs.filterMap lctx.find?).qsort fun a b => a.index < b.index
  return ds.map (·.fvarId)

/-- The end of a path with the outcome `concl` (over `Q`) under the conditions `conds` (their times, types and
proofs in the current context) added to the node (`Leaf`; the same case only once), and the proof of `concl` by
it. `varsLast`: variables of the outcome itself, last. -/
def addLeaf (seg : MapSeg) (kind : LeafKind) (conds : Array (Nat × Expr × Expr)) (concl : Expr) (events : Array MapEvent)
    (pos : String) (varsLast : Array Expr := #[]) : MetaM Expr := do
  let concl ← zetaReduce (← instantiateMVars concl)
  let mut types : Array Expr := #[]
  for (_, ty, _) in conds do types := types.push (← zetaReduce (← instantiateMVars ty))
  let vars ← closeVars seg.qs (types.push concl)
  let vars := (vars.map mkFVar).filter (!varsLast.contains ·) ++ varsLast
  if kind != .fail then
    let lost := vars.filter fun x => seg.forgotten.contains x.fvarId!
    unless lost.isEmpty do progressLine s!"  forgotten by the node: {← ends m!"{lost}"}"
  let mut body := concl
  for i in [0:conds.size] do
    let j := conds.size - 1 - i
    body := mkForall (Name.mkSimple s!"h{conds[j]!.1}") .default types[j]! body
  let ty ← instantiateMVars (← mkForallFVars vars body)
  if ty.hasExprMVar || (collectFVars {} ty).fvarIds.any (fun f => !seg.qs.contains (mkFVar f)) then
    throwError "contract_map: the end of a path is not closed{indentExpr ty}"
  let args := vars ++ conds.map (·.2.2)
  -- (`fail`: for the report only, no hypothesis)
  for l in ← seg.leaves.get do
    if l.kind == kind && l.type == ty then
      return match l.hyp with
        | some h => mkAppN (.mvar h) args
        | none => mkConst ``True
  let hyp ← if kind == .fail then pure none else do
    let mut lctx := LocalContext.empty
    for q in seg.qs do lctx := lctx.addDecl (← q.fvarId!.getDecl)
    let m ← mkFreshExprMVarAt lctx #[] ty .syntheticOpaque `mapLeaf
    pure (some m.mvarId!)
  seg.leaves.modify (·.push {
    kind, type := ty, hyp, nvars := vars.size, nconds := conds.size, times := conds.map (·.1), events, pos })
  return match hyp with
    | some h => mkAppN (.mvar h) args
    | none => mkConst ``True

/-- The end of the path at the goal `g` with the outcome `concl` (over `Q`; `extra`: conditions of the
outcome itself): the case `Q` must have there added to the node (`addLeaf`) and the proof of it for this
path. `upTo`: only the conditions up to that time. -/
def leafHyp (seg : MapSeg) (g : MVarId) (kind : LeafKind) (concl : Expr) (events : Array MapEvent)
    (upTo : Option Nat := none) (varsLast : Array Expr := #[]) : MetaM Expr := g.withContext do
  let conds := (← pathConds).filter fun (n, _) => upTo.all (n < ·)
  addLeaf seg kind (conds.map fun (n, d) => (n, d.type, d.toExpr)) concl events (← describePos (← g.getTag)) varsLast

/-- What a fast step says to the map (`MapHooks`): the state of a `COMMIT` stays whatever the end of the run (a
case of `Q`, once, at the `COMMIT`); the exceptions that end the run, under the conditions of the step
(`old`: the context before it), for the report. -/
def stepHooks (seg : MapSeg) (clock : IO.Ref Nat) (events : Array MapEvent) (old : LocalContext) (Q : Expr) (pos : String) :
    MapHooks where
  commit t c4 c5 := withLocalDeclD `x (mkConst ``Int) fun x => do
    let conds := (← pathConds).map fun (n, d) => (n, d.type, d.toExpr)
    let h ← addLeaf seg .commit conds (mkApp3 (t.getArg! 1) x c4 c5)
      (events.push { time := 0, what := "the state of COMMIT stays", pos := "" }) pos #[x]
    mkLambdaFVars #[x] h
  dead e := do
    if e.isAppOfArity ``Excno.toInt 1 && e.appArg!.isConstOf ``Excno.outOfGas then return
    let mut conds := (← pathConds).map fun (n, d) => (n, d.type, d.toExpr)
    let mut n ← clock.get
    for d in ← getLCtx do
      if d.isImplementationDetail || old.contains d.fvarId then continue
      if (condTime? d.userName).isSome || d.userName == outerName || d.userName == envName || d.userName == `hcommitted then continue
      let ty ← instantiateMVars d.type
      unless ← isProp ty do continue
      if ← isNoise ty then continue
      conds := conds.push (n, ty, d.toExpr)
      n := n + 1
    let _ ← addLeaf seg .fail conds (mkApp3 Q e (mkConst ``Cell.empty) (mkConst ``Cell.empty)) events pos
  mark := return (← seg.leaves.get).size
  reset n := seg.leaves.modify (·.extract 0 n)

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
    -- (a fast step made it a hypothesis: `MapHooks.commit`)
    let known? := (← getLCtx).findDecl? fun d =>
      if d.userName == `hcommitted && d.type.isForall && d.type.bindingBody! == mkApp3 Q (.bvar 0) k4 k5 then some d.toExpr else none
    let h1 ← if let some h := known? then pure h else withLocalDeclD `exit (mkConst ``Int) fun x => do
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
    | .call _ | .outer => forallBoundedTelescope body (some 4) fun es concl => do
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
          -- (the gas, the counters: any on every path)
          if kept[j]! || noise[j]! then continue
          let p := pats[j]!
          if p.isFVar && xs.contains p then
            if used.contains p.fvarId! then kept := kept.set! j true
          else
            let fvs := (collectFVars {} p).fvarIds
            if fvs.any used.contains || fvs.isEmpty then kept := kept.set! j true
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
    -- (the arguments of an application first: `Q` alone is the argument of a node in the loop)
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
  -- the predicates of the loops around that its paths go back to: parameters of the inductive, before all others
  let outer := seg.qs.pop.filter fun q => leaves.any (·.type.containsFVar q.fvarId!)
  -- a node in the loop has the predicate of the loop as a parameter: the inductive is a nested one, whose arguments
  -- are then all indices (it stands there for any of them)
  let nestedIn := leaves.any fun l => (l.type.find? fun x => x.isApp && x.appArg! == seg.q).isSome
  let idxOf := (Array.range n).filter (kept[·]!)
  let nfixed := (idxOf.filter (· < n - nloop)).size
  let nloop := if outer.isEmpty && !nestedIn then nloop else n
  let pIdx := idxOf.filter (· < n - nloop)
  let lIdx := idxOf.filter (· ≥ n - nloop)
  let outTy := mkForall `exit .default (mkConst ``Int) (mkForall `c4 .default (mkConst ``Cell)
    (mkForall `c5 .default (mkConst ``Cell) (mkSort levelZero)))
  let keptParams := idxOf.map (params[·]!)
  let indTy ← mkForallFVars (outer ++ keptParams) outTy
  let indTy ← instantiateMVars indTy
  if indTy.hasFVar then throwError "contract_map: a parameter whose type is not closed"
  let node := mkAppN (mkConst name) outer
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
        let used ← closeVars seg.qs es
        let rest := xs.filter fun x => used.contains x.fvarId! && !leading.contains x
        let plug : Plug := { q := seg.q.fvarId!, qval, hyps := {} }
        let body := plug.apply body
        -- the parameters of the conclusion written as the parameters
        let body ← if eqs.isEmpty then pure body else do
          -- (the conclusion only: the outcome keeps the path's terms)
          let old := mkAppN node (pick pats pIdx)
          let new := mkAppN node leading
          pure (body.replace fun t =>
            if t.isAppOf name && outer.isEmpty && t.getAppNumArgs ≥ pIdx.size && t.getAppArgs.extract 0 pIdx.size == old.getAppArgs
            then some (mkAppN new (t.getAppArgs.extract pIdx.size t.getAppNumArgs)) else none)
        let mut b := body
        for i in [0:hs.size] do
          let h := hs[hs.size - 1 - i]!
          b := mkForall (← h.fvarId!.getUserName) .default (← inferType h) b
        for i in [0:eqs.size] do
          let (nm, e) := eqs[eqs.size - 1 - i]!
          b := mkForall (Name.mkSimple s!"h_{nm}") .default e b
        let ty ← instantiateMVars (← mkForallFVars (outer ++ leading ++ rest) b)
        let vals := pick pats pIdx
        let hv ← mkLambdaFVars (xs ++ hs) (mkAppN (mkConst ctor) (outer ++ vals ++ rest ++ eqVals ++ hs))
        let times : Array (Option Nat) := (eqs.map fun _ => none) ++ l.times.map some
        return (ty, rest.size, eqs.size + hs.size, times, hv)
    if ty.hasFVar || ty.hasExprMVar then throwError "contract_map: a constructor is not closed{indentExpr ty}"
    out := out.push { kind := l.kind, ctor, type := ty, nvars := nv, nconds := nc, times, events := l.events,
                      pos := l.pos }
    unless isFail do
      ctors := ctors ++ [{ name := ctor, type := ty }]
      k := k + 1
      if let some h := l.hyp then hyps := hyps.insert h hv
  try addDecl (.inductDecl [] (outer.size + pIdx.size) [{ name, type := indTy, ctors }] false)
  catch ex =>
    if check.progress.get (← getOptions) then
      for c in ctors do progressLine s!"{c.name} : {← ppExpr c.type}"
    throw ex
  mkRecOn name
  mkCasesOn name
  let names ← keptParams.mapM fun p => return (← p.fvarId!.getUserName).eraseMacroScopes
  let nodeInfo : MapNode := {
    name, thm := .anonymous, params := names, nparams := outer.size + pIdx.size, nidx := lIdx.size, nloops := outer.size,
    nfixed, loop := seg.isLoop, leaves := out, pos }
  return (nodeInfo, { q := seg.q.fvarId!, qval, hyps })

/-- The proof `pf` of `ty` in a node, with the inductive in the place of `Q`, as a theorem
(`mkAuxTheorem`: over the variables and hypotheses it uses, checked by the kernel). -/
def nodeTheorem (plug : Plug) (ty pf : Expr) : MetaM Expr := do
  -- (assigned, not replaced in the proof: a metavariable with an open part in its value is not instantiated)
  for (h, v) in plug.hyps do h.assign v
  let pf ← timed "map: nodeTheorem: instantiated" (instantiateMVars pf)
  let ty := plug.apply (← instantiateMVars ty)
  let pf ← timed "map: nodeTheorem: Q in its place" (do let pf := plug.apply pf; if pf.isMVar then throwError "contract_map: no proof" else return pf)
  if pf.hasExprMVar then
    let left ← getMVarsNoDelayed pf
    let msgs ← left.mapM fun m => return m!"{(← m.getTag)}: {m}"
    throwError "contract_map: {left.size} parts of the proof left open{MessageData.joinSep msgs.toList "\n"}"
  if (collectFVars {} pf).fvarSet.contains plug.q then throwError "contract_map: `Q` left in the proof"
  try timed "map: nodeTheorem: the theorem" (mkAuxTheorem ty pf (zetaDelta := true))
  catch ex =>
    -- (the kernel says not where: the elaborator's checker does)
    if check.progress.get (← getOptions) then
      try Meta.check pf
      catch ex => progressLine s!"the proof of a node is refused:\n{((← ex.toMessageData.toString).take 6000)}"
    throw ex

/-! ## Cuts -/

/-- The run `r` (`VmState.runWith exec f S`) with its gas, its loaded cells, its counter of steps, its
loaded libraries, its action list (`acts`) and its fuel made variables (with `jumps` its counter of jumps too),
as a function of them, with their values in `r`. -/
def genRun (r : Expr) (fuel : Bool := true) (jumps : Bool := false) (acts : Bool := true) : MetaM (Expr × Array Expr) := do
  let exec := r.getArg! 0
  let f := r.getArg! 1
  let S := r.getArg! 2
  unless TvmLean.Exec.isVmStateMk S do throwError "contract_map: the state is not written out"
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
  let genC5 := acts && (!c5.isFVar || jumps)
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

/-- The goal `g`, a run, with its gas, its loaded cells and its counters any (`genRun`): the terms of what an instruction
charged, which conditions of the gas would be split on at every step after it. -/
def forgetGas (g : MVarId) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some (Q, r) := mapsToParts? t | return g
  unless r.isAppOfArity ``VmState.runWith 3 do return g
  unless TvmLean.Exec.isVmStateMk (r.getArg! 2) && ((r.getArg! 2).find? (·.isAppOfArity ``Regs.mk 7)).isSome do return g
  let some (lam, vals) ← observing? (genRun r (fuel := false) (acts := false)) | return g
  if vals.isEmpty then return g
  let ty ← lambdaTelescope lam fun xs b => mkForallFVars xs (mkApp3 t.getAppFn (t.getArg! 0) Q b)
  let m ← mkFreshExprSyntheticOpaqueMVar ty (← g.getTag)
  g.assign (mkAppN m vals)
  return (← m.mvarId!.introNP vals.size).2

/-- The hypotheses of the context `g` that a node does not need cleared (about the gas, about runs),
the conditions of the path before it kept as known (`outerName`). -/
def nodeContext (g : MVarId) (keep : Array Expr := #[]) : MetaM MVarId := do
  let clear ← g.withContext do
    let mut clear := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail || keep.contains d.toExpr then continue
      let ty ← instantiateMVars d.type
      unless ← isProp ty do continue
      if (condTime? d.userName).isSome || d.userName == outerName || d.userName == envName then continue
      if d.userName == `hcommitted then
        clear := clear.push d.fvarId
        continue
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

/-- `omega` for the comparison `ty` of steps left, of the hypotheses that compare its variables only: the context of a run
has hundreds, which `omega` would read each time. -/
def stepsLess? (ty : Expr) : TacticM (Option Expr) := do
  let mut vars := (collectFVars {} ty).fvarSet
  let mut hyps : Array Expr := #[]
  for d in (← getLCtx).foldr (fun d a => a.push d) #[] do
    if d.isImplementationDetail then continue
    let hty ← instantiateMVars d.type
    unless (hty.isAppOfArity ``LT.lt 4 || hty.isAppOfArity ``LE.le 4 || hty.isAppOfArity ``Eq 3) &&
      (hty.getAppArgs[0]!).isConstOf ``Nat do continue
    let vs := (collectFVars {} hty).fvarIds
    unless vs.size ≤ 3 && vs.any (vars.contains ·) do continue
    hyps := hyps.push d.toExpr
    for v in vs do vars := vars.insert v
  let hs := hyps.reverse
  let all := (collectFVars {} (← mkForallFVars hs ty)).fvarIds.map mkFVar
  unless ← all.allM fun x => return (← inferType x).isConstOf ``Nat do return none
  let closed ← mkForallFVars (all ++ hs) ty
  if closed.hasFVar || closed.hasMVar then return none
  withLCtx {} {} do
    let m ← mkFreshExprSyntheticOpaqueMVar closed
    let ok := (← tryTac m.mvarId! (← `(tactic| (intros; omega))) 50000) matches some []
    unless ok do return none
    return some (mkAppN (← instantiateMVars m) (all ++ hs))

/-- The hypothesis `ih : ∀ m, m < n → stmt m` of a loop for the runs of fewer than `f` steps, `f ≤ n`: its type
`∀ m, m < f → stmt m` and its proof. -/
def ihFor (ih : LocalDecl) (f : Expr) : TacticM (Expr × Expr) := do
  let nat := mkConst ``Nat
  withLocalDeclD `m nat fun m => do
    withLocalDeclD `hm (← mkAppM ``LT.lt #[m, f]) fun hm => do
      let .forallE _ _ b _ := ← instantiateMVars ih.type | throwError "contract_map: the hypothesis of a loop"
      let .forallE _ lt stmt _ := b.instantiate1 m | throwError "contract_map: the hypothesis of a loop"
      let p ← match ← stepsLess? lt with
        | some p => pure p
        | none =>
          let p ← mkFreshExprSyntheticOpaqueMVar lt
          let ok := (← tryTac p.mvarId! (← `(tactic| omega)) 50000) matches some []
          unless ok do throwError "contract_map: the steps left in a loop{indentD m!"{p}"}"
          instantiateMVars p
      let pf := mkApp2 ih.toExpr m p
      return (← mkForallFVars #[m, hm] stmt, ← mkLambdaFVars #[m, hm] pf)

/-- The names of the hypotheses of loops, the outermost first. -/
def ihName (level : Nat) : Name := .num `mapIh level

/-- The goal `g` after a step, in a loop: the hypotheses of the loops said of the runs of at most the steps left in the goal,
`∀ m, m < fuel + 1 → ...`, so that what is known of the steps before need not stay. -/
def tightenIhs (g : MVarId) : TacticM MVarId := do
  let mut g := g
  let some (_, r) := mapsToParts? (← instantiateMVars (← g.getType)) | return g
  unless r.isAppOfArity ``VmState.runWith 3 || r.isAppOfArity ``VmState.runCont 3 do return g
  let f := r.getArg! 1
  let ds ← g.withContext do return (← getLCtx).foldl (init := #[]) fun a d => if d.userName matches .num `mapIh _ then a.push d.fvarId else a
  for h in ds do
    let r? ← g.withContext do
      let d ← h.getDecl
      let .forallE _ _ (.forallE _ lt _ _) _ := ← instantiateMVars d.type | return none
      let n := lt.getArg! 3
      if n == f || n == mkNatAdd f (mkNatLit 1) then return none
      some <$> ihFor d (mkNatAdd f (mkNatLit 1))
    if let some (ty, pf) := r? then
      let (_, g') ← (← g.assert (← g.withContext h.getUserName) ty pf).intro1P
      g ← g'.tryClear h
  return g

/-- The theorem `thm` of a node applied to the run `r` of the goal's context: its run unified with `r`
(reducible), its hypotheses found in the context (as `reuseCut`). Its proof and the node applied. -/
def useNode? (thm : Name) (r : Expr) (side : Bool := false) (say : Bool := false) : TacticM (Option (Expr × Expr)) := do
  let s ← saveState
  try
    let c := mkConst thm
    let (ms, _, concl) ← forallMetaTelescope (← inferType c)
    let some (Qn, r') := mapsToParts? concl | throwError "contract_map: a node's theorem"
    unless ← withReducible (isDefEq r' r) do throwError "contract_map: another run"
    -- the hypotheses, in an order that leaves the least open: those whose variables are known, the layouts of the
    -- cells, those only one hypothesis of the context fits, the others
    let mut left : Array Expr := #[]
    for m in ms do
      unless ← m.mvarId!.isAssigned do
        if ← isProp (← inferType m) then left := left.push m
    let isIh (ty : Expr) : Bool := (ty.find? (·.isAppOf ``MapsTo)).isSome
    let fits (mty : Expr) : MetaM (Array LocalDecl) := do
      let mut out := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let s1 ← Meta.saveState
        if ← withReducible (isDefEq mty d.type) then out := out.push d
        s1.restore
      return out
    for _ in [0:left.size] do
      if left.isEmpty then break
      -- the next one, with its rank
      let mut best : Option (Nat × Nat) := none
      for (m, i) in left.zipIdx do
        let ty ← instantiateMVars (← inferType m)
        let rank ← if isIh ty then pure 5 else if !ty.hasExprMVar then pure 0 else
          match ty.eq? with
          | some (_, lhs, _) => if lhs.isAppOfArity ``Cell.bits 1 || lhs.isAppOfArity ``Cell.refs 1 then pure 1 else pure 2
          | none => pure 2
        let rank ← if rank == 2 then pure (if (← fits ty).size == 1 then 2 else 4) else pure rank
        if best.all (rank < ·.1) then best := some (rank, i)
        if rank == 0 then break
      let some (_, i) := best | break
      let m := left[i]!
      left := left.eraseIdx! i
      let mty ← instantiateMVars (← inferType m)
      let mut found := false
      -- the hypothesis of a loop around: that of the context, for the steps of this run
      if isIh mty then
        let .forallE _ _ (.forallE _ lt _ _) _ := mty | throwError "contract_map: a hypothesis {← ppExpr mty}"
        unless lt.isAppOfArity ``LT.lt 4 && !(lt.getArg! 3).hasLooseBVars do throwError "contract_map: a hypothesis {← ppExpr mty}"
        for d in ← getLCtx do
          let .num `mapIh _ := d.userName | continue
          let s1 ← saveState
          let r? ← observing? (ihFor d (← instantiateMVars (lt.getArg! 3)))
          if let some (ty, pf) := r? then
            if ← withReducible (isDefEq mty ty) then
              m.mvarId!.assign pf
              found := true
              break
          s1.restore
        unless found do throwError "contract_map: the hypothesis of a loop"
        continue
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
  catch ex =>
    if say then progressLine s!"{thm}: {← ex.toMessageData.toString}"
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

/-- Whether the state of the run holds a loop's continuation: whether it is in one. -/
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

/-- The exploration of a node left: a loop around it is explored again (`MapSeg.widened`). -/
def throwWidened {α : Type} : MetaM α := throwError "contract_map: a loop around is explored again"

/-- The variables of a node of the run `r`: those of `r`, the fields of the cells in it that the run knows
(`c.bits = field ++ ... ++ rest`): a condition on a field is one on that cell; and the environment that its `c7` is of
(`Env.Params`): the time the code reads from it is that of the environment. (Those no path of the node mentions are left
out of its inductive, `neededParams`.) -/
def nodeVars (es : Array Expr) : MetaM (Array Expr) := do
  -- (not `usedVars` itself: it counts what the hypotheses of loops mention)
  let mut used : FVarIdSet := es.foldl (fun s e => (collectFVars {} e).fvarSet.foldl (·.insert ·) s) {}
  let mut parts : Array (FVarId × Array FVarId) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Tx.Env.Params 3 && ty.appArg!.isFVar then
      parts := parts.push (ty.appArg!.fvarId!, (collectFVars {} ty).fvarIds)
    let some (_, lhs, rhs) := ty.eq? | continue
    if (lhs.isAppOfArity ``Cell.bits 1 || lhs.isAppOfArity ``Cell.refs 1) && lhs.appArg!.isFVar then
      parts := parts.push (lhs.appArg!.fvarId!, (collectFVars {} rhs).fvarIds)
  for _ in [0:parts.size + 1] do
    let before := used
    for (c, vs) in parts do
      if used.contains c then used := vs.foldl (·.insert ·) used
    if used.size == before.size then break
  let mut fields : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !used.contains d.fvarId then continue
    unless ← isProp (← instantiateMVars d.type) do fields := fields.push d.toExpr
  return (← closeVars #[] (es ++ fields)).map mkFVar

/-- A node explored: the goal `MapsTo ∅ (Q x⃗) r` for a new variable `Q` of the variables `x⃗` of the
run `r`, its paths by `sub`, its inductive and its theorem. The proof (the theorem applied) and the
node applied to its arguments. `loops`: the loops the run is in, `ihs` their hypotheses for its steps. -/
def exploreNode (memo : MapMemo) (loops : List LoopCtx) (ihs : Array Expr) (r : Expr) (sub : Sub) (tag : Name)
    (root : Option UInt64) : TacticM (Expr × Expr) := do
  let params ← nodeVars #[r]
  let outTy := mkForall `exit .default (mkConst ``Int) (mkForall `c4 .default (mkConst ``Cell)
    (mkForall `c5 .default (mkConst ``Cell) (mkSort levelZero)))
  let qTy ← instantiateMVars (← mkForallFVars params outTy)
  if qTy.hasFVar then throwError "contract_map: a variable whose type is not closed"
  withLocalDeclD `Q qTy fun q => do
    let ty := mkApp3 (mkConst ``MapsTo) (mkConst ``Kept.nil) (mkAppN q params) r
    let m ← mkFreshExprSyntheticOpaqueMVar ty tag
    let g ← nodeContext m.mvarId! ihs
    let mut forgotten : FVarIdSet := {}
    for d in (← g.getDecl).lctx do
      if !d.isImplementationDetail && !params.contains d.toExpr && !(← isProp d.type) then forgotten := forgotten.insert d.fvarId
    let seg : MapSeg := { q, leaves := ← IO.mkRef #[], loops, forgotten }
    sub seg [g] false root
    if ← seg.widened then throwWidened
    let name ← newNodeName memo
    let pos ← describePos tag
    let t0 ← IO.monoMsNow
    let (node, plug) ← timed "map: finishNode" (finishNode seg name params none 0 pos)
    let t1 ← IO.monoMsNow
    let thm ← timed "map: nodeTheorem" (nodeTheorem plug ty m)
    if check.progress.get (← getOptions) then
      progressLine s!"{t0 - memo.start} ms: a node of {(← seg.leaves.get).size} ends: its inductive {t1 - t0} ms, its theorem {(← IO.monoMsNow) - t1} ms"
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
  if ← timed "map: reuseNode" (reuseNode memo seg g events r key h) then return
  let mctx0 ← getMCtx
  -- in a loop: with the hypotheses of the loops around, for the steps of the node
  let loops := if holdsLoop r then seg.loops else []
  let ihDecls ← loops.toArray.mapM fun l => do
    let some d := (← getLCtx).findFromUserName? l.ih | throwError "contract_map: the hypothesis of a loop"
    return d
  let ihPfs ← ihDecls.mapM fun d => return (← ihFor d (r.getArg! 1)).2
  let (pfLam, qLam) ← lambdaTelescope lam fun xs body => do
    let rec withIhs (i : Nat) (ihs : Array Expr) (todo : List LocalDecl) : TacticM (Expr × Expr) := do
      match todo with
      | d :: rest =>
        let .forallE _ _ b _ := ← instantiateMVars d.type | throwError "contract_map: the hypothesis of a loop"
        let ty ← withLocalDeclD `m (mkConst ``Nat) fun m => do
          let .forallE _ _ stmt _ := b.instantiate1 m | throwError "contract_map: the hypothesis of a loop"
          mkForallFVars #[m] (← mkArrow (← mkAppM ``LT.lt #[m, xs.back!]) stmt)
        withLocalDeclD d.userName ty fun h => withIhs (i + 1) (ihs.push h) rest
      | [] =>
        let (pf, Qn) ← exploreNode memo loops ihs body sub (← g.getTag) root
        return (← mkLambdaFVars (xs ++ ihs) pf, ← mkLambdaFVars xs Qn)
    withIhs 0 #[] ihDecls.toList
  setMCtx mctx0
  let some thm ← lambdaTelescope pfLam fun _ b => return b.getAppFn.constName?
    | throwError "contract_map: a node's theorem"
  memo.thms.modify fun m => m.insert h ((m.getD h #[]).push (key, thm))
  let Qn := qLam.beta vals
  callLeaf seg g (pfLam.beta (vals ++ ihPfs)) Qn (.call Qn.getAppFn.constName!) events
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
a stack of another size). `o` is `a` as it was before the loop: since then the run may have learnt what a variable of it is
(put in its place in `a`); the result is over the variables of `o`. -/
def antiUnify (xs : Array Expr) : (depth : Nat) → (o a b : Expr) → (name : Name) →
    StateRefT (Array (Expr × Expr × Expr)) MetaM Expr
  | 0, _, _, _, _ => throwError "contract_map: too deep"
  | depth + 1, o, a, b, name => do
    if a == b || xs.contains a then return o
    let env ← getEnv
    if let (.const f _, .const f' _) := (a.getAppFn, b.getAppFn) then
      if f == f' && a.getAppNumArgs == b.getAppNumArgs && o.getAppFn == a.getAppFn && o.getAppNumArgs == a.getAppNumArgs &&
          (env.isConstructor f || f == ``Array.push || f == ``List.toArray) then
        let mut args := #[]
        for ((w, x, y), i) in (o.getAppArgs.zip (a.getAppArgs.zip b.getAppArgs)).zipIdx do
          -- the names a report shows: the position of a slice, the action list
          let nm := if f == ``Slice.mk && i == 1 then `pos else if f == ``Slice.mk && i == 2 then `ref
            else if f == ``Regs.mk && i == 5 then `acts else if f == ``Regs.mk && i == 4 then `newData else `x
          args := args.push (← antiUnify xs depth w x y nm)
        return mkAppN a.getAppFn args
    if ← withReducible (isDefEq a b) then return o
    let ty ← instantiateMVars (← inferType a)
    -- (the empty array written in another way)
    if ty.isAppOfArity ``Array 1 && !a.hasFVar && !b.hasFVar && !a.hasMVar && !b.hasMVar then
      if ← withDefault (isDefEq a b) then return o
    if let some (_, _, u) := (← get).find? fun (x, y, _) => x == a && y == b then return u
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

/-- The run `r` is back at the head of the loop `l` (the node's own, or one around it): by the hypothesis of the
loop, with the case "again, from this state"; if its state is not one of the head's over its variables, the more
general head is noted (`LoopCtx.widen`) and the loop is explored again. Whether it is this loop's head. -/
def againAt (seg : MapSeg) (l : LoopCtx) (g : MVarId) (events : Array MapEvent) : TacticM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some (_, r) := mapsToParts? t | return false
  let some ih := (← getLCtx).findFromUserName? l.ih | return false
  let s ← saveState
  -- by the hypothesis, its run unified with this one
  let byIh (tr : TransparencyMode) : TacticM Bool := do
    let (ms, _, concl) ← forallMetaTelescope (← instantiateMVars ih.type)
    let some (Qn, r') := mapsToParts? concl | return false
    if ← withTransparency tr (isDefEq r' r) then
      let mut ok := true
      for m in ms do
        if ← m.mvarId!.isAssigned then continue
        if ← isProp (← inferType m) then ok := ok && (← loopSide m.mvarId!) else ok := false
      if ok then
        callLeaf seg g (← instantiateMVars (mkAppN ih.toExpr ms)) (← instantiateMVars Qn)
          (if l.q == seg.q then .again else .outer) events
        return true
    s.restore
    return false
  if ← byIh .reducible then return true
  -- the head of this loop with other parts: the more general head
  let S' := r.getArg! 2
  let .forallE _ _ (.forallE _ _ stmt _) _ := ← instantiateMVars ih.type | return false
  let stmt := stmt.instantiateRev #[r.getArg! 1, mkConst ``True.intro]
  let r? ← lambdaTelescope l.lam fun xs body => do
    -- the head as it was before the loop, and as the run knows it here (its hypothesis)
    let O := body.getArg! 2
    let mut concl ← instantiateForall stmt xs
    if concl.isArrow then concl := concl.bindingBody!
    let some (_, r') := mapsToParts? concl | return none
    let S := r'.getArg! 2
    let cc ← whnfR (← mkAppM ``VmState.cc #[S])
    let cc' ← whnfR (← mkAppM ``VmState.cc #[S'])
    unless ← withReducible (isDefEq cc cc') do return none
    let (P, st) ← (antiUnify xs 100000 O S S' `x).run #[]
    -- (the same head but for a closed term written in another way)
    if st.isEmpty then return some (mkConst ``True)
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
  if lam'.isConst then
    if ← byIh .default then return true
    throwError "contract_map: a loop's head"
  l.widen.set (some lam')
  return true

/-- `againAt` for the loops around, the innermost first. -/
def againLeaf (seg : MapSeg) (g : MVarId) (events : Array MapEvent) : TacticM Bool := do
  for l in seg.loops do
    if ← againAt seg l g events then return true
  return false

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
  -- the loops around this one, their hypotheses
  let outer := if holdsLoop r then seg.loops else []
  let outDecls ← outer.toArray.reverse.mapM fun l => do
    let some d := (← getLCtx).findFromUserName? l.ih | throwError "contract_map: the hypothesis of a loop"
    return d
  let myIh := ihName outer.length
  for _ in [0:24] do
    let mctx0 ← getMCtx
    let res ← lambdaTelescope lam fun xs body => do
      let exec := body.getArg! 0
      let S := body.getArg! 2
      let vars ← nodeVars (#[S] ++ xs)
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
        -- with loops around: given their hypotheses for the steps `n`
        let given (n : Expr) (b : Expr) : MetaM Expr := do
          let mut b := b
          for d in outDecls.reverse do
            let .forallE _ _ st _ := ← instantiateMVars d.type | throwError "contract_map: the hypothesis of a loop"
            let ty ← withLocalDeclD `m nat fun m => do
              let .forallE _ _ s _ := st.instantiate1 m | throwError "contract_map: the hypothesis of a loop"
              mkForallFVars #[m] (← mkArrow (← mkAppM ``LT.lt #[m, n]) s)
            b := mkForall d.userName .default ty b
          return b
        let stmt0 := stmt
        let stmt (n : Expr) : MetaM Expr := do given n (← stmt0 n)
        let P ← withLocalDeclD `n nat fun n => do mkLambdaFVars #[n] (← stmt n)
        let hTy ← withLocalDeclD `n nat fun n => do
          let ihTy ← withLocalDeclD `m nat fun m => do
            mkForallFVars #[m] (← mkArrow (← mkAppM ``LT.lt #[m, n]) (← stmt m))
          mkForallFVars #[n] (mkForall `ih .default ihTy (← stmt n))
        let hm ← mkFreshExprSyntheticOpaqueMVar hTy tag
        let (_, g1) ← (← nodeContext hm.mvarId!).introN (2 + outDecls.size) ([`n, myIh] ++ (outDecls.map (·.userName)).toList)
        let g1 ← if outDecls.isEmpty then pure g1 else g1.withContext do
          -- the hypothesis of this loop, those of the loops around given it
          let lctx ← getLCtx
          let some ih := lctx.findFromUserName? myIh | throwError "contract_map: the hypothesis of a loop"
          let outs ← outDecls.mapM fun d => do
            let some d := lctx.findFromUserName? d.userName | throwError "contract_map: the hypothesis of a loop"
            pure d
          let .forallE _ _ (.forallE _ lt _ _) _ := ih.type | throwError "contract_map: the hypothesis of a loop"
          let n := lt.getArg! 3
          let (ty, pf) ← withLocalDeclD `m nat fun m => do
            withLocalDeclD `hm (← mkAppM ``LT.lt #[m, n]) fun hm => do
              let lts ← outs.mapM fun d => return (← ihFor d m).2
              let pf := mkAppN (mkApp2 ih.toExpr m hm) lts
              return (← mkForallFVars #[m, hm] (← stmt0 m), ← mkLambdaFVars #[m, hm] pf)
          let (_, g2) ← (← g1.assert myIh ty pf).intro1P
          g2.tryClear ih.fvarId
        let (_, g1) ← g1.introNP xs.size
        let g1 ← if jumps?.isSome then pure (← g1.introN 1 [`hjumps]).2 else pure g1
        let me : LoopCtx := { q, ih := myIh, lam, xs, widen := ← IO.mkRef none }
        let seg' : MapSeg := { q, leaves := ← IO.mkRef #[], loops := me :: outer, isLoop := true }
        try sub seg' [g1] true root
        catch ex => unless ← seg'.widened do throw ex
        if let some lam' ← me.widen.get then return .inr lam'
        if ← seg'.widened then throwWidened
        let name ← newNodeName memo
        let pos ← describePos tag
        let (node, plug) ← finishNode seg' name params none xs.size pos
        let (ty, pf) ← withLocalDeclD `fuel nat fun n => do
          return (← mkForallFVars #[n] (← stmt n),
            ← mkLambdaFVars #[n] (mkApp3 (mkConst ``fuel_rec) P hm n))
        let thm ← nodeTheorem plug ty pf
        memo.nodes.modify (·.push { node with thm := thm.getAppFn.constName! })
        return .inl thm
    setMCtx mctx0
    match (res : Expr ⊕ Expr) with
    | .inr lam' =>
      progressLine s!"the loop at {← describePos tag}: its head made more general"
      lam := lam'
    | .inl thm =>
      memo.thms.modify fun m => m.insert h ((m.getD h #[]).push (key, thm.getAppFn.constName!))
      -- applied to the steps left, the hypotheses of the loops around, the state of this head
      let f := r.getArg! 1
      let ihs ← outDecls.mapM fun d => return (← ihFor d f).2
      let (ms, _, body) ← lambdaMetaTelescope lam
      unless ← withReducible (isDefEq (body.getArg! 2) (r.getArg! 2)) do throwError "contract_map: the head of a loop"
      let mut pf := mkAppN thm (#[f] ++ ihs ++ (← ms.mapM instantiateMVars))
      if (← whnfR (← inferType pf)).isForall then
        let .forallE _ j _ _ := ← whnfR (← inferType pf) | throwError "contract_map: the head of a loop"
        let m ← mkFreshExprSyntheticOpaqueMVar j
        unless ← loopSide m.mvarId! do throwError "contract_map: the jumps of a loop"
        pf := mkApp pf (← instantiateMVars m)
      let some (Qn, _) := mapsToParts? (← instantiateMVars (← inferType pf)).headBeta | throwError "contract_map: the node of a loop"
      let Qn := Qn.headBeta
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
    -- the run of the last goal, and how many steps in a row have left it as it was (they add hypotheses, no more)
    let mut idle : UInt64 × Nat := (0, 0)
    for i in [0:100000000] do
      let some (g, n, events, first) := work.back? | break
      work := work.pop
      if ← seg.widened then break
      if ← g.isAssigned then continue
      let t ← instantiateMVars (← g.getType)
      let some (_, r) := mapsToParts? t
        | throwError "contract_map: a goal that is not a run at {← describePos (← g.getTag)}\n{g}"
      let isRun := (t.find? fun x => x.isAppOfArity ``VmState.runWith 3 || x.isAppOfArity ``VmState.runCont 3).isSome
      if progress then
        progressLine s!"{(← IO.monoMsNow) - memo.start} ms, step {i}, depth {depth}, {work.size + 1} open: \
          {← describePos (← g.getTag)}{if (← g.withContext (nextInstr? t)).isNone && r.isAppOfArity ``VmState.runWith 3 then " (no instruction)" else ""}"
      -- (a run that takes hundreds of steps without a cut: where it is, for the one who looks)
      if check.debug.get (← getOptions) && i % 64 == 63 then
        progressLine s!"the goal at step {i}:\n{((toString (← ppGoal g)).takeRight 3000)}"
      unless isRun do
        unless ← finishMapLeaf seg g events do
          if progress then
            let heads (e : Expr) : Array Name := e.getAppArgs.map (·.getAppFn.constName?.getD `_)
            progressLine s!"not a halt: {r.getAppFn.constName?} {heads r} {(r.getAppArgs.map heads).toList}\n{((toString (← ppGoal g)).takeRight 1500)}"
          unmappedLeaf seg g "the end of the run is not a halt" events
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
      let atHead ← if clean && !first then timed "map: atLoopHead" (g.withContext (atLoopHead r)) else pure false
      if atHead then
        let s ← saveState
        let done ← try againLeaf seg g events catch ex => do
          s.restore
          unmappedLeaf seg g s!"a loop whose state does not settle ({← ex.toMessageData.toString})" events
          pure true
        if done then continue
        match depth with
        | d + 1 =>
          let s ← saveState
          let back ← memo.save
          try loopNode memo seg g events (exploreMap memo step loopStep cut stepHb d) none
          catch ex =>
            if ← seg.widened then break
            if progress then progressLine s!"a loop not mapped: {← ex.toMessageData.toString}"
            s.restore
            back
            unmappedLeaf seg g s!"a loop ({← ex.toMessageData.toString})" events
        | 0 => unmappedLeaf seg g "too many loops one after another" events
        continue
      -- cuts
      let posKey? ← timed "map: runPosKey" (runPosKey? g)
      let positions ← memo.positions.get
      let mut atJoin := false
      if let some k := posKey? then
        if cut != 0 && clean && root != some k && !first then
          let seen := (← memo.visited.get).contains k
          memo.visited.modify (·.insert k)
          atJoin := (n ≥ 1 && positions.contains k) || (n ≥ max 2 (cut / 4) && seen)
      let leftLoop := !seg.loops.isEmpty && !holdsLoop r && clean && !first
      -- (a state that is not written out yet: cut later)
      if clean && !first && ((cut != 0 && n ≥ cut) || atJoin || leftLoop) && (← g.withContext (observing? (genRun r))).isSome then
        match depth with
        | d + 1 =>
          if let some k := posKey? then memo.positions.modify (·.insert k)
          let s ← saveState
          let back ← memo.save
          try cutNode memo seg g events (exploreMap memo step loopStep cut stepHb d) posKey?
          catch ex =>
            if ← seg.widened then break
            if progress then progressLine s!"a cut not mapped: {← ex.toMessageData.toString}"
            s.restore
            back
            unmappedLeaf seg g s!"a cut ({← ex.toMessageData.toString})" events
          continue
        | 0 => pure ()
      -- out of steps
      let b ← memo.budget.get
      if b == 0 then
        unmappedLeaf seg g "the steps of `check.maxSteps` used up" events
        continue
      if memo.deadline.any ((← IO.monoMsNow) > ·) then
        unmappedLeaf seg g "the time of `map.seconds` used up" events
        continue
      memo.budget.set (b - 1)
      idle := if idle.1 == t.hash then (idle.1, idle.2 + 1) else (t.hash, 0)
      if idle.2 > 32 then
        unmappedLeaf seg g "an instruction whose steps change nothing" events
        continue
      -- what the step runs, for the report
      let mut event? : Option MapEvent := none
      if clean then
        let pos ← describePos (← g.getTag)
        if let some (instr, _) ← g.withContext (nextInstr? t) then
          if let some w := eventOf? instr then event? := some { time := ← memo.clock.get, what := w, pos }
      let old ← g.withContext getLCtx
      let some (Q, _) := mapsToParts? t | throwError "contract_map: not a run"
      mapHooks.set (some (stepHooks seg memo.clock events old Q (← describePos (← g.getTag))))
      let ends := (← seg.leaves.get).size
      match ← timed "map: the step" (tryTac g (if first then loopStep else step) stepHb) with
      | some gs =>
        let mut new := #[]
        for g' in gs do
          if ← g'.isAssigned then continue
          if ← closeFalse old g' then continue
          -- (a split of the fuel or of a condition stands at the instruction still: it has run where the position is another)
          let events ← match event? with
            | some e => pure (if (← runPosKey? g') == posKey? && (← runPosKey? g').isSome then events else events.push e)
            | none => pure events
          let g' ← timed "map: forgetGas" (forgetGas g')
          let g' ← if seg.loops.isEmpty then pure g' else timed "map: tightenIhs" (tightenIhs g')
          -- (a tactic that names its goals anew loses the code position: that of the step before)
          if (← describePos (← g'.getTag)) == "(unknown)" then g'.setTag (← g.getTag)
          new := new.push (← timed "map: markConds" (markConds memo.clock old g'), n + 1, events, false)
        work := work ++ new.reverse
      | none =>
        seg.leaves.modify (·.extract 0 ends)
        if progress then progressLine s!"the run stops here:\n{← ppGoal g}"
        -- with `check.debug`, why each alternative of the step fails
        let hints : Syntax.TSepArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase,
          `Lean.Parser.Tactic.simpLemma] "," := ⟨memo.args⟩
        let hgv := mkIdent `hgv
        debugStep g #[("check_extra_step", ← `(tactic| check_extra_step [$hints,*])),
          ("check_split", ← `(tactic| check_split)),
          ("check_step", ← `(tactic| (vm_not_at_loop_head; check_mark_pos; check_step [$hgv:ident, $hints,*]))),
          ("check_fast_step", ← `(tactic| check_fast_step [$hgv:ident, $hints,*])),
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
  /-- The paths "the state of `COMMIT` stays, whatever the exit code" of the nodes gone through (`MapHooks.commit`): the
  constructor, the variables and conditions up to the node, the type of the node's end (over its own). -/
  stays : Array (Name × Array Expr × Expr) := #[]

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

/-- The node (not a loop) that the end `l` with the outcome `body` goes on in, with its arguments (first the
predicates of the loops around it). -/
def NodeLeaf.rest? (l : NodeLeaf) (nodes : Std.HashMap Name MapNode) (body : Expr) :
    MetaM (Option (Name × Array Expr)) := do
  let .call c := l.kind | return none
  unless (nodes[c]?).any (!·.loop) do return none
  let args ← forallBoundedTelescope body (some 4) fun es _ => do
    let h ← inferType es[3]!
    return h.getAppArgs.extract 0 (h.getAppNumArgs - 3)
  return some (c, args)

/-- Whether the path has accepted its gas. -/
def MapAcc.accepted (acc : MapAcc) : Bool :=
  acc.trail.any fun | .inr e => e.what == "ACCEPT" || e.what == "SETGASLIMIT" | _ => false

/-- Whether the outcome `body` of an end with the variables and conditions `fs` is "this state is committed, whatever the exit
code": the exit code is a variable of its own. -/
def isStay (l : NodeLeaf) (fs : Array Expr) (body : Expr) : Bool :=
  l.kind == .commit && !body.isForall && body.getAppNumArgs ≥ 3 && fs.contains (body.getAppArgs[body.getAppNumArgs - 3]!)

/-- The end "this state is committed, whatever the exit code" with the outcome `body`, on a path with the conditions `hyps`, as
one of those met before on it (`stays`): a node cut after a `COMMIT` says it anew. The constructor and its arguments. -/
def stayAgain? (stays : Array (Name × Array Expr × Expr)) (hyps : Array Expr) (body : Expr) :
    MetaM (Option (Name × Array Expr)) := do
  let last (e : Expr) : Array Expr := e.getAppArgs.extract (e.getAppNumArgs - 3) e.getAppNumArgs
  for (ctor, pre, ty) in stays.reverse do
    let s ← saveState
    let (ms, _, c) ← forallMetaTelescope ty
    let mut ok := true
    for (a, b) in (last c).zip (last body) do ok := ok && (← withReducible (isDefEq a b))
    for m in ms do
      if !ok || (← m.mvarId!.isAssigned) then continue
      let t ← instantiateMVars (← inferType m)
      ok := false
      unless ← isProp t do continue
      for h in hyps do
        let ht ← inferType h
        if ← pure (← isProp ht) <&&> withReducible (isDefEq t ht) then
          m.mvarId!.assign h
          ok := true
          break
    if ok then
      let args ← ms.mapM instantiateMVars
      s.restore
      return some (ctor, pre ++ args)
    s.restore
  return none

/-- The ends of the node `name` applied to `args` gone through, one after another: `k` of the path so
far (with the variables and conditions of the end added), the end and its outcome, for every end that
is not another node (not a loop), which is gone through in its place; it gives the constructor of the path. An end that says
again that the state of a `COMMIT` stays is passed over (`stayAgain?`). An end that commits nothing is listed once,
on the first path that comes there (once more if that had not accepted its gas and another has): `seen`. -/
def walkNode (nodes : Std.HashMap Name MapNode) (seen : IO.Ref (Std.HashSet (Name × Nat × Bool)))
    (k : MapAcc → NodeLeaf → Expr → MetaM Name) :
    (depth : Nat) → (name : Name) → (args : Array Expr) → MapAcc → MetaM Unit
  | 0, _, _, _ => throwError "contract_map: the nodes are too deep"
  | depth + 1, name, args, acc => do
    let some node := nodes[name]? | throwError "contract_map: no node {name}"
    let mut stays := acc.stays
    for (l, i) in node.leaves.zipIdx do
      if l.kind == .fail then
        let key := (name, i, acc.accepted)
        if (← seen.get).contains key then continue
        seen.modify (·.insert key)
      let ty ← instantiateForall l.type (args.extract 0 node.nparams)
      let before := stays
      let stay? ← forallBoundedTelescope ty (some (l.nvars + l.nconds)) fun fs body => do
        let pre := acc.fs
        let acc := { l.acc acc fs with stays := before }
        -- a node in a loop: its other arguments by equations
        let pats ← if node.nidx == 0 then pure #[] else
          forallTelescope body fun _ concl => return concl.getAppArgs.extract node.nparams (node.nparams + node.nidx)
        let eqs ← (pats.zip (args.extract node.nparams args.size)).mapM fun (p, a) => mkEq p a
        withLocalDeclsDND (eqs.map fun e => (`h_, e)) fun hs => do
          let acc := { acc with fs := acc.fs ++ hs, binders := acc.binders ++ hs.map fun _ => (true, none)
                                trail := (Array.range hs.size).map (fun i => .inl (acc.fs.size + i)) ++ acc.trail }
          match ← l.rest? nodes body with
          | some (c, args') =>
            walkNode nodes seen k depth c args' acc
            return none
          | none =>
            let stay := isStay l fs body
            if stay && (← stayAgain? before acc.fs body).isSome then return none
            let ctor ← k acc l body
            return if stay && hs.isEmpty then some (ctor, pre, ty) else none
      if let some s := stay? then stays := stays.push s

/-- `body`, the outcome of an end of a node, with the inductive `path` applied to `ps` in the place of
the node in its conclusion. -/
def pathOutcome (path : Name) (ps : Array Expr) (body : Expr) : MetaM Expr :=
  forallTelescope body fun es concl => do
    let a := concl.getAppArgs
    mkForallFVars es (mkAppN (mkConst path) (ps ++ a.extract (a.size - 3) a.size))

/-- Proves that the node `name` applied to `args` is in `path` applied to `ps`: by cases, the ends in
the order of `walkNode`, the constructors of `path` numbered by `count`. -/
def pathProof (nodes : Std.HashMap Name MapNode) (path : Name) (ps : Array Expr) (count : IO.Ref Nat) :
    (depth : Nat) → (name : Name) → (args : Array Expr) → (acc : Array Expr) → (stays : Array (Name × Array Expr × Expr)) → MetaM Expr
  | 0, _, _, _, _ => throwError "contract_map: the nodes are too deep"
  | depth + 1, name, args, acc, stays0 => do
    let some node := nodes[name]? | throwError "contract_map: no node {name}"
    let int := mkConst ``Int
    let cell := mkConst ``Cell
    withLocalDeclD `exit int fun e => withLocalDeclD `c4 cell fun a => withLocalDeclD `c5 cell fun b =>
      withLocalDeclD `h (mkAppN (mkConst name) (args ++ #[e, a, b])) fun h => do
        let motive ← mkLambdaFVars #[e, a, b, h] (mkAppN (mkConst path) (ps ++ #[e, a, b]))
        let mut minors := #[]
        let mut stays := stays0
        for l in node.leaves do
          if l.kind == .fail then continue
          let ty ← instantiateForall l.type args
          let before := stays
          let (minor, stay?) ← forallBoundedTelescope ty (some (l.nvars + l.nconds)) fun fs body => do
            let sub? := match l.kind with
              | .call c => if (nodes[c]?).any (!·.loop) then some c else none
              | _ => none
            match sub? with
            | some c => forallBoundedTelescope body (some 4) fun es _ => do
                let ht ← inferType es[3]!
                let args' := ht.getAppArgs.extract 0 (ht.getAppNumArgs - 3)
                let p ← pathProof nodes path ps count depth c args' (acc ++ fs) before
                return (← mkLambdaFVars (fs ++ es) (p.beta es), none)
            | none => forallTelescope body fun es _ => do
                let stay := isStay l fs body
                if stay then
                  if let some (ctor, args) ← stayAgain? before (acc ++ fs) body then
                    return (← mkLambdaFVars fs (mkAppN (mkConst ctor) (ps ++ args)), none)
                let k ← count.modifyGet fun k => (k + 1, k + 1)
                let ctor := path ++ Name.mkSimple s!"p{k}"
                return (← mkLambdaFVars (fs ++ es) (mkAppN (mkConst ctor) (ps ++ acc ++ fs ++ es)),
                  if stay then some (ctor, acc, ty) else none)
          if let some s := stay? then stays := stays.push s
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
    walkNode nodes (← IO.mkRef {}) (fun acc l body => do
      if (← out.get).size ≥ 20 * limit || (← count.get) ≥ limit then
        over.set true
        throwError "contract_map: more than {limit} paths"
      let ty ← instantiateMVars (← mkForallFVars (ps ++ acc.fs) (← pathOutcome path ps body))
      if ty.hasFVar then throwError "contract_map: a path is not closed"
      let ctor ← if l.kind == .fail then pure Name.anonymous else do
        let k ← count.modifyGet fun k => (k + 1, k + 1)
        pure (if named then path ++ Name.mkSimple s!"p{k}" else l.ctor)
      out.modify (·.push { kind := l.kind, ctor, type := ty, binders := acc.binders, trail := acc.trail,
                           via := acc.via, pos := l.pos })
      return ctor) 1000 root ps {}
  catch ex => unless ← over.get do throw ex
  if ← over.get then return none
  return some (← out.get)

/-- How many paths that commit the node `name` unfolds into, those that say again that the state of a `COMMIT` stays not counted, and
how many ends in all (`walkNode` goes through each): by the nodes, before they are gone through. -/
def countPaths (nodes : Std.HashMap Name MapNode) (memo : IO.Ref (Std.HashMap Name (Nat × Nat))) :
    (depth : Nat) → (name : Name) → BaseIO (Nat × Nat)
  | 0, _ => return (0, 0)
  | depth + 1, name => do
    if let some r := (← memo.get)[name]? then return r
    let some node := nodes[name]? | return (0, 0)
    let mut paths := 0
    let mut ends := 0
    for l in node.leaves do
      match l.kind with
      | .call c =>
        if (nodes[c]?).any (!·.loop) then
          let (p, e) ← countPaths nodes memo depth c
          paths := paths + p; ends := ends + e
        else paths := paths + 1; ends := ends + 1
      | .fail => ends := ends + 1
      | _ =>
        let concl := l.type.getForallBody
        let stay := l.kind == .commit && l.type.getNumHeadForalls == l.nvars + l.nconds && concl.getAppNumArgs ≥ 3 &&
          (concl.getAppArgs[concl.getAppNumArgs - 3]!).isBVar
        paths := paths + (if stay then 0 else 1); ends := ends + 1
    memo.modify (·.insert name (paths, ends))
    return (paths, ends)

/-- The nodes unfolded into the paths of the run, from the root node: the inductive `path` with a constructor
for each and the proof that the root node is in it, a function of the parameters `ps`. With more than
`map.maxPaths` paths, `none`. -/
def flattenNode (nodes : Std.HashMap Name MapNode) (root path : Name) (ps : Array Expr) :
    MetaM (Option (Array MapPath × Expr)) := do
  let most := map.maxPaths.get (← getOptions)
  let (n, ends) ← countPaths nodes (← IO.mkRef {}) 1000 root
  if check.progress.get (← getOptions) then progressLine s!"{nodes.size} nodes: {n} paths that commit, {ends} ends in all"
  if n > most || ends > 20 * most then return none
  let some paths ← collectPaths nodes root path ps true most | return none
  let outTy := mkForall `exit .default (mkConst ``Int) (mkForall `c4 .default (mkConst ``Cell)
    (mkForall `c5 .default (mkConst ``Cell) (mkSort levelZero)))
  let indTy ← mkForallFVars ps outTy
  let ctors := paths.toList.filterMap fun p =>
    if p.kind == .fail then none else some ({ name := p.ctor, type := p.type } : Constructor)
  addDecl (.inductDecl [] ps.size [{ name := path, type := indTy, ctors }] false)
  mkRecOn path
  mkCasesOn path
  let pf ← pathProof nodes path ps (← IO.mkRef 0) 1000 root ps #[] #[]
  return some (paths, ← mkLambdaFVars ps pf)

/-- `check_map_layouts`: every cell known to be ordinary (`c.special = false`: the message, the data) whose bits
no hypothesis says gets its bits and its references as variables, so that its fields are named as the code reads. -/
elab "check_map_layouts" : tactic => withMainContext do
  let mut g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, lhs, rhs) := (← instantiateMVars d.type).eq? | continue
    unless lhs.isAppOfArity ``Cell.special 1 && lhs.appArg!.isFVar && rhs.isConstOf ``Bool.false do continue
    let c := lhs.appArg!
    let known ← g.withContext do return (← hypOf? ``Cell.bits c).isSome || (← hypOf? ``Cell.refs c).isSome
    if known then continue
    let pf ← g.withContext <| mkAppM ``parts_any #[c]
    let (_, g') ← (← g.assert `hparts (← inferType pf) pf).intro1P
    replaceMainGoal [g']
    let h := mkIdent `hparts
    evalTactic (← `(tactic| obtain ⟨⟨rest, hbits⟩, ⟨restRefs, hrefs⟩⟩ := $h))
    g ← getMainGoal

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
    if (← mapsBegun.get).isNone then mapsBegun.set (some t0)
    let begun := (← mapsBegun.get).getD t0
    let e ← Term.elabTermAndSynthesize run none
    let e ← instantiateMVars e
    let opts ← getOptions
    let maxSteps := check.maxSteps.get opts
    let hb := match check.stepHeartbeats.get opts with | 0 => 400000 | h => h
    let budget0 := if maxSteps == 0 then 1000000000 else maxSteps
    let memo : MapMemo := {
      ns, nodes := ← IO.mkRef #[], thms := ← IO.mkRef {}, positions := ← IO.mkRef {},
      visited := ← IO.mkRef {}, hits := ← IO.mkRef 0, clock := ← IO.mkRef 1, budget := ← IO.mkRef budget0,
      args := args.elemsAndSeps, start := t0,
      deadline := match map.seconds.get opts with
        | 0 => none
        | n => some (t0 + (begun + 1000 * n - t0) / max 1 (map.share.get opts)) }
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
        let seg : MapSeg := { q, leaves := ← IO.mkRef #[] }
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
          evalTactic (← `(tactic| all_goals check_init [$args,*]))
          evalTactic (← `(tactic| all_goals check_map_env))
          evalTactic (← `(tactic| all_goals check_map_layouts))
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
      if check.progress.get opts then
        let parts := (← partTimes.get).toArray.qsort fun a b => a.2.2 > b.2.2
        for (what, n, ns) in parts.extract 0 40 do progressLine s!"  {what}: {n} times, {ns / 1000000} ms"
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
