import TvmLean.Proofs.Check.Loops
import TvmLean.Proofs.Check.Layout
import TvmLean.Proofs.Layout.DictVals

/-!
# Loops whose invariant the run finds

`exploreLoop` (TvmLean/Proofs/Check/Tactic.lean) runs the iterations of a loop with a guess of what they
change (`LoopGuess`): of each stack entry, that it is the same at every iteration, or any value of some
shapes (`null`, an integer, a cell with facts about it, a slice, ...); of the data, that it is not set, or
satisfies the invariant. Here:

* `check_loop_auto id`: the loop rule (`loopRuleWith`) with the guess of the loop `id` as its invariant
  (`AutoInv id`);
* `check_loop_back`: a path back at the head: the state there has the guess (each entry on its own); one
  that does not makes the guess weaker, and the loop is run again;
* `check_loop_left id`: whether a path is out of the loop.

The facts about a cell are those of the context at the head, or where a path is back, of the forms
`Dict.WF (some c) n`, `Dict.Vals P (some c) n` and `SafeActs c`; one that a path does not keep is dropped. Of a
cell that changes (or the cell a slice is of) one relation to the cell of the loop head is tried too, that of a walk
over an action list (`walkFact`). So the invariants found are of the form "each entry on its own": another relation of
two entries, or of an entry and the data, is not among them, nor a bound of an integer; those are given by the user (`-- contract-check: loop k Q`), tried first.
Soundness needs nothing of the guess: the rule and the way back are proved.
-/

namespace TvmLean.Check

open Lean Meta Elab Tactic

/-- The invariant of the loop `id`, found by its runs. -/
def AutoInv (_id : Nat) (p : Prop) : Prop := p

/-- The stack entries written out, the top first. -/
def stackEntries (S : Expr) : MetaM (Array Expr) := do
  unless TvmLean.Exec.isVmStateMk S do throwError "check_loop_auto: the state is not written out"
  let some i := (getStructureFields (← getEnv) ``VmState).idxOf? `stack | throwError "check_loop_auto: the stack"
  let mut stk := S.getArg! i
  let mut out := #[]
  for _ in [0:256] do
    unless stk.isAppOfArity ``Array.push 3 do break
    out := out.push (stk.getArg! 2)
    stk := stk.getArg! 1
  return out

/-- The shape of a value and what it holds. -/
def valueShape (v : Expr) : MetaM (ValueShape × Option Expr) := do
  let v ← whnfR (← instantiateMVars v)
  if v.isConstOf ``Value.null then return (.null, none)
  if v.isAppOfArity ``Value.cell 1 then return (.cell, some v.appArg!)
  if v.isAppOfArity ``Value.slice 1 then
    let sl := v.appArg!
    if sl.isAppOfArity ``Slice.ofCell 1 then return (.start, some sl.appArg!)
    return (.slice, some sl)
  if v.isAppOfArity ``Value.builder 1 then return (.builder, some v.appArg!)
  if v.isAppOfArity ``Value.int 1 then
    let i ← whnfR v.appArg!
    if i.isAppOfArity ``IntVal.num 1 then return (.int, some i.appArg!)
    if i.isConstOf ``IntVal.nan then return (.nan, none)
  return (.any, none)

/-- The facts of the context about the cell `c`, as predicates on the cell; only of the variables `vars`,
if given. -/
def cellFacts (c : Expr) (vars : Option FVarIdSet := none) : MetaM (Array Expr) := do
  let mut out := #[]
  let someC ← mkAppM ``Option.some #[c]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let isFact := (ty.isAppOfArity ``Dict.WF 2 && ty.getArg! 0 == someC) ||
      (ty.isAppOfArity ``Dict.Vals 3 && ty.getArg! 1 == someC) || (ty.isAppOfArity ``SafeActs 1 && ty.appArg! == c)
    unless isFact do continue
    let f := Expr.lam `c (mkConst ``Cell) (← kabstract ty c) .default
    if f.hasLooseBVars then continue
    if let some vars := vars then
      if (collectFVars {} f).fvarIds.any (!vars.contains ·) then continue
    unless out.contains f do out := out.push f
  return out

/-- A node of an action list whose first 32 bits, read in any way (`x`), are the tag of `action_send_msg`: the walk goes
on at its first reference. -/
theorem walk_of_tag {c node : Cell} {x : BitString} (h : SafeActs node → SafeActs c) (hx : node.bits.extract 0 32 = x)
    (ht : x = natToBits 0x0ec3c86d 32) : SafeActs node.refs[0]! → SafeActs c :=
  fun h' => h (SafeActs.sendTag (hx.trans ht) h')

theorem readBits_ofCell (node : Cell) (n : Nat) (h : n = 32) : node.bits.extract 0 32 = (Slice.ofCell node).readBits n := by
  subst h; rfl

/-- `SafeActs m → SafeActs c`, a step of a walk: `m` is the first reference of a node of the walk (a hypothesis
`SafeActs node → SafeActs c`) of which the path knows the tag: by the condition of `SDBEGINS`, or by the layout of its
bits. -/
def closeWalk (g : MVarId) : TacticM Bool := g.withContext do
  let .forallE _ a b _ ← whnfR (← instantiateMVars (← g.getType)) | return false
  unless a.isAppOfArity ``SafeActs 1 && b.isAppOfArity ``SafeActs 1 do return false
  let tag ← mkAppM ``natToBits #[mkNatLit 0x0ec3c86d, mkNatLit 32]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let .forallE _ x y _ := (← instantiateMVars d.type).consumeMData | continue
    unless x.isAppOfArity ``SafeActs 1 && y.isAppOfArity ``SafeActs 1 do continue
    unless ← withReducible (isDefEq y b) do continue
    let node := x.appArg!
    if ← withReducible (isDefEq node a.appArg!) then
      g.assign d.toExpr
      return true
    let next ← mkAppM ``getElem! #[← mkAppM ``Cell.refs #[node], mkNatLit 0]
    unless ← withTransparency .instances (isDefEq next a.appArg!) do continue
    -- the tag: a condition of the path on the bits read, else what the layout says of them
    let isTag (e : Expr) : MetaM (Option Expr) := do
      let some bits := litArray? e | return none
      -- (another literal is not the tag: `mkDecideProof` does not evaluate what it states)
      unless bits == (natToBits 0x0ec3c86d 32).toList.map (mkConst <| if · then ``Bool.true else ``Bool.false) do return none
      return some (← mkDecideProof (← mkEq e tag))
    let mut found : Option (Expr × Expr) := none
    for (r, l, h) in ← litHyps do
      if found.isSome then break
      let some ht ← isTag l | continue
      if r.isAppOfArity ``Slice.readBits 2 then
        unless ← withTransparency .instances (isDefEq (r.getArg! 0) (← mkAppM ``Slice.ofCell #[node])) do continue
        let some n ← getNatValue? (← whnf (r.getArg! 1)) | continue
        if n == 32 then
          let hn ← mkDecideProof (← mkEq (r.getArg! 1) (mkNatLit 32))
          found := some (← mkEqTrans (← mkAppM ``readBits_ofCell #[node, r.getArg! 1, hn]) h, ht)
      else
        let want ← mkAppM ``Array.extract #[← mkAppM ``Cell.bits #[node], mkNatLit 0, mkNatLit 32]
        if ← withTransparency .instances (isDefEq r want) then found := some (← mkExpectedTypeHint h (← mkEq want l), ht)
    if found.isNone then
      if let some (e, h) ← cutCell node (mkNatLit 0) (mkNatLit 32) false then
        if let some ht ← isTag e then found := some (h, ht)
        else
          for (r, l, h') in ← litHyps do
            if r == e then if let some ht ← isTag l then found := some (← mkEqTrans h h', ht)
    let some (hx, ht) := found | continue
    let pf ← mkAppM ``walk_of_tag #[d.toExpr, hx, ht]
    g.assign (← mkExpectedTypeHint pf (← g.getType))
    return true
  return false

/-- `check_walk_close`: `closeWalk`. -/
elab "check_walk_close" : tactic => do
  unless ← closeWalk (← getMainGoal) do throwError "check_walk_close: no walk"
  replaceMainGoal []

/-- What a walk over an action list keeps, tried of every cell that changes from one iteration to the next: the list
that starts at the cell `c` of the loop head holds only actions a contract without `SETCODE` sends if the list that
starts at the cell of this iteration does (`SafeActs.walk_sdbegins`). -/
def walkFact (c : Expr) : Expr :=
  .lam `node (mkConst ``Cell) (.forallE `h (mkApp (mkConst ``SafeActs) (.bvar 0)) (mkApp (mkConst ``SafeActs) c) .default) .default

/-- A fact about a cell (`cellFacts`, `walkFact`) from the context. -/
def proveFact (p : Expr) : TacticM (Option Expr) := do
  let m ← mkFreshExprSyntheticOpaqueMVar p
  if p.isArrow then
    let some [] ← tryTac m.mvarId! (← `(tactic| first | exact id | check_walk_close | safe_walk_close)) 60000 | do
      -- what is known of the cells of the walk, on the checker's output
      if check.progress.get (← getOptions) then
        let vars := (collectFVars {} p).fvarSet
        let mut known := ""
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let ty ← instantiateMVars d.type
          if ← isProp ty then
            if (collectFVars {} ty).fvarIds.any vars.contains && (ty.find? (·.isAppOf ``VmState.runWith)).isNone then
              known := known ++ s!"\n    {(← ppExpr ty).pretty.take 400}"
        progressLine s!"  a walk over an action list is not kept: {(← ppExpr p).pretty.take 300}, from:{known}"
      return none
    return some (← instantiateMVars m)
  let some [] ← tryTac m.mvarId! (← `(tactic| first | with_reducible assumption | acts_close)) 20000 | return none
  return some (← instantiateMVars m)

/-- What the guess says of the entry `v` (`t`: the entry at the loop head). -/
def entryProp (e : EntryGuess) (v t : Expr) : MetaM Expr := do
  match e with
  | .same => mkEq v t
  | .any shapes facts _ =>
    if shapes.contains .any || shapes.isEmpty then return mkConst ``True
    let ofShape (s : ValueShape) : MetaM Expr := do
      let ex (α : Expr) (f : Expr → MetaM Expr) (facts : Array Expr := #[]) : MetaM Expr :=
        withLocalDeclD `x α fun x => do
          let mut ps := #[← mkEq v (← f x)]
          for p in facts do ps := ps.push (p.beta #[x])
          mkAppM ``Exists #[← mkLambdaFVars #[x] (← conj ps)]
      match s with
      | .null => mkEq v (mkConst ``Value.null)
      | .nan => mkEq v (← mkAppM ``Value.int #[mkConst ``IntVal.nan])
      | .int => ex (mkConst ``Int) fun x => do mkAppM ``Value.int #[← mkAppM ``IntVal.num #[x]]
      | .cell => ex (mkConst ``Cell) (fun x => mkAppM ``Value.cell #[x]) facts
      | .slice => ex (mkConst ``Slice) fun x => mkAppM ``Value.slice #[x]
      | .start => ex (mkConst ``Cell) (fun x => do mkAppM ``Value.slice #[← mkAppM ``Slice.ofCell #[x]]) facts
      | .builder => ex (mkConst ``Builder) fun x => mkAppM ``Value.builder #[x]
      | .any => return mkConst ``True
    let ps ← shapes.mapM ofShape
    let mut r := ps.back!
    for p in ps.pop.reverse do r ← mkAppM ``Or #[p, r]
    return r
where
  conj (ps : Array Expr) : MetaM Expr := do
    let mut r := ps.back!
    for p in ps.pop.reverse do r ← mkAppM ``And #[p, r]
    return r

/-- Why an entry does not have what the guess says. -/
inductive EntryMiss where
  | shape
  | facts (idx : Array Nat)

/-- A proof of `v = t` for entries that are the same, or integers that are equal by linear arithmetic. -/
def proveSame (v t : Expr) : TacticM (Option Expr) := do
  if ← withReducible (isDefEq v t) then return some (← mkEqRefl v)
  let (sv, a?) ← valueShape v
  let (st, b?) ← valueShape t
  unless sv == .int && st == .int do return none
  let some a := a? | return none
  let some b := b? | return none
  let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq a b)
  let some [] ← tryTac m.mvarId! (← `(tactic| omega)) 20000 | return none
  let f ← withLocalDeclD `x (mkConst ``Int) fun x => do
    mkLambdaFVars #[x] (← mkAppM ``Value.int #[← mkAppM ``IntVal.num #[x]])
  return some (← mkExpectedTypeHint (← mkCongrArg f (← instantiateMVars m)) (← mkEq v t))

/-- A proof of `p`, what the guess says of the entry `v` (`entryProp`), or why there is none. -/
def proveEntry (p v : Expr) : TacticM (Except EntryMiss Expr) := do
  let p ← instantiateMVars p
  if p.isConstOf ``True then return .ok (mkConst ``True.intro)
  -- the cases, each as a proposition and what makes the whole of its proof
  let mut cases : Array Expr := #[]
  let mut rest := p
  for _ in [0:16] do
    unless rest.isAppOfArity ``Or 2 do break
    cases := cases.push (rest.getArg! 0)
    rest := rest.getArg! 1
  cases := cases.push rest
  let whole (i : Nat) (h : Expr) : MetaM Expr := do
    let mut pf := h
    let mut ty := cases[i]!
    if i + 1 < cases.size then
      let mut r := cases.back!
      for q in (cases.extract (i + 1) (cases.size - 1)).reverse do r := mkApp2 (mkConst ``Or) q r
      pf := mkApp3 (mkConst ``Or.inl) ty r pf
      ty := mkApp2 (mkConst ``Or) ty r
    for q in (cases.extract 0 i).reverse do
      pf := mkApp3 (mkConst ``Or.inr) q ty pf
      ty := mkApp2 (mkConst ``Or) q ty
    return pf
  let (_, payload?) ← valueShape v
  for h : i in [0:cases.size] do
    let q := cases[i]
    if let some (_, _, t) := q.eq? then
      if let some pf ← proveSame v t then return .ok (← whole i pf)
    else if q.isAppOfArity ``Exists 2 then
      let some x := payload? | continue
      unless ← withReducible (isDefEq (← inferType x) (q.getArg! 0)) do continue
      let mut body := (mkApp (q.getArg! 1) x).headBeta
      let eqTy := if body.isAppOfArity ``And 2 then body.getArg! 0 else body
      let some (_, l, r) := eqTy.eq? | continue
      unless ← withReducible (isDefEq l r) do continue
      -- the facts of the cell
      let mut missing := #[]
      let mut pfs := #[(← mkExpectedTypeHint (← mkEqRefl l) eqTy, eqTy)]
      let mut j := 0
      while body.isAppOfArity ``And 2 do
        body := body.getArg! 1
        let f := (if body.isAppOfArity ``And 2 then body.getArg! 0 else body).headBeta
        match ← proveFact f with
        | some pf => pfs := pfs.push (pf, f)
        | none => missing := missing.push j
        j := j + 1
      unless missing.isEmpty do return .error (.facts missing)
      let mut pf := pfs.back!.1
      let mut ty := pfs.back!.2
      for (h, t) in pfs.pop.reverse do
        pf := mkApp4 (mkConst ``And.intro) t ty h pf
        ty := mkApp2 (mkConst ``And) t ty
      return .ok (← whole i (← mkAppOptM ``Exists.intro #[none, q.getArg! 1, x, pf]))
  return .error .shape

/-- The state at the head of a loop has the loop's invariant (`∃ holes, (st = S[holes] ∧ jumps < bound) ∧
(SafeActs c5 ∧ AutoInv id p)`): each part proved; with `widen`, the guess of the loop made weaker where a
part is not, and the loop marked to be run again. -/
def solveInvAuto (g : MVarId) (widen : Bool) : TacticM Unit := do
  let mut g := g
  for _ in [0:300] do
    let ty ← whnfR (← instantiateMVars (← g.getType))
    unless ty.isAppOfArity ``Exists 2 do break
    let α := ty.getArg! 0
    let p := ty.getArg! 1
    let w ← mkFreshExprMVar α
    let g' ← mkFreshExprMVar (mkApp p w).headBeta
    g.assign (← mkAppOptM ``Exists.intro #[α, p, w, g'])
    g := g'.mvarId!
  let ty ← whnfR (← instantiateMVars (← g.getType))
  unless ty.isAppOfArity ``And 2 && (ty.getArg! 0).isAppOfArity ``And 2 && (ty.getArg! 1).isAppOfArity ``And 2 do
    throwError "check_loop_auto: not the invariant"
  let some (_, a, b) := ((ty.getArg! 0).getArg! 0).eq? | throwError "check_loop_auto: not an equation"
  let inv := (ty.getArg! 1).getArg! 1
  unless inv.isAppOfArity ``AutoInv 2 do throwError "check_loop_auto: not a loop of check_loop_auto"
  let some id := (inv.getArg! 0).nat? <|> (inv.getArg! 0).rawNatLit? | throwError "check_loop_auto: the loop"
  -- the state is that of the head but for the holes: compared part by part, so that a part that
  -- differs is known
  let mut differs : Array Name := #[]
  if ← withReducible (isDefEq a b) then pure () else
    let a ← instantiateMVars a
    unless TvmLean.Exec.isVmStateMk a && TvmLean.Exec.isVmStateMk b do
      throwError "check_loop_auto: the state is not written out"
    let compare (S : Name) (a b : Expr) : MetaM (Array Name) := do
      let mut out := #[]
      for (x, y, f) in a.getAppArgs.zip (b.getAppArgs.zip (getStructureFields (← getEnv) S)) do
        unless ← withReducible (isDefEq x y) do out := out.push f
      return out
    differs ← compare ``VmState a b
    if differs.contains `regs then
      let some i := (getStructureFields (← getEnv) ``VmState).idxOf? `regs | throwError "check_loop_auto"
      let r := a.getArg! i
      let r' := b.getArg! i
      if r.isAppOfArity ``Regs.mk 7 && r'.isAppOfArity ``Regs.mk 7 then
        differs := differs.erase `regs ++ (← compare ``Regs r r')
  if differs.contains `c0 || differs.contains `cc then throwError "check_loop_auto: another loop"
  let runs ← loopGuesses.get
  let mut guess := runs.guesses.getD id {}
  let mut weaker := false
  if differs == #[`c4] && widen && !guess.data then
    guess := { guess with data := true }
    weaker := true
  else unless differs.isEmpty do
    progressLine s!"  the loop's iterations change more than its stack and the data: {differs}"
    if check.debug.get (← getOptions) then progressLine s!"  the state back at the head: {← ppExpr a}\n  at the head: {← ppExpr b}"
    throwError "check_loop_auto: an iteration changes {differs}"
  let hc ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars ((ty.getArg! 0).getArg! 1))
  let r ← Tactic.run hc.mvarId! do
    evalTactic (← `(tactic| first | decide | (simp only [freeNestedContJump]; omega)))
  unless r.isEmpty do throwError "check_loop_auto: the bound of the jump counter"
  let h5 ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars ((ty.getArg! 1).getArg! 0))
  let r ← Tactic.run h5.mvarId! do evalTactic (← `(tactic| vm_c5_close))
  unless r.isEmpty do throwError "check_loop_auto: the invariant of c5"
  -- the entries
  let mut rest ← instantiateMVars (inv.getArg! 1)
  let mut proofs : Array (Expr × Expr) := #[]
  let mut entries := guess.entries
  for i in [0:entries.size] do
    let last := !rest.isAppOfArity ``And 2
    let p := if last then rest else rest.getArg! 0
    rest := if last then mkConst ``True else rest.getArg! 1
    -- (the entry: the left side of the first equation)
    let v? := (p.find? fun x => x.isAppOfArity ``Eq 3 && (x.getArg! 0).isConstOf ``Value).map (·.getArg! 1)
    let v := v?.getD (mkConst ``Value.null)
    match ← proveEntry p v with
    | .ok pf => proofs := proofs.push (pf, p)
    | .error miss =>
      unless widen do throwError "check_loop_auto: the invariant does not hold at the head"
      weaker := true
      let (s, payload?) ← valueShape v
      let vars := (runs.headVars.get? id).getD {}
      let factsHere : MetaM (Array Expr) := do
        if s == .cell || s == .start then cellFacts payload?.get! (some vars) else return #[]
      match entries[i]!, miss with
      | .same, _ =>
        let t? := p.eq?.map (·.2.2)
        let (st, head?) ← match t? with
          | some t => valueShape t
          | none => pure (.any, none)
        let known := st == .cell || st == .start
        let facts ← if known then pure #[walkFact head?.get!] else factsHere
        entries := entries.set! i (.any (if st == s then #[s] else #[st, s]) facts known)
      | .any shapes facts fresh, .shape =>
        let facts ← if s == .cell || s == .start then factsHere else pure facts
        entries := entries.set! i (.any (shapes.push s) facts fresh)
      | .any shapes facts fresh, .facts idx =>
        let facts := (facts.zipIdx.filter fun (_, j) => !idx.contains j).map (·.1)
        entries := entries.set! i (.any shapes facts fresh)
  if weaker then
    if check.progress.get (← getOptions) then
      let show' : EntryGuess → MetaM String
        | .same => pure "same"
        | .any shapes facts _ => do
          return s!"{shapes.map fun s => ((repr s).pretty.splitOn ".").getLast!}{← facts.mapM fun f => do return ((← ppExpr f).pretty.take 60)}"
      for i in [0:entries.size] do
        let (a, b) := (← show' guess.entries[i]!, ← show' entries[i]!)
        if a != b then progressLine s!"  entry {i} from the top: {a} -> {b}"
      if differs == #[`c4] then progressLine "  the data"
    loopGuesses.modify fun r => { r with guesses := r.guesses.insert id { guess with entries }, again := some id }
    throwError "check_loop_auto: an iteration changes more than guessed"
  -- the data
  if guess.data then
    let m ← mkFreshExprSyntheticOpaqueMVar rest
    unless ← closeUserFact m.mvarId! #[] do
      throwError "check_loop_auto: the data an iteration sets does not satisfy the invariant"
    proofs := proofs.push (← instantiateMVars m, rest)
  if proofs.isEmpty then proofs := #[(mkConst ``True.intro, mkConst ``True)]
  let mut pf := proofs.back!.1
  let mut pty := proofs.back!.2
  for (h, t) in proofs.pop.reverse do
    pf := mkApp4 (mkConst ``And.intro) t pty h pf
    pty := mkApp2 (mkConst ``And) t pty
  let whole ← mkAppM ``And.intro
    #[← mkAppM ``And.intro #[← mkEqRefl a, hc], ← mkAppM ``And.intro #[h5, ← mkExpectedTypeHint pf inv]]
  g.assign (← mkExpectedTypeHint whole ty)

/-- The hypotheses of the loops being run (`ih`), the last first. -/
def loopHyps : MetaM (Array LocalDecl) := do
  let ihs := (← getLCtx).foldl (init := #[]) fun acc d =>
    if d.userName == `ih && !d.isImplementationDetail then acc.push d else acc
  return ihs.reverse

/-- The body of the loop a continuation loops on (`c0` at a loop head, or inside the body). -/
def loopBody? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``Continuation.whileCond 3 || e.isAppOfArity ``Continuation.whileBody 3 then some (e.getArg! 1)
  else if e.isAppOfArity ``Continuation.untilBody 2 || e.isAppOfArity ``Continuation.repeatBody 3 ||
    e.isAppOfArity ``Continuation.againBody 1 then some (e.getArg! 0)
  else none

/-- `c0` of a state written out. -/
def c0Of? (S : Expr) : MetaM (Option Expr) := do
  unless TvmLean.Exec.isVmStateMk S do return none
  let some i := (getStructureFields (← getEnv) ``VmState).idxOf? `regs | return none
  let r := S.getArg! i
  unless r.isAppOfArity ``Regs.mk 7 do return none
  return some (← whnfR (r.getArg! 0))

/-- The state of the head in the hypothesis of a loop (its invariant's `st = S[holes]`). -/
def headOf? (ih : Expr) : Option Expr :=
  ih.find? fun x => TvmLean.Exec.isVmStateMk x

@[tactic checkLoopAuto] def evalCheckLoopAuto : Tactic := fun stx => withMainContext do
  let id := stx[1].isNatLit?.getD 0
  -- the state in the form the steps of an iteration leave it in (`cleanGoal`), or the hypothesis would not fit it
  cleanGoal #[]
  withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some S := Exec.runState? t | throwError "check_loop_auto: no run in the goal"
  let ts ← stackEntries S
  -- not a loop that is being run: its way back was not closed
  let some c0 ← c0Of? S | throwError "check_loop_auto: the registers are not written out"
  let some body := loopBody? c0 | throwError "check_loop_auto: no loop"
  for d in ← loopHyps do
    if let some S' := headOf? (← instantiateMVars d.type) then
      if let some c0' ← c0Of? S' then
        if loopBody? c0' == some body then throwError "check_loop_auto: inside this loop already"
  let runs ← loopGuesses.get
  let guess := runs.guesses.getD id {}
  -- the guess of each entry, with the facts at the head
  let mut entries : Array EntryGuess := #[]
  for h : i in [0:ts.size] do
    let v := ts[i]
    match guess.entries[i]?.getD .same with
    | .same => entries := entries.push .same
    | .any shapes facts fresh =>
      let (s, payload?) ← valueShape v
      let shapes := if shapes.contains s then shapes else shapes.push s
      let mut facts := facts
      if let some c := if s == .cell || s == .start then payload? else none then
        if fresh then
          for f in ← cellFacts c do
            unless facts.contains f do facts := facts.push f
        facts ← facts.filterM fun f => return (← proveFact (f.beta #[c])).isSome
      entries := entries.push (.any shapes facts false)
  let data := guess.data
  let head : FVarIdSet := (← getLCtx).getFVarIds.foldl (·.insert ·) {}
  loopGuesses.modify fun r => { r with
    guesses := r.guesses.insert id { entries, data }, headVars := r.headVars.insert id head }
  -- the invariant, the deepest entry its first argument, the data its last
  let value := mkConst ``Value
  let decls := (List.range ts.size).toArray.map fun i => (Name.mkSimple s!"x{i}", fun (_ : Array Expr) => pure value)
  let some (P, _) ← keepsParts? t | throwError "check_loop_auto: the goal"
  let inv ← withLocalDeclsD decls fun xs => do
    let mut ps := #[]
    for h : i in [0:ts.size] do
      ps := ps.push (← entryProp entries[i]! xs[ts.size - 1 - i]! ts[i])
    let close (ps : Array Expr) : MetaM Expr := do
      let ps := if ps.isEmpty then #[mkConst ``True] else ps
      return mkApp2 (mkConst ``AutoInv) (mkNatLit id) (← entryProp.conj ps)
    if data then
      withLocalDeclD `d (mkConst ``Cell) fun d => do
        mkLambdaFVars (xs.push d) (← close (ps.push (mkApp P (← mkAppM ``Option.some #[d])).headBeta))
    else mkLambdaFVars xs (← close ps)
  let mut names := #[``AutoInv]
  if let .const c _ := P.getAppFn then names := names.push c
  loopRuleWith ts.size inv data names (solveInvAuto · false)
  if data then evalTactic (← `(tactic| all_goals try check_init []))

@[tactic checkLoopBack] def evalCheckLoopBack : Tactic := fun _ => withMainContext do
  let g ← getMainGoal
  for d in ← loopHyps do
    unless (d.type.find? (·.isAppOfArity ``AutoInv 2)).isSome do continue
    let s ← saveState
    try
      let gs ← g.apply d.toExpr
      let mut rest := #[]
      for g' in gs do
        if ← g'.isAssigned then continue
        let ty ← whnfR (← instantiateMVars (← g'.getType))
        if ty.isAppOf ``LE.le then
          let r ← Tactic.run g' (evalTactic (← `(tactic| omega)))
          unless r.isEmpty do throwError "check_loop_back: the fuel"
        else if ty.isAppOf ``Exists || ty.isAppOf ``And then solveInvAuto g' true
        else rest := rest.push g'
      replaceMainGoal rest.toList
      return
    catch ex =>
      let why ← ex.toMessageData.toString
      s.restore
      if (← loopGuesses.get).again.isSome then throwError "check_loop_back: the guess is made weaker"
      if check.progress.get (← getOptions) then progressLine s!"  a path is not back at the head of a loop: {why.take 300}"
  throwError "check_loop_back: no loop being run"

@[tactic checkLoopLeft] def evalCheckLoopLeft : Tactic := fun stx => withMainContext do
  let id := stx[1].isNatLit?.getD 0
  let t ← instantiateMVars (← getMainTarget)
  for d in ← loopHyps do
    let ty ← instantiateMVars d.type
    let some inv := ty.find? (·.isAppOfArity ``AutoInv 2) | continue
    unless ((inv.getArg! 0).nat? <|> (inv.getArg! 0).rawNatLit?) == some id do continue
    let some S := headOf? ty | throwError "check_loop_left: the head"
    let some c0 ← c0Of? S | throwError "check_loop_left: the head's registers"
    let some body := loopBody? c0 | throwError "check_loop_left: the loop"
    if (t.find? fun x => loopBody? x == some body).isSome then throwError "check_loop_left: in the loop"
    return
  throwError "check_loop_left: the loop's hypothesis is not in the context"

end TvmLean.Check
