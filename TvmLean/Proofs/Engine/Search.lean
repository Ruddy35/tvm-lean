import TvmLean.Proofs.Engine.Drive
import TvmLean.Proofs.Engine.Contexts
import TvmLean.Proofs.Check.FastStep

/-!
# The engine: the search

A goal `Later Γ n s`, `s` a symbolic state written out, is proved by `run_later` from the proposition `run` computes: the
kernel's evaluator gives it for the steps up to the next fork (`segment`); its hypotheses are introduced, its conjunctions
taken apart (`close`), and what is left are goals again: the states the run goes on from, written out (`normState`), the
ends of paths, side conditions, and states the engine has no rule for, before which a segment ends. A loop is an induction
over the steps left (`loop_rec`) for the family of the states of its head, found by evaluating its body (`loop?`). `solve`
takes the goals one after another and makes a theorem of each. Nothing here is trusted: the kernel checks the proofs.
-/

namespace TvmLean.Engine

open Lean Meta Elab Tactic TvmLean Exec

register_option engine.steps : Nat := {
  defValue := 64
  descr := "the most instructions evaluated at once" }

register_option engine.joins : Bool := {
  defValue := false
  descr := "a state that differs from one proved before in its data only: try the proof for any data" }

/-! ## States written out -/

/-- `e` by the evaluator of the kernel, to its head. -/
def kwhnf (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok e => return e
  | .error e => throwError "engine: the kernel's evaluator: {e.toMessageData {}}"

/-- The closed terms of `Nat` and `Int` computed, the projections of written-out structures taken. -/
def normTerm (e : Expr) : MetaM Expr := do
  Meta.transform e (pre := fun e => do
    let e := e.headBeta
    if e.isAppOfArity ``OfNat.ofNat 3 || e.isRawNatLit then return .done e
    if !e.isApp then return .continue e
    let some f := e.getAppFn.constName? | return .continue e
    if let some info ← getProjectionFnInfo? f then
      if !info.fromClass && e.getAppNumArgs == info.numParams + 1 then
        let s ← whnfCore (← unfoldState e.appArg!)
        if let .const c _ := s.getAppFn then
          if (← getEnv).isConstructor c then
            return .visit (s.getArg! (info.numParams + info.i))
    if !e.hasFVar && !e.hasMVar && natHeads.contains f then
      let ty ← inferType e
      if ty.isConstOf ``Nat then
        if let .lit (.natVal k) ← kwhnf e then return .done (mkNatLit k)
      else if ty.isConstOf ``Int then
        let v ← kwhnf e
        match v.getAppFnArgs with
        | (``Int.ofNat, #[k]) => if let .lit (.natVal k) ← kwhnf k then return .done (toExpr (Int.ofNat k))
        | (``Int.negSucc, #[k]) => if let .lit (.natVal k) ← kwhnf k then return .done (toExpr (Int.negSucc k))
        | _ => pure ()
    return .continue e)
where
  natHeads : Array Name := #[``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HPow.hPow, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Int.add,
    ``Int.sub, ``Int.mul, ``Int.pow, ``Int.toNat, ``Int.ofNat, ``Neg.neg, ``Int.neg, ``Nat.succ, ``Int.negSucc, ``Nat.cast, ``IntCast.intCast]
  unfoldState (s : Expr) : MetaM Expr := do
    if let some f := s.getAppFn.constName? then
      if #[``SState.setStack, ``SState.setCc, ``SState.setC0, ``SState.setC4, ``SState.setC5, ``SState.hop, ``SState.thrown].contains f then
        return ← kwhnf s
    return s

/-- The parts of a state written out: values, lists of them, continuations, saved registers. -/
structure Norms where
  val : Expr → MetaM Expr
  list : Expr → MetaM Expr
  cont : Expr → MetaM Expr
  regs : Expr → MetaM Expr

/-- `Norms` for terms nested at most so deep. -/
def norms : Nat → Norms
  | 0 =>
    let deep := fun _ => throwError "engine: a state nested too deep"
    ⟨deep, deep, deep, deep⟩
  | n + 1 => {
    val := fun v => do
      let v ← kwhnf v
      let args := v.getAppArgs
      match v.getAppFn.constName? with
      | some ``SVal.tuple => return mkApp v.getAppFn (← (norms n).list args[0]!)
      | some ``SVal.cont => return mkApp v.getAppFn (← (norms n).cont args[0]!)
      | _ => return mkAppN v.getAppFn (← args.mapM normTerm)
    list := fun l => do
      let l ← kwhnf l
      match l.getAppFnArgs with
      | (``List.cons, #[ty, v, l]) => return mkApp3 (mkConst ``List.cons [0]) ty (← (norms n).val v) (← (norms n).list l)
      | _ => return l
    cont := fun k => do
      let k ← kwhnf k
      let args := k.getAppArgs
      match k.getAppFn.constName? with
      | some ``SCont.code => return mkApp3 k.getAppFn args[0]! args[1]! (← (norms n).regs args[2]!)
      | some ``SCont.env => return mkApp2 k.getAppFn (← (norms n).cont args[0]!) (← (norms n).regs args[1]!)
      | some ``SCont.whileCond | some ``SCont.whileBody | some ``SCont.untilBody | some ``SCont.againBody =>
        return mkAppN k.getAppFn (← args.mapM (norms n).cont)
      | some ``SCont.repeatBody =>
        return mkApp3 k.getAppFn (← (norms n).cont args[0]!) (← (norms n).cont args[1]!) (← normTerm args[2]!)
      | _ => return mkAppN k.getAppFn (← args.mapM normTerm)
    regs := fun r => do
      let r ← kwhnf r
      if !r.isAppOfArity ``SRegs.mk 7 then return r
      let args := r.getAppArgs
      let opt (f : Expr → MetaM Expr) (o : Expr) : MetaM Expr := do
        let o ← kwhnf o
        match o.getAppFnArgs with
        | (``Option.some, #[_, a]) => return mkApp o.appFn! (← f a)
        | _ => return o
      let a ← args.mapIdxM fun i o => opt (if i < 4 then (norms n).cont else if i < 6 then normTerm else (norms n).list) o
      return mkAppN r.getAppFn a }

/-- A state written out: `SState.mk` of values. -/
def normState (s : Expr) : MetaM Expr := do
  let s ← kwhnf s
  unless s.isAppOfArity ``SState.mk 10 do throwError "engine: not a state"
  let a := s.getAppArgs
  let N := norms 10000
  let mut b := #[← N.list a[0]!]
  for i in [1:5] do b := b.push (← N.cont a[i]!)
  b := b.push (← normTerm a[5]!) |>.push (← normTerm a[6]!)
  b := b.push (← N.list a[7]!)
  b := b.push (← N.cont a[8]!)
  b := b.push (← normTerm a[9]!)
  return mkAppN s.getAppFn b

/-! ## The search -/

/-- The head of a loop being proved: the state with the variables `vars`, of which the turns keep `keeps`;
`ih m hm`: the runs of at most `m` steps, `hm : m < n`. -/
structure Head where
  state : Expr
  vars : Array Expr
  /-- What the turns keep: a variable and its predicate, `c4` that of the data, `c5` that of the action list. -/
  keeps : Array (Expr × Expr)
  /-- `Q`, for `ih` below. -/
  ih : Expr
  /-- `n ≤` the steps the hypothesis `ih` is for. -/
  le : Expr

/-- Where the search is: the context, the steps left, the loops around. -/
structure Cx where
  Γ : Expr
  hΓ : Expr
  n : Expr
  heads : List Head := []
  /-- The predicate of the action list a loop keeps. -/
  acts : Expr := mkConst ``SafeActs
  /-- The predicate of the data a loop keeps, and its proof for `c4` from one of `AtEnd Γ (-1) c4 Cell.empty`. -/
  data? : Option (Expr × (Expr → Expr → Expr)) := none
  steps : Nat := 64
  /-- The key of the method. -/
  key : Int := -1

/-- What is left to show of a part of a run. -/
inductive LeafKind
  /-- `Later Γ n s`: the run goes on from a state written out. -/
  | later
  /-- `Good Γ n s`: a turn of a loop, from the family of the states of its head. -/
  | turn
  /-- The end of a path, or a `COMMIT`. -/
  | done
  /-- A side condition (an action list that a loop keeps). -/
  | side
  /-- `Later Γ n s` with an instruction the engine has no rule for, or not on such arguments. -/
  | blocked (why : String)

structure Leaf where
  kind : LeafKind
  goal : MVarId
  cx : Cx

/-- The part of a run being evaluated, and what it leaves. -/
abbrev EM := StateRefT (Array Leaf) MetaM

initialize segments : IO.Ref Nat ← IO.mkRef 0
initialize whnfMs : IO.Ref Nat ← IO.mkRef 0
initialize omegaMs : IO.Ref Nat ← IO.mkRef 0
initialize blockedId : InternalExceptionId ← registerInternalExceptionId `engineBlocked

/-- The evaluation met an instruction it cannot take. -/
def throwBlocked {α : Type} (why : String) : EM α := throw (.internal blockedId (KVMap.empty.setString `why why))

def leaf (cx : Cx) (kind : LeafKind) (ty : Expr) : EM Expr := do
  let g ← mkFreshExprSyntheticOpaqueMVar ty
  modify (·.push { kind, goal := g.mvarId!, cx })
  return g

/-- `c.special = false`, if it is seen at once: a cell built here, or a hypothesis. -/
def ordinary? (c : Expr) : MetaM (Option Expr) := do
  let sp := mkApp (mkConst ``Cell.special) c
  let ty ← mkEq sp (mkConst ``Bool.false)
  for d in ← getLCtx do
    if !d.isImplementationDetail && d.type == ty then return some d.toExpr
  if (← kwhnf sp).isConstOf ``Bool.false then
    return some (mkExpectedPropHint (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false)) ty)
  return none

/-- `a = b`, both closed, by the kernel's evaluation; `none` if they differ. -/
def closedEq? (a b : Expr) : MetaM (Option Expr) := do
  if a.hasFVar || b.hasFVar then return none
  try return some (← withOptions (·.setBool `vm.fastFacts true) (kernelEq a b)) catch _ => return none

/-- The cell under a chain `x.refs[0]!`. -/
def firstRef? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``GetElem?.getElem! 8 && (e.getArg! 6).isAppOfArity ``Cell.refs 1 && ((e.getArg! 7).nat? <|> (e.getArg! 7).rawNatLit?) == some 0 then
    some (e.getArg! 6).appArg!
  else none

/-- The conditions of the path on the slices of the cell `x` that say that its first 32 bits are the tag of `action_send_msg`
(`SDBEGINS`): a proof of `(SafeActs x → SafeActs c) → SafeActs x.refs[0]! → SafeActs c` for every `c`. -/
def walkStep? (x c : Expr) : MetaM (Option (Expr → Expr)) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, l, r) := d.type.eq? | continue
    unless r.isConstOf ``Bool.true && l.isAppOfArity ``and 2 do continue
    let (``Slice.haveBits, #[s, k]) := (l.getArg! 0).getAppFnArgs | continue
    let (``BEq.beq, #[_, _, _, tag]) := (l.getArg! 1).getAppFnArgs | continue
    let (``Slice.mk, #[y, p, q]) := s.getAppFnArgs | continue
    unless y == x do continue
    let some hp ← closedEq? p (mkNatLit 0) | continue
    let some hk ← closedEq? k (mkNatLit 32) | continue
    let some ht ← closedEq? tag (← mkAppM ``natToBits #[mkNatLit 0x0ec3c86d, mkNatLit 32]) | continue
    return some fun h => mkAppN (mkConst ``walk_step) #[c, x, p, q, k, tag, h, d.toExpr, hp, hk, ht]
  return none

/-- `SafeActs x` of a node of which nothing is left, by the conditions of the path. -/
def walkEnd? (x : Expr) : MetaM (Option Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let mut t := d.type
    let mut h := d.toExpr
    if t.isAppOfArity ``Not 1 && t.appArg!.isAppOfArity ``Not 1 then
      t := t.appArg!.appArg!
      h ← mkAppM ``Classical.byContradiction #[h]
    let (``And, #[a, b]) := t.getAppFnArgs | continue
    let (``LE.le, #[_, _, sz, p]) := a.getAppFnArgs | continue
    let (``LE.le, #[_, _, sr, r]) := b.getAppFnArgs | continue
    unless sz.isAppOfArity ``Array.size 2 && sr.isAppOfArity ``Array.size 2 do continue
    unless sz.appArg! == mkApp (mkConst ``Cell.bits) x && sr.appArg! == mkApp (mkConst ``Cell.refs) x do continue
    let some hp ← closedEq? p (mkNatLit 0) | continue
    let some hr ← closedEq? r (mkNatLit 0) | continue
    return some (mkAppN (mkConst ``walk_end) #[x, p, r, h, hp, hr])
  return none

/-- A proof of `SafeActs e` by the actions `e` is written as (`SENDRAWMSG`, `RAWRESERVE`), the hypotheses, a walk over the
list that is at its end. -/
def safeActs? (e : Expr) : (fuel : Nat := 1000) → MetaM (Option Expr)
  | 0 => return none
  | fuel + 1 => do
    let ty := mkApp (mkConst ``SafeActs) e
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if d.type == ty then return d.toExpr
      if d.type.isArrow && d.type.bindingBody! == ty then
        if let (``SafeActs, #[x]) := d.type.bindingDomain!.getAppFnArgs then
          if let some h ← walkEnd? x then return mkApp d.toExpr h
    match e.getAppFnArgs with
    | (``OutAction.sendMsg, #[m, p, msg]) => return (← safeActs? p fuel).map fun h => mkAppN (mkConst ``SafeActs.send) #[p, m, msg, h]
    | (``OutAction.reserve, #[m, x, p]) => return (← safeActs? p fuel).map fun h => mkAppN (mkConst ``SafeActs.reserve) #[p, m, x, h]
    | (``Cell.empty, _) => return mkConst ``SafeActs.empty
    | _ => return none

/-- A proof that `e` satisfies the predicate `p` that a loop keeps. -/
def keepProof (cx : Cx) (p e : Expr) : EM Expr := do
  let ty := p.beta #[e]
  for d in ← getLCtx do
    if !d.isImplementationDetail && d.type == ty then return d.toExpr
  if p.isConstOf ``SafeActs then
    if let some h ← safeActs? e then return h
  -- a walk over an action list
  if let .forallE _ a b _ := ty then
    if let ((``SafeActs, #[x]), (``SafeActs, #[c])) := (a.getAppFnArgs, b.getAppFnArgs) then
      if x == c then return .lam `h a (.bvar 0) .default
      if let some y := firstRef? x then
        for d in ← getLCtx do
          if !d.isImplementationDetail && d.type == .forallE `h (mkApp (mkConst ``SafeActs) y) b .default then
            if let some f ← walkStep? y c then return f d.toExpr
  if let some (q, f) := cx.data? then
    if q == p then return f e (← leaf cx .done (mkApp4 (mkConst ``AtEnd) cx.Γ (toExpr (-1 : Int)) e (mkConst ``Cell.empty)))
  leaf cx .side ty

/-- The proofs of `keeps` for the values `vals` of the variables `xs`. -/
def keepProofs (cx : Cx) (keeps : Array (Expr × Expr)) (xs vals : Array Expr) : EM (Array Expr) :=
  keeps.mapM fun (x, p) => do
    let some i := xs.idxOf? x | throwError "engine: what a loop keeps"
    keepProof cx p vals[i]!

/-- Whether the state is the head of a loop: what is about to run is the condition or the body its `c0` loops on. -/
def isHead (s : Expr) : Bool :=
  let cc := s.getArg! 8
  let c0 := s.getArg! 1
  if c0.isAppOfArity ``SCont.againBody 1 then c0.appArg! == cc
  else if c0.isAppOfArity ``SCont.whileCond 3 then c0.getArg! 0 == cc
  else if c0.isAppOfArity ``SCont.untilBody 2 then c0.getArg! 0 == cc
  else false

/-- Whether two states are at the same head of a loop. -/
def sameHead (s t : Expr) : Bool := s.getArg! 8 == t.getArg! 8 && s.getArg! 1 == t.getArg! 1

/-- The instance of the variables `vars` for which `p` is `s`. -/
def matchState (vars : Array Expr) (p s : Expr) (acc : Array (Option Expr)) : Option (Array (Option Expr)) := do
  let s := s.consumeMData
  if p == s then return acc
  if let some i := vars.idxOf? p then
    match acc[i]! with
    | none => return acc.set! i (some s)
    | some s' => if s' == s then return acc else none
  match p with
  | .app f a => match s with
    | .app g b => matchState vars a b (← matchState vars f g acc)
    | _ => none
  | .mdata _ p => matchState vars p s acc
  | _ => none

def withCh (s : Expr) (ch : Expr) : Expr := mkApp s.appFn! ch

/-- The `k`-th of the variables a generalization makes, before they are in a context. -/
def genVar (k : Nat) : Expr := .fvar ⟨.num `_engine_gen k⟩

/-- The place `a` of a state generalized where `b` differs from it: a new variable (`genVar k`, the `k`-th), unless it
is one already (of `xs`). -/
def genAt (xs : Array Expr) (news : IO.Ref (Array (Name × Expr))) (nm : Name) (ty a b : Expr) : MetaM Expr := do
  if a == b || xs.contains a then return a
  let k := (← news.get).size
  news.modify (·.push (nm, ty))
  return genVar k

/-- The stack `a` with variables where `b` differs from it; `fuel` bounds the size. -/
def genList (xs : Array Expr) (news : IO.Ref (Array (Name × Expr))) (a b : Expr) (fuel : Nat := 10000) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "engine: a stack too deep"
  if a == b then return a
  match a.getAppFnArgs, b.getAppFnArgs with
  | (``List.cons, #[t, x, l]), (``List.cons, #[_, y, m]) =>
    let v ← do
      if x == y then pure x else
      let ka := x.getAppFn; let kb := y.getAppFn
      unless ka == kb do throwError "engine: a loop that changes the kind of a value"
      match ka.constName? with
      | some ``SVal.int => pure <| mkApp ka (← genAt xs news `i (mkConst ``Int) x.appArg! y.appArg!)
      | some ``SVal.cell => pure <| mkApp ka (← genAt xs news `c (mkConst ``Cell) x.appArg! y.appArg!)
      | some ``SVal.builder => pure <| mkApp ka (← genAt xs news `b (mkConst ``Builder) x.appArg! y.appArg!)
      | some ``SVal.maybe => pure <| mkApp ka (← genAt xs news `o (mkApp (mkConst ``Option [0]) (mkConst ``Cell)) x.appArg! y.appArg!)
      | some ``SVal.any => pure <| mkApp ka (← genAt xs news `v (mkConst ``Value) x.appArg! y.appArg!)
      | some ``SVal.slice =>
        let x := x.getAppArgs; let y := y.getAppArgs
        let c ← genAt xs news `c (mkConst ``Cell) x[0]! y[0]!
        let b' ← genAt xs news `p (mkConst ``Nat) x[1]! y[1]!
        let o ← genAt xs news `o (mkConst ``Nat) x[2]! y[2]!
        let r ← genAt xs news `r (mkConst ``Nat) x[3]! y[3]!
        pure <| mkApp4 ka c b' o r
      | some ``SVal.tuple => pure <| mkApp ka (← genList xs news x.appArg! y.appArg! fuel)
      | _ => throwError "engine: a loop that changes the kind of a value"
    return mkApp3 (mkConst ``List.cons [0]) t v (← genList xs news l m fuel)
  | _, _ => throwError "engine: a loop that changes the depth of the stack"

initialize decodeMs : IO.Ref Nat ← IO.mkRef 0

/-- `s` with the code it is about to run decoded to the next instruction that may leave it, and what makes a proof about
that state one about `s` (by `Later.recode` or `Good.recode`). -/
def decoded (cx : Cx) (s : Expr) : MetaM (Expr × (Name → Expr → Expr)) := do
  let cc := s.getArg! 8
  unless cc.isAppOfArity ``SCont.code 3 do return (s, fun _ pf => pf)
  let t := cc.getArg! 0
  let t0 ← IO.monoMsNow
  let c ← withOptions (·.setBool `vm.fastFacts true) (buildCode { key := cx.key } t)
  decodeMs.modify (· + ((← IO.monoMsNow) - t0))
  let a := s.getAppArgs
  let s' := mkAppN s.getAppFn (a.set! 8 (mkApp3 cc.getAppFn t c (cc.getArg! 2)))
  let re := fun (nm : Name) (pf : Expr) =>
    mkAppN (mkConst nm) (#[cx.Γ, cx.n] ++ a[0:8].toArray ++ #[t, cc.getArg! 1, cc.getArg! 2, a[9]!, c, pf])
  return (s', re)

/-- Where a state is in the code, for the log. -/
def placeStr (s : Expr) : MetaM String := do
  let cc := s.getArg! 8
  if cc.isAppOfArity ``SCont.code 3 then
    let t := ((← ppExpr (cc.getArg! 0)).pretty.replace "\n" " ")
    return if t.length < 130 then t else t.take 40 ++ ".." ++ t.takeRight 80
  return (toString cc.getAppFn).takeRight 20

/-- A proof of `False` from the hypothesis `x`, if it is refuted at once: a closed condition, the negation of a
condition of the path; at a fork also by linear arithmetic. -/
def refuted? (x : Expr) (fork : Bool := false) : MetaM (Option Expr) := do
  let ty ← inferType x
  if ty.hasFVar then
    for d in ← getLCtx do
      if d.isImplementationDetail || d.toExpr == x then continue
      if ty.isAppOfArity ``Not 1 && d.type == ty.appArg! then return some (mkApp x d.toExpr)
      if d.type.isAppOfArity ``Not 1 && d.type.appArg! == ty then return some (mkApp d.toExpr x)
    if fork then
      let t0 ← IO.monoMsNow
      let r ← Check.omegaLinked? (mkConst ``False) #[x]
      omegaMs.modify (· + ((← IO.monoMsNow) - t0))
      return r
    return none
  -- a closed condition on numerals
  let .some inst ← trySynthInstance (← mkAppM ``Decidable #[ty]) | return none
  let d := mkApp2 (mkConst ``Decidable.decide) ty inst
  if (← kwhnf d).isConstOf ``Bool.false then
    let pf := mkApp3 (mkConst ``of_decide_eq_false) ty inst (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false))
    return some (mkApp pf x)
  return none

/-- A proof of the proposition `p` the executor computes; the states it goes on from and the ends are leaves. `fuel`
bounds the depth. -/
def close (cx : Cx) (p : Expr) (fork : Bool := false) (fuel : Nat := 100000) : EM Expr := do
  let fuel + 1 := fuel | throwError "engine: a proposition too deep"
  let t0 ← IO.monoMsNow
  let w ← kwhnf p
  whnfMs.modify (· + ((← IO.monoMsNow) - t0))
  match w with
  | .forallE nm ty b _ =>
    -- a cell loaded: itself, if it is ordinary
    if ty.isConstOf ``Cell && b.isForall && b.bindingDomain!.isAppOfArity ``Loaded 2 then
      let c ← normTerm (b.bindingDomain!.getArg! 0)
      if let some hc ← ordinary? c then
        let body := b.bindingBody!  -- over the cell and the hypothesis, which it does not mention
        let motive := .lam nm ty (body.lowerLooseBVars 1 1) .default
        let pf ← close cx (motive.beta #[c]) false fuel
        return mkAppN (mkConst ``Loaded.elim) #[c, motive, hc, pf]
    withLocalDeclD (if nm.hasMacroScopes || nm.isAnonymous then `h else nm) (← normTerm ty) fun x => do
      if ← isProp ty then
        if let some no ← refuted? x fork then
          let q := b.instantiate1 x
          return ← mkLambdaFVars #[x] (mkApp2 (mkConst ``False.elim [0]) q no)
      let pf ← close cx (b.instantiate1 x) false fuel
      mkLambdaFVars #[x] (← instantiateMVars pf)
  | _ =>
    match w.getAppFnArgs with
    | (``And, #[a, b]) =>
      let pa ← close cx a true fuel
      let pb ← close cx b true fuel
      return mkApp4 (mkConst ``And.intro) a b pa pb
    | (``Later, #[Γ, n, s]) => leaf cx .later (mkApp3 w.getAppFn Γ n (← normState s))
    | (``True, _) => return mkConst ``True.intro
    | (``Eq, #[ty, a, b]) =>
      if a == b then return mkApp2 (mkConst ``Eq.refl [1]) ty a
      if let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) a b then return mkApp2 (mkConst ``Eq.refl [1]) ty a
      leaf cx .side w
    | (``AtEnd, #[_, ec, c4, c5]) => leaf cx .done (mkAppN w.getAppFn #[cx.Γ, ec, ← normTerm c4, ← normTerm c5])
    | (``AtCom, #[_, c4, c5]) => leaf cx .done (mkAppN w.getAppFn #[cx.Γ, ← normTerm c4, ← normTerm c5])
    | (``Stuck, #[i]) => throwBlocked s!"no rule for {(← ppExpr i).pretty.take 100}"
    | (``False, _) => throwBlocked "a rule that does not take these arguments"
    | _ => leaf cx .side w

/-- `x` with the leaves of `s`, unless it is blocked: then why. -/
def attempt {α : Type} (x : EM α) : EM (Except String α) := do
  let saved ← get
  let mctx ← getMCtx
  try return .ok (← x)
  catch e => match e with
    | .internal id kv =>
      if id == blockedId then
        set saved
        setMCtx mctx
        return .error (kv.getString `why)
      throw e
    | _ => throw e

/-- A proof of `Later Γ n s` (`good`: of `Good Γ n s`), `s` written out, by one evaluation: up to the next fork, or as many
steps as the engine can take. The leaves are what is left. -/
def segment (cx : Cx) (s : Expr) (good : Bool := false) : EM Expr := do
  trc s!"seg {← segments.get} heads {cx.heads.length} at {← placeStr s} ({(← IO.monoMsNow) % 1000000})"
  let (s', re) ← decoded cx s
  segments.modify (· + 1)
  let go (N : Nat) : EM Expr := do
    let N := mkNatLit N
    if good then
      let pf ← close cx (mkAppN (mkConst ``run1) #[mkConst ``table, cx.Γ, cx.n, N, s'])
      return re ``Good.recode (mkAppN (mkConst ``run_sound) #[mkConst ``table, cx.Γ, cx.n, N, s', cx.hΓ, pf])
    else
      let pf ← close cx (mkAppN (mkConst ``run) #[mkConst ``table, cx.Γ, cx.n, N, s'])
      return re ``Later.recode (mkAppN (mkConst ``run_later) #[mkConst ``table, cx.Γ, cx.n, N, s', cx.hΓ, pf])
  let r ← attempt (go cx.steps)
  trc s!"  evaluated ({(← IO.monoMsNow) % 1000000}), {(← get).size} leaves"
  match r with
  | .ok pf => return pf
  | .error why =>
    -- the most steps that are not blocked: `lo` are not, `hi` are
    let mut lo := 0
    let mut hi := cx.steps
    let mut why := why
    for _ in [0:64] do
      if hi ≤ lo + 1 then break
      let mid := (lo + hi) / 2
      match ← attempt (discard (go mid)) with
      | .ok _ => lo := mid; set (σ := Array Leaf) #[]
      | .error w => hi := mid; why := w
    if lo == 0 then
      if good then throwError "engine: the first instruction of a loop: {why}"
      leaf cx (.blocked why) (mkApp3 (mkConst ``Later) cx.Γ cx.n s)
    else go lo

/-! ## Loops -/

/-- The states of the head `h` reached from the state `s` in `fuel` evaluations on each path, without a proof; `found` is run at
each, in its context. -/
def probeStates (cx : Cx) (h s : Expr) (found : Expr → MetaM Unit) (fuel : Nat) : EM Unit := do
  let fuel + 1 := fuel | return
  let (s, _) ← decoded cx s
  walk (fun s' => do if sameHead h s' then found s' else probeStates cx h s' found fuel) 100000
    (mkAppN (mkConst ``run) #[mkConst ``table, cx.Γ, cx.n, mkNatLit cx.steps, s])
where
  /-- The states the evaluated proposition `p` goes on from. -/
  walk (next : Expr → EM Unit) : Nat → Expr → EM Unit
    | 0, _ => return
    | fuel + 1, p => do
      let w ← kwhnf p
      match w with
      | .forallE nm ty b _ => withLocalDeclD nm ty fun x => do
          let dead ← if ← isProp ty then pure (← refuted? x).isSome else pure false
          unless dead do walk next fuel (b.instantiate1 x)
      | _ => match w.getAppFnArgs with
        | (``And, #[a, b]) => walk next fuel a; walk next fuel b
        | (``Later, #[_, _, s']) => next (← normState s')
        | _ => pure ()

/-- `p` with variables (loose, to be instantiated) where the states `back` differ from it. -/
def generalize (xs : Array Expr) (p : Expr) (back : Array Expr) : EM (Expr × Array (Name × Expr)) := do
  let news ← IO.mkRef (#[] : Array (Name × Expr))
  let mut q := p
  for b in back do
    let x := q.getAppArgs; let y := b.getAppArgs
    let mut z := #[← genList xs news x[0]! y[0]!]
    for i in [1:5] do
      unless x[i]! == y[i]! do throwError "engine: a loop that changes a continuation"
      z := z.push x[i]!
    z := z.push (← genAt xs news `c4 (mkConst ``Cell) x[5]! y[5]!)
    z := z.push (← genAt xs news `c5 (mkConst ``Cell) x[6]! y[6]!)
    z := z.push (← genList xs news x[7]! y[7]!)
    z := z.push x[8]! |>.push x[9]!
    q := mkAppN q.getAppFn z
    unless (← news.get).isEmpty do break
  let ns ← news.get
  return (q, ns)

/-- The induction of a loop for the family `p` of the states of its head over the variables `xs`, and its instance at
the state `s`. `walks`: the variables that walk over an action list, from what they are in `s`. -/
def loopProof (cx : Cx) (s : Expr) (xs : Array Expr) (p : Expr) (walks : Array Expr) : EM Expr := do
  let nat := mkConst ``Nat
  let keeps := (if xs.contains (p.getArg! 5) then match cx.data? with
      | some (q, _) => #[(p.getArg! 5, q)]
      | none => #[] else #[]) ++ (if xs.contains (p.getArg! 6) then #[(p.getArg! 6, cx.acts)] else #[])
  let s1 := withCh s (mkNatLit 1)
  let some inst := matchState xs p s1 (Array.replicate xs.size none) | throwError "engine: the head of a loop"
  let vals ← xs.mapIdxM fun i v => return (inst[i]!).getD v
  let safe (c : Expr) := mkApp (mkConst ``SafeActs) c
  let keeps := keeps ++ (← walks.filterMapM fun x => do
    let some i := xs.idxOf? x | return none
    return some (x, .lam `x (mkConst ``Cell) (.forallE `h (safe (.bvar 0)) (safe vals[i]!) .default) .default))
  let good (m s : Expr) := mkApp3 (mkConst ``Good) cx.Γ m s
  let hyps := keeps.map fun (x, q) => (if q.isLambda && walks.contains x then `hwalk else if x == p.getArg! 5 then `hdata else `hacts, q.beta #[x])
  let Q ← withLocalDeclD `m nat fun m => do
    withLocalDeclsDND hyps fun hs => do mkLambdaFVars #[m] (← mkForallFVars (xs ++ hs) (good m p))
  let step ← withLocalDeclD `k nat fun k => do
    withLocalDeclD `hk (← mkLe k cx.n) fun hk => do
      let ihTy ← withLocalDeclD `m nat fun m => do
        withLocalDeclD `hm (← mkLt m k) fun hm => mkForallFVars #[m, hm] (Q.beta #[m])
      withLocalDeclD `ih ihTy fun ih => do
        withLocalDeclsDND hyps fun hs => do
          let le ← mkAppM ``Nat.le_refl #[k]
          let heads ← cx.heads.mapM fun h => do return { h with le := ← mkAppM ``Nat.le_trans #[hk, h.le] }
          let cx' := { cx with n := k, heads := { state := p, vars := xs, keeps, ih, le } :: heads }
          let pf ← leaf cx' .turn (good k p)
          mkLambdaFVars (#[k, hk, ih] ++ xs ++ hs) (← instantiateMVars pf)
  let rec0 := mkAppN (mkConst ``loop_rec) #[Q, cx.n, step]
  let args := vals ++ (← keepProofs cx keeps xs vals)
  let pf ← withLocalDeclD `m nat fun m => do
    withLocalDeclD `hm (← mkLt m cx.n) fun hm => do mkLambdaFVars #[m, hm] (mkAppN (mkApp2 rec0 m hm) args)
  let pf := mkAppN (mkConst ``Later.mk) #[cx.Γ, cx.n, s1, pf]
  let a := s1.getAppArgs
  let ch0 := s.getArg! 9
  let hch ← mkDecideProof (← mkLe ch0 a[9]!)
  return mkAppN (mkConst ``Later.chain) (#[cx.Γ, cx.n] ++ a[0:9].toArray ++ #[ch0, a[9]!, hch, pf])

/-- A loop, from the state `s` of its head: the family of the states of the head is found by running its body, what a turn
changes made variables, `turns` times at most. -/
def loop? (cx : Cx) (s : Expr) (turns : Nat := 5) : EM (Option Expr) := widen turns #[] (withCh s (mkNatLit 1))
where
  widen : Nat → Array Expr → Expr → EM (Option Expr)
    | 0, _, _ => return none
    | k + 1, xs, p => do
      let found ← IO.mkRef #[]
      let saved ← get
      let mctx ← getMCtx
      -- the cells that a turn leaves as they are or moves to their first reference, the tag of an action read
      let walks ← IO.mkRef (← xs.filterM fun x => return (← inferType x).isConstOf ``Cell && x != p.getArg! 5 && x != p.getArg! 6)
      probeStates cx p p (fuel := 40) fun s' => do
        found.modify (·.push s')
        let some inst := matchState xs (withCh p (s'.getArg! 9)) s' (Array.replicate xs.size none) | return
        walks.set (← (← walks.get).filterM fun x => do
          let some y := (xs.idxOf? x).bind (inst[·]!) | return true
          return y == x || (firstRef? y == some x && (← walkStep? x x).isSome))
      set saved
      setMCtx mctx
      let (p', new) ← generalize xs p (← found.get)
      if new.isEmpty then return some (← loopProof cx s xs p (← walks.get))
      withLocalDeclsDND new fun ys => widen k (xs ++ ys) (p'.replaceFVars ((Array.range ys.size).map genVar) ys)

/-- The state `s` of the head of a loop around: by the hypothesis of its induction. -/
def byHead? (cx : Cx) (s : Expr) : EM (Option Expr) := do
  for h in cx.heads do
    unless sameHead h.state s do continue
    let p := h.state
    let some inst := matchState h.vars (withCh p (s.getArg! 9)) s (Array.replicate h.vars.size none) | continue
    let vals ← h.vars.mapIdxM fun i v => return (inst[i]!).getD v
    let s' := p.replaceFVars h.vars vals
    -- the hypothesis at every number of steps
    let args := vals ++ (← keepProofs cx h.keeps h.vars vals)
    let pf ← withLocalDeclD `m (mkConst ``Nat) fun m => do
      withLocalDeclD `hm (← mkLt m cx.n) fun hm => do
        let hm' ← mkAppM ``Nat.lt_of_lt_of_le #[hm, h.le]
        mkLambdaFVars #[m, hm] (mkAppN (mkApp2 h.ih m hm') args)
    let pf := mkAppN (mkConst ``Later.mk) #[cx.Γ, cx.n, s', pf]
    let a := s'.getAppArgs
    let hch ← mkDecideProof (← mkLe (s.getArg! 9) a[9]!)
    return some (mkAppN (mkConst ``Later.chain) (#[cx.Γ, cx.n] ++ a[0:9].toArray ++ #[s.getArg! 9, a[9]!, hch, pf]))
  return none

/-- A proof of `Later Γ n s` with what is left of it. -/
def expand (cx : Cx) (s : Expr) : EM Expr := do
  if let some pf ← byHead? cx s then return pf
  if isHead s then
    let t0 ← IO.monoMsNow
    let r ← attempt (loop? cx s)
    trc s!"loop {(← IO.monoMsNow) - t0} ms"
    match r with
    | .ok (some pf) => return pf
    | _ => pure ()
  segment cx s

/-! ## The whole of a run

The states a run goes on from are goals, taken one after another. The proof of each becomes a theorem of its own, over the
variables and hypotheses it uses: a state met again (after a fork whose branches come together, or whose difference is not
looked at further on) is an instance of it, if the hypotheses it needs are there. -/

/-- A state searched before: `body` = `Later Γ n s` over the variables `args`, its theorem `type` = `∀ args, body` (`none`:
something was left of it). -/
structure Entry where
  body : Expr
  type : Expr
  args : Array Expr
  thm : Option Expr

/-! ### States that differ in their data

Two paths that come together again often differ in a value that nothing looks at further on (an amount, a message sent). The
proof for one is then a proof for the other: with the values that differ made variables, in the proof and in the hypotheses it
uses, it is checked by the kernel once more; if that holds, the theorem is one about any such values. -/

/-- The places where the data of two states written out differ: the term of the first, its type; `none`: they differ in more
(the code, the continuations, the depth of the stack). -/
def dataDiff (a b : Expr) : Option (Array (Expr × Expr)) := do
  let a := a.getAppArgs
  let b := b.getAppArgs
  for i in [1, 2, 3, 4, 8, 9] do guard (a[i]! == b[i]!)
  let cell := mkConst ``Cell
  let r ← list 1000 a[0]! b[0]! #[]
  let r ← list 1000 a[7]! b[7]! r
  return add cell a[6]! b[6]! (add cell a[5]! b[5]! r)
where
  add (ty x y : Expr) (acc : Array (Expr × Expr)) : Array (Expr × Expr) :=
    if x == y || acc.any (·.1 == x) then acc else acc.push (x, ty)
  list : Nat → Expr → Expr → Array (Expr × Expr) → Option (Array (Expr × Expr))
    | 0, _, _, _ => none
    | fuel + 1, x, y, acc => do
      if x == y then return acc
      match x.getAppFnArgs, y.getAppFnArgs with
      | (``List.cons, #[_, u, l]), (``List.cons, #[_, v, m]) => list fuel l m (← val fuel u v acc)
      | _, _ => none
  val : Nat → Expr → Expr → Array (Expr × Expr) → Option (Array (Expr × Expr))
    | 0, _, _, _ => none
    | fuel + 1, u, v, acc => do
      if u == v then return acc
      let nat := mkConst ``Nat
      match u.getAppFnArgs, v.getAppFnArgs with
      | (``SVal.int, #[x]), (``SVal.int, #[y]) => return add (mkConst ``Int) x y acc
      | (``SVal.cell, #[x]), (``SVal.cell, #[y]) => return add (mkConst ``Cell) x y acc
      | (``SVal.builder, #[x]), (``SVal.builder, #[y]) => return add (mkConst ``Builder) x y acc
      | (``SVal.maybe, #[x]), (``SVal.maybe, #[y]) => return add (mkApp (mkConst ``Option [0]) (mkConst ``Cell)) x y acc
      | (``SVal.any, #[x]), (``SVal.any, #[y]) => return add (mkConst ``Value) x y acc
      | (``SVal.slice, #[c, b, o, r]), (``SVal.slice, #[c', b', o', r']) =>
        return add nat r r' (add nat o o' (add nat b b' (add (mkConst ``Cell) c c' acc)))
      | (``SVal.tuple, #[l]), (``SVal.tuple, #[m]) => list fuel l m acc
      | (``SVal.cont, _), _ | _, (``SVal.cont, _) => none
      | _, _ => return add (mkConst ``SVal) u v acc

/-- The entry `e` with variables for the terms `ts` (with their types), if its proof holds for them. -/
def Entry.abstractData (e : Entry) (ts : Array (Expr × Expr)) : MetaM (Option Entry) := do
  let some thm := e.thm | return none
  let some info := (← getEnv).find? thm.constName! | return none
  let some value := info.value? | return none
  let decls := ts.map fun (_, ty) => (`y, ty)
  withLocalDeclsDND decls fun ys => do
    -- the variables of the entry again, their types with `ys`
    let sub (olds news : Array Expr) (x : Expr) : Expr :=
      let x := x.replace fun z => (ts.findIdx? (·.1 == z)).map (ys[·]!)
      x.replaceFVars olds news
    let rec go (i : Nat) (news : Array Expr) : MetaM (Option Entry) := do
      if h : i < e.args.size then
        let a := e.args[i]
        -- the type over the original variables
        let mut ty := e.type
        for b in e.args[0:i] do ty := ty.bindingBody!.instantiate1 b
        withLocalDeclD `a (sub e.args[0:i] news ty.bindingDomain!) fun x => go (i + 1) (news.push x)
      else
        let body := sub e.args news e.body
        let pf := sub e.args news (value.beta e.args)
        try
          let c ← Closure.mkValueTypeClosure body pf false
          let nm ← withOptions (Elab.async.set · false) (mkAuxLemma c.levelParams.toList c.type c.value)
          return some { body, type := c.type, args := c.exprArgs, thm := some (mkConst nm c.levelArgs.toList) }
        catch _ => return none
      termination_by e.args.size - i
    go 0 #[]

/-- What is done with the leaves the search leaves, and what it has found. -/
structure Solver where
  /-- The end of a path or a side condition: the report, if it is not proved. -/
  finish : LeafKind → MVarId → TacticM (Option MessageData)
  /-- The hypotheses of a turn of a loop taken apart: the goals it becomes. -/
  turn : MVarId → TacticM (List MVarId)
  /-- A blocked state: the reports of what is not proved of it. -/
  blocked : String → Cx → MVarId → TacticM (Array MessageData)
  reports : IO.Ref (Array MessageData)
  memo : IO.Ref (Std.HashMap Expr (Array Entry))
  /-- The states met again. -/
  hits : IO.Ref Nat
  /-- Nothing is searched after the first thing left. -/
  stop : Bool := false

def Solver.remember (S : Solver) (key : Expr) (e : Entry) : TacticM Unit :=
  S.memo.modify fun m => m.insert key ((m[key]?.getD #[]).push e)

/-- What entries are looked for by: the code about to run. -/
def memoKey (s : Expr) : Expr :=
  let cc := s.getArg! 8
  if cc.isAppOfArity ``SCont.code 3 then cc.getArg! 0 else cc

/-- What a state searched before says of another. -/
inductive Met
  | no
  /-- The same state, and it was not proved. -/
  | failed
  | proof (e : Expr)

/-- The goal type `t` as an instance of `e` in the current context. -/
def Entry.use (e : Entry) (t : Expr) : MetaM Met := do
  let some inst := matchState e.args e.body t (Array.replicate e.args.size none) | return .no
  let some thm := e.thm | return .failed
  let lctx ← getLCtx
  let mut ty := e.type
  let mut vals := #[]
  for i in [0:e.args.size] do
    let .forallE _ d b _ := ty | return .no
    let v? ← match inst[i]! with
      | some v => pure (some v)
      | none => do
        let a := e.args[i]!
        if (lctx.find? a.fvarId!).any (·.type == d) then pure (some a)
        else if ← isProp d then
          pure (lctx.findDecl? fun x => if !x.isImplementationDetail && x.type == d then some x.toExpr else none)
        else pure none
    let some v := v? | return .no
    vals := vals.push v
    ty := b.instantiate1 v
  return .proof (mkAppN thm vals)

/-- Where two terms differ, for the log: the first `max` places. -/
def termDiff (max : Nat) (a b : Expr) (acc : Array (Expr × Expr)) : Array (Expr × Expr) :=
  if a == b || acc.size ≥ max then acc else
  match a, b with
  | .app f x, .app g y => if f.getAppFn == g.getAppFn && f.getAppNumArgs == g.getAppNumArgs && f.getAppFn.isConst then
      termDiff max x y (termDiff max f g acc) else acc.push (a, b)
  | _, _ => acc.push (a, b)

mutual

/-- Proves the goal `g`, `Later Γ n s`; whether nothing is left of it. `fuel` bounds the states on a path. -/
def solve (S : Solver) (cx : Cx) (g : MVarId) (fuel : Nat) : TacticM Bool := g.withContext do
  let fuel + 1 := fuel | throwError "engine: a path too long"
  let t ← instantiateMVars (← g.getType)
  let s := t.getArg! 2
  let key := memoKey s
  for e in ((← S.memo.get)[key]?.getD #[]).reverse do
    match ← e.use t with
    | .no => pure ()
    | .failed => S.hits.modify (· + 1); return false
    | .proof pf => S.hits.modify (· + 1); g.assign pf; return true
  -- a state proved that differs from this one in its data only
  if engine.joins.get (← getOptions) then if let some e := ((← S.memo.get)[key]?.getD #[]).findRev? (·.thm.isSome) then
    if let some ts := dataDiff (e.body.getArg! 2) s then
      if !ts.isEmpty && ts.size ≤ 12 then
        let t0 ← IO.monoMsNow
        let r ← e.abstractData ts
        let mut ok := false
        if let some e' := r then
          S.remember key e'
          if let .proof pf ← e'.use t then
            S.hits.modify (· + 1)
            g.assign pf
            ok := true
        trc s!"  {ts.size} differences: {if r.isNone then "looked at" else if ok then "any" else "a condition is missing"} ({(← IO.monoMsNow) - t0} ms)"
        if ok then return true
  if ← logging then
    if let some e := ((← S.memo.get)[key]?.getD #[]).back? then
      let d := termDiff 6 (e.body.getArg! 2) s #[]
      let show' (e : Expr) : MetaM String := do
        try return (((← ppExpr e).pretty 200).replace "\n" " ").take 90 catch _ => return "?"
      logLine s!"  again{if d.isEmpty then " the same" else ""}: {"; ".intercalate (← d.toList.mapM fun (a, b) => do return s!"{← show' a} ~ {← show' b}")}"
  if ← Check.deadlineOver then
    S.reports.modify (·.push m!"  path: {Check.stoppedByBudget}the time is over, at {← placeStr s}")
    return false
  let (pf, leaves) ← (expand cx s).run #[]
  let ok ← solveAll S leaves.toList fuel
  let pf ← instantiateMVars pf
  if ok then
    let c ← Closure.mkValueTypeClosure t pf false
    let thm := mkConst (← mkAuxLemma c.levelParams.toList c.type c.value) c.levelArgs.toList
    g.assign (mkAppN thm c.exprArgs)
    S.remember key { body := t, type := c.type, args := c.exprArgs, thm := some thm }
  else
    g.assign pf
    S.remember key { body := t, type := t, args := #[], thm := none }
  return ok
termination_by (fuel, 0)

/-- A turn of a loop: `g` is `Good Γ n s`. -/
def solveTurn (S : Solver) (cx : Cx) (g : MVarId) (fuel : Nat) : TacticM Bool := g.withContext do
  let fuel + 1 := fuel | throwError "engine: a path too long"
  let t ← instantiateMVars (← g.getType)
  let (pf, leaves) ← (segment cx (t.getArg! 2) true).run #[]
  let ok ← solveAll S leaves.toList fuel
  g.assign (← instantiateMVars pf)
  return ok
termination_by (fuel, 0)

def solveAll (S : Solver) (l : List Leaf) (fuel : Nat) : TacticM Bool := do
  match l with
  | [] => return true
  | l :: ls =>
    if S.stop && !(← S.reports.get).isEmpty then return false
    let ok ← match l.kind with
      | .later => solve S l.cx l.goal fuel
      | .turn => do
        let mut ok := true
        for g in ← S.turn l.goal do ok := (← solveTurn S l.cx g fuel) && ok
        pure ok
      | .blocked why => do
        let rs ← S.blocked why l.cx l.goal
        S.reports.modify (· ++ rs)
        pure rs.isEmpty
      | k => match ← S.finish k l.goal with
        | none => pure true
        | some r => S.reports.modify (·.push r); pure false
    return (← solveAll S ls fuel) && ok
termination_by (fuel, l.length + 1)

end

end TvmLean.Engine
