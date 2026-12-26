import TvmLean.Proofs.Engine.Drive
import TvmLean.Proofs.Engine.Contexts
import TvmLean.Proofs.Engine.General
import TvmLean.Proofs.Check.FastStep

/-!
# The engine: the search

A goal `Later Γ n s`, `s` a symbolic state written out, is proved by `run_later` from the proposition `run` computes: the
kernel's evaluator gives it for the steps up to the next fork (`segment`); its hypotheses are introduced, its conjunctions
taken apart (`close`), and what is left are goals again: the states the run goes on from, written out (`normState`), the
ends of paths, side conditions, and states the engine has no rule for, before which a segment ends. A loop is an induction
over the steps left (`loop_rec`) for the family of the states of its head, found by evaluating its body (`loop?`). `solve`
takes the goals one after another and makes a theorem of each; a state whose shape was met before is proved for any values of
the shape (`solveGeneral`, General.lean), as it is where that fails. Nothing here is trusted: the kernel checks the proofs.
-/

namespace TvmLean.Engine

open Lean Meta Elab Tactic TvmLean Exec

register_option engine.steps : Nat := {
  defValue := 64
  descr := "the most instructions evaluated at once" }

register_option engine.general : Nat := {
  defValue := 1
  descr := "a state proved for any values of its shape: 0 never, 1 where the shape was met before, 2 always; as it is where that \
    fails" }

/-! ## States written out -/

/-- `e` by the evaluator of the kernel, to its head. -/
def kwhnf (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok e => return e
  | .error e => throwError "engine: the kernel's evaluator: {e.toMessageData {}}"

/-- Whether the closed term `e` asks for the hash or the depth of a cell: that of the contract's own code (`MYCODE`) is more than the kernel can compute. -/
def heavy (e : Expr) : Bool :=
  (e.find? fun x => x.isConstOf ``cellHash || x.isConstOf ``Cell.hashBytes || x.isConstOf ``Cell.depth || x.isConstOf ``Slice.depth).isSome

/-- What `normTerm` gave: the values of a state are met again in every state after it. -/
initialize normCache : IO.Ref (Std.HashMap Expr Expr) ← IO.mkRef {}

/-- The closed terms of `Nat` and `Int` computed, the projections of written-out structures taken. -/
def normTerm (e : Expr) : MetaM Expr := do
  if e.isFVar || e.isRawNatLit then return e
  if let some r := (← normCache.get)[e]? then return r
  let r ← norm e
  unless e.hasMVar do
    let n := (← normCache.get).size
    normCache.modify fun m => ((if n > 200000 then {} else m).insert e r).insert r r
  return r
where
  norm (e : Expr) : MetaM Expr := Meta.transform e (pre := fun e => do
    let e := e.headBeta
    if e.isAppOfArity ``OfNat.ofNat 3 || e.isRawNatLit then return .done e
    if !e.isApp then return .continue e
    let some f := e.getAppFn.constName? | return .continue e
    -- (`DEPTH`)
    if f == ``Int.ofNat && e.appArg!.isAppOfArity ``List.length 2 then
      if let some n ← length? e.appArg!.appArg! 1000 then return .done (toExpr (Int.ofNat n))
    if let some info ← getProjectionFnInfo? f then
      if !info.fromClass && e.getAppNumArgs == info.numParams + 1 then
        let s ← whnfCore (← unfoldState e.appArg!)
        if let .const c _ := s.getAppFn then
          if (← getEnv).isConstructor c then
            return .visit (s.getArg! (info.numParams + info.i))
    if !e.hasFVar && !e.hasMVar && natHeads.contains f && !heavy e then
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
  length? (l : Expr) : Nat → MetaM (Option Nat)
    | 0 => return none
    | fuel + 1 => do
      let l ← kwhnf l
      if l.isAppOfArity ``List.nil 1 then return some 0
      unless l.isAppOfArity ``List.cons 3 do return none
      return (← length? l.appArg! fuel).map (· + 1)
  natHeads : Array Name := #[``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HPow.hPow, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Int.add,
    ``Int.sub, ``Int.mul, ``Int.pow, ``Int.toNat, ``Int.ofNat, ``Neg.neg, ``Int.neg, ``Nat.succ, ``Int.negSucc, ``Nat.cast, ``IntCast.intCast]
  unfoldState (s : Expr) : MetaM Expr := do
    if let some f := s.getAppFn.constName? then
      if #[``SState.setStack, ``SState.setCc, ``SState.setC0, ``SState.setC4, ``SState.setC5, ``SState.hop, ``SState.thrown].contains f then
        return ← kwhnf s
      -- the global version, the libraries of a context
      if f == ``keepsCtx || f == ``keepsActsCtx then return (← unfoldDefinition? s).getD s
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
      | some ``SCont.clo => return mkApp5 k.getAppFn args[0]! args[1]! (← (norms n).regs args[2]!) (← (norms n).list args[3]!) (← normTerm (← kwhnf args[4]!))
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
  /-- The states of heads of loops without a family (`loop?`) whose turns were run one after another. -/
  unrolled : List Expr := []
  /-- The predicate of the action list, `SafeActs` or `Acts K`. -/
  acts : Expr := mkConst ``SafeActs
  /-- The predicate of the data a loop keeps, and its proof for `c4` from one of `AtEnd Γ (-1) c4 Cell.empty`. -/
  data? : Option (Expr × (Expr → Expr → Expr)) := none
  steps : Nat := 64
  /-- The key of the method. -/
  key : Int := -1
  /-- The variables around the search. -/
  roots : Std.HashSet FVarId := {}
  /-- The value of a read, by what is known of the data (their layout), and the proof of the equation. -/
  read : Expr → MetaM (Option (Expr × Expr)) := fun _ => return none
  /-- A proof of a condition a rule asks of a message, a code, new data (`Tx.Authorised`), by what the path knows. -/
  prove : Expr → MetaM (Option Expr) := fun _ => return none
  /-- What a read gives is a term of what was read where it can be (`addrEnd`), not a variable. -/
  terms : Bool := false
  /-- Of the values made of the variables around, which stay in a general state (`GenOpts.stays`). -/
  stays : Expr → Bool := fun _ => true
  /-- Nothing is asked of the data: a general state may forget all of its values. -/
  anyData : Bool := false
  /-- The values of the heads of the loops around that their turns leave as they are, the data and the action list too: a general state that forgot them
  would come back to a head as none of the family. -/
  fixed : Std.HashSet Expr := {}
  /-- How often the path came by a place of the code. -/
  visits : PersistentHashMap Expr Nat := {}
  /-- How many of the heads are around the general state the search is in. -/
  around : Nat := 0
  /-- How many times a list nothing is known of was taken apart (`close`). -/
  splits : Nat := 0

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
/-- Where in the code the part of a run evaluated last is. -/
initialize place : IO.Ref String ← IO.mkRef ""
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

/-- A proof that the condition `p` holds, seen at once: `True`, an equation of a term with itself, a hypothesis. -/
def plainly? (p : Expr) : MetaM (Option Expr) := do
  let mut q := p.headBeta
  for d in ← getLCtx do
    if !d.isImplementationDetail && d.type == q then return some d.toExpr
  for _ in [0:4] do
    if q.isConstOf ``True then return some (mkExpectedPropHint (mkConst ``True.intro) p)
    if let some (_, a, b) := q.eq? then if a == b then return some (mkExpectedPropHint (← mkEqRefl a) p)
    let some q' ← delta? q | return none
    q := q'.headBeta
  return none

/-- The most that is known of the action list `e` of what `ActsBy S C M R` (`K`: these four) says: whether there is a reserve of the balance before in it, whether it
has a message, and the proof of `ActsBy S C M R held sent e`; `prove`: of what is asked of a message, a code, a reserve. -/
def actsBy? (prove : Expr → MetaM (Option Expr)) (K : Array Expr) (e : Expr) : (fuel : Nat := 1000) → MetaM (Option (Bool × Bool × Expr))
  | 0 => return none
  | fuel + 1 => do
    let c (n : Name) (as : Array Expr) : Expr := mkAppN (mkConst n) (K ++ as)
    let bool (b : Bool) : Expr := mkConst (if b then ``Bool.true else ``Bool.false)
    let mut best : Option (Bool × Bool × Expr) := none
    for d in ← getLCtx do
      if d.isImplementationDetail || !d.type.isAppOfArity ``ActsBy 7 then continue
      let a := d.type.getAppArgs
      if a[6]! == e && a[0:4].toArray == K then
        let (held, sent) := (a[4]!.isConstOf ``Bool.true, a[5]!.isConstOf ``Bool.true)
        if best.all fun (h, s, _) => (held || !h) && (!sent || s) then best := some (held, sent, d.toExpr)
    if best.isSome then return best
    match e.getAppFnArgs with
    | (``OutAction.sendMsg, #[m, p, msg]) =>
      let some (held, sent, h) ← actsBy? prove K p fuel | return none
      let fresh ← mkEq (bool sent) (bool false)
      let some hm ← if sent then (do return (← prove K[2]!).map fun h => mkApp3 (mkConst ``Or.inr) fresh K[2]! h)
        else (do return some (mkApp3 (mkConst ``Or.inl) fresh K[2]! (← mkEqRefl (bool false)))) | return none
      let mode ← mkAppM ``HMod.hMod #[m, toExpr 256]
      let some hs ← prove (mkApp3 K[0]! (bool held) mode msg).headBeta | return none
      return some (held, true, c ``ActsBy.send #[bool held, bool sent, p, m, msg, hs, hm, h])
    | (``OutAction.reserve, #[m, x, p]) =>
      let some (held, sent, h) ← actsBy? prove K p fuel | return none
      unless held do
        if let some (hx, hm, hr) ← holds? prove m x (mkApp K[3]! x).headBeta then
          return some (true, sent, c ``ActsBy.hold #[bool held, bool sent, p, m, x, hx, hm, hr, h])
      return some (held, sent, c ``ActsBy.reserve #[bool held, bool sent, p, m, x, h])
    | (``OutAction.reserveExtra, #[m, x, p, extra]) =>
      return (← actsBy? prove K p fuel).map fun (held, sent, h) => (held, sent, c ``ActsBy.reserveExtra #[bool held, bool sent, p, m, x, extra, h])
    | (``OutAction.setCode, #[p, code]) =>
      let some (held, sent, h) ← actsBy? prove K p fuel | return none
      let some hc ← prove (mkApp K[1]! code).headBeta | return none
      return some (held, sent, c ``ActsBy.setCode #[bool held, bool sent, p, code, hc, h])
    | (``Cell.empty, _) | (``emptyActs, _) => return some (false, false, c ``ActsBy.empty #[])
    | _ =>
      -- a list of which nothing is known (out of a message): by those who may send and install whatever they want; not a variable, that of a handler
      -- before it restores its registers
      if e.isFVar then return none
      if (← IO.getEnv "ENGINE_MASTERS") == some "2" then logLine s!"[list] {((← ppExpr e).pretty 1000000).take 1500}"
      let some hs ← withLocalDeclD `held (mkConst ``Bool) fun held => withLocalDeclD `mode (mkConst ``Nat) fun mode => withLocalDeclD `msg (mkConst ``Cell) fun msg => do
        (← prove (mkApp3 K[0]! held mode msg).headBeta).mapM (mkLambdaFVars #[held, mode, msg] ·) | return none
      let some hc ← withLocalDeclD `code (mkConst ``Cell) fun code => do (← prove (mkApp K[1]! code).headBeta).mapM (mkLambdaFVars #[code] ·) | return none
      let some hm ← prove K[2]! | return none
      return some (false, true, c ``ActsBy.any #[e, hs, hc, hm])
where
  /-- That a reserve of `x` with the mode `m` is one of those asked, `r`. -/
  holds? (prove : Expr → MetaM (Option Expr)) (m x r : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
    let some k ← getNatValue? m | return none
    unless k % 256 == 0 || k % 256 == 2 do return none
    let nat (a : Nat) := toExpr a
    let size ← mkAppM ``HDiv.hDiv #[← mkAppM ``HAdd.hAdd #[mkApp (mkConst ``natLenBits) x, nat 7], nat 8]
    let some hx ← prove (← mkAppM ``LT.lt #[size, nat 16]) | return none
    let low ← mkAppM ``HMod.hMod #[m, nat 256]
    let some hr ← prove r | return none
    return some (hx, ← mkDecideProof (← mkAppM ``Or #[← mkEq low (nat 0), ← mkEq low (nat 2)]), hr)

/-- A proof of `A e`, `A` the predicate of the action lists (`SafeActs`, `Acts K`, `ActsBy S C M R held sent`), by the actions `e` is written as, the
hypotheses, a walk over the list that is at its end; `prove`: of what is asked of a message or a code. -/
def acts? (prove : Expr → MetaM (Option Expr)) (A e : Expr) : (fuel : Nat := 1000) → MetaM (Option Expr)
  | 0 => return none
  | fuel + 1 => do
    let ty := mkApp A e
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if d.type == ty then return some d.toExpr
      if d.type.isArrow && d.type.bindingBody! == ty then
        if let (``SafeActs, #[x]) := d.type.bindingDomain!.getAppFnArgs then
          if let some h ← walkEnd? x then return some (mkApp d.toExpr h)
    let K := A.getAppArgs
    let safe := A.isConstOf ``SafeActs
    if A.isAppOfArity ``ActsBy 6 then
      let some (held, sent, h) ← actsBy? prove (K[0:4].toArray) e | return none
      -- with less known of it
      let c (n : Name) (as : Array Expr) : Expr := mkAppN (mkConst n) (K[0:4].toArray ++ as)
      let (no, yes) := (mkConst ``Bool.false, mkConst ``Bool.true)
      let asked (b : Expr) := b.isConstOf ``Bool.true
      if asked K[4]! && !held || !asked K[5]! && sent then return none
      let h := if held && !asked K[4]! then c ``ActsBy.forget #[if sent then yes else no, e, h] else h
      return some (if !sent && asked K[5]! then c ``ActsBy.weaken #[if asked K[4]! then yes else no, e, h] else h)
    unless safe || A.isAppOfArity ``Acts 1 do return none
    let c (s a : Name) : Expr := mkAppN (mkConst (if safe then s else a)) K
    match e.getAppFnArgs with
    | (``OutAction.sendMsg, #[m, p, msg]) => return (← acts? prove A p fuel).map fun h => mkAppN (c ``SafeActs.send ``Acts.send) #[p, m, msg, h]
    | (``OutAction.reserve, #[m, x, p]) => return (← acts? prove A p fuel).map fun h => mkAppN (c ``SafeActs.reserve ``Acts.reserve) #[p, m, x, h]
    | (``OutAction.setCode, #[p, code]) =>
      if safe then return none
      return (← prove (mkApp K[0]! code)).map fun h => mkAppN (c .anonymous ``Acts.setCode) #[p, code, h]
    | (``Cell.empty, _) => return some (c ``SafeActs.empty ``Acts.empty)
    | (``emptyActs, _) => return some (c ``emptyActs_safe ``emptyActs_acts)
    | _ => return none

/-- A proof that `e` satisfies the predicate `p` that a loop keeps. -/
def keepProof (cx : Cx) (p e : Expr) : EM Expr := do
  let ty := p.beta #[e]
  for d in ← getLCtx do
    if !d.isImplementationDetail && d.type == ty then return d.toExpr
  if p == cx.acts then
    if let some h ← acts? cx.prove p e then return h
  -- a walk over an action list
  if let .forallE _ a b _ := ty then
    if let ((``SafeActs, #[x]), (``SafeActs, #[c])) := (a.getAppFnArgs, b.getAppFnArgs) then
      if x == c then return .lam `h a (.bvar 0) .default
      if let some y := firstRef? x then
        for d in ← getLCtx do
          if !d.isImplementationDetail && d.type == .forallE `h (mkApp (mkConst ``SafeActs) y) b .default then
            if let some f ← walkStep? y c then return f d.toExpr
  if let some (q, f) := cx.data? then
    -- (of the rule `Tx.Guarded`: what it asks of the data itself)
    if q == p && q.isLambda && q.bindingBody!.isAppOf ``GuardData then return ← leaf cx .done ty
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
  else match turnsOf? s with
    | some k => match k.nat? <|> k.rawNatLit? with
      | some k => k > 8
      | none => !k.isAppOfArity ``Nat.succ 1
    | none => false
where
  /-- The turns left of a `REPEAT` that is about to go on. -/
  turnsOf? (s : Expr) : Option Expr :=
    let cc := s.getArg! 8
    if cc.isAppOfArity ``SCont.repeatBody 3 then some cc.appArg! else none

/-- What is about to run, whatever turns of a `REPEAT` are left. -/
def headCode (s : Expr) : Expr :=
  let cc := s.getArg! 8
  if cc.isAppOfArity ``SCont.repeatBody 3 then cc.appFn! else cc

/-- The turns left of a `REPEAT` that is about to go on, where their number is not known. -/
def countOf? (s : Expr) : Option Expr := do
  let k ← isHead.turnsOf? s
  if (k.nat? <|> k.rawNatLit?).isSome || k.isAppOfArity ``Nat.succ 1 then none else some k

/-- Whether two states are at the same head of a loop. -/
def sameHead (s t : Expr) : Bool := headCode s == headCode t && s.getArg! 1 == t.getArg! 1

/-- The instance of the variables `vars` for which `p` is `s`. -/
def matchState (vars : Array Expr) (p s : Expr) (acc : Array (Option Expr)) : Option (Array (Option Expr)) := do
  let s := s.consumeMData
  if p == s then
    -- (a variable met as itself is itself: at another place it cannot stand for something else)
    if !p.hasFVar then return acc
    let mut acc := acc
    for x in (collectFVars {} p).fvarIds do
      let some i := vars.idxOf? (.fvar x) | continue
      match acc[i]! with
      | none => acc := acc.set! i (some (.fvar x))
      | some s' => unless s' == .fvar x do failure
    return acc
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

/-- The jumps of a chain so far, where they are written out. -/
def chOf (s : Expr) : Nat := ((s.getArg! 9).nat? <|> (s.getArg! 9).rawNatLit?).getD 1000

/-- The length of the chain of jumps in the family of the states of the head `s` of a loop: a turn comes back with 1, or more. -/
def headCh (s : Expr) : Expr := mkNatLit (max 1 (chOf s))

/-- The variables of a generalization: name, type, the terms it stands for in the state generalized and in each of the others (the same ones at another
place are the same variable: a slice of the data stays one of them). -/
abbrev News := Array (Name × Expr × Array Expr)

/-- What a generalization knows: the variables of the state, the new ones, what each of the former is in the states. -/
structure Gen where
  xs : Array Expr
  news : IO.Ref News
  olds : IO.Ref (Std.HashMap Expr (Array Expr))
  /-- The variables that are something else in another state. -/
  moved : Array Expr := #[]

/-- The place `a` of a state generalized, where the others have `bs`: the same term, if it is that in all and no variable in it moves, else a variable
(`genVar k`, the `k`-th new one), the one it is, if that has what it stands for at every place. -/
def Gen.at (G : Gen) (nm : Name) (ty a : Expr) (bs : Array Expr) : MetaM Expr := do
  if G.xs.contains a then
    match (← G.olds.get)[a]? with
    | none => G.olds.modify (·.insert a bs); return a
    | some bs' => if bs' == bs then return a
  else if bs.all (· == a) && (G.moved.isEmpty || !anyFVar a fun x => G.moved.contains (.fvar x)) then return a
  let all := #[a] ++ bs
  if let some k := (← G.news.get).findIdx? fun (_, ty', all') => ty' == ty && all' == all then return genVar k
  let k := (← G.news.get).size
  G.news.modify (·.push (nm, ty, all))
  return genVar k

/-- The stack `a` with variables where one of `bs` differs from it; `fuel` bounds the size. -/
def Gen.list (G : Gen) (a : Expr) (bs : Array Expr) (fuel : Nat := 10000) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "engine: a stack too deep"
  if a.isAppOfArity ``List.nil 1 && bs.all (· == a) then return a
  if a.isFVar && bs.all (· == a) then return a
  unless a.isAppOfArity ``List.cons 3 && bs.all (·.isAppOfArity ``List.cons 3) do throwError "engine: a loop that changes the depth of the stack"
  let x := a.getArg! 1
  let ys := bs.map (·.getArg! 1)
  let ka := x.getAppFn
  if let some y := ys.find? (·.getAppFn != ka) then
    throwError "engine: a loop that changes the kind of a value ({(ka.constName?.map (·.getString!)).getD "?"}, {(y.getAppFn.constName?.map (·.getString!)).getD "?"})"
  let one (nm : Name) (ty : Expr) : MetaM Expr := return mkApp ka (← G.at nm ty x.appArg! (ys.map (·.appArg!)))
  let v ← match ka.constName? with
    | some ``SVal.int => one `i (mkConst ``Int)
    | some ``SVal.cell => one `c (mkConst ``Cell)
    | some ``SVal.builder => one `b (mkConst ``Builder)
    | some ``SVal.maybe => one `o (mkApp (mkConst ``Option [0]) (mkConst ``Cell))
    | some ``SVal.any => one `v (mkConst ``Value)
    | some ``SVal.slice =>
      let part (nm : Name) (ty : Name) (i : Nat) : MetaM Expr := G.at nm (mkConst ty) (x.getArg! i) (ys.map (·.getArg! i))
      pure <| mkApp4 ka (← part `c ``Cell 0) (← part `p ``Nat 1) (← part `o ``Nat 2) (← part `r ``Nat 3)
    | some ``SVal.tuple => pure <| mkApp ka (← G.list x.appArg! (ys.map (·.appArg!)) fuel)
    | _ => if ys.all (· == x) && !(anyFVar x fun y => G.moved.contains (.fvar y)) then pure x else throwError "engine: a loop that changes the kind of a value"
  return mkApp3 a.getAppFn (a.getArg! 0) v (← G.list a.appArg! (bs.map (·.appArg!)) fuel)

initialize decodeMs : IO.Ref Nat ← IO.mkRef 0

/-- `s` with the code it is about to run decoded to the next instruction that may leave it, and what makes a proof about
that state one about `s` (by `Later.recode` or `Good.recode`). -/
def decoded (cx : Cx) (s : Expr) : MetaM (Expr × (Name → Expr → Expr)) := do
  let cc := s.getArg! 8
  unless cc.isAppOfArity ``SCont.code 3 do return (s, fun _ pf => pf)
  let t := cc.getArg! 0
  let t0 ← IO.monoMsNow
  -- the key of a jump through the dictionary of the methods: a numeral on top of the stack (`CALLDICT`), else that of the run
  let key := match (s.getArg! 0).getAppFnArgs with
    | (``List.cons, #[_, v, _]) => if v.isAppOfArity ``SVal.int 1 then (v.appArg!.int?).getD cx.key else cx.key
    | _ => cx.key
  let c ← withOptions (·.setBool `vm.fastFacts true) (buildCode { key } t)
  decodeMs.modify (· + ((← IO.monoMsNow) - t0))
  let a := s.getAppArgs
  let s' := mkAppN s.getAppFn (a.set! 8 (mkApp3 cc.getAppFn t c (cc.getArg! 2)))
  let re := fun (nm : Name) (pf : Expr) =>
    mkAppN (mkConst nm) (#[cx.Γ, cx.n] ++ a[0:8].toArray ++ #[t, cc.getArg! 1, cc.getArg! 2, a[9]!, c, pf])
  return (s', re)

/-- A cell or a slice of the code by its path from the root, for the log. -/
def pathStr (paths : Std.HashMap Name Expr) : Nat → Expr → String
  | 0, _ => ".."
  | fuel + 1, e =>
    let go := pathStr paths fuel
    let num (e : Expr) : Nat := (e.nat? <|> e.rawNatLit?).getD 0
    match e with
    | .const n _ => match paths[n]? with
      | some e' => go e'
      | none => n.components.getLast!.toString
    | _ => match e.getAppFnArgs with
      | (``getElem!, a) => match a[6]?, a[7]? with
        | some c, some k => s!"{go c.appArg!}.{num k}"
        | _, _ => "?"
      | (``Cell.mkOrdinary, #[b, _]) => match b.getAppFnArgs with
        | (``Slice.readBits, #[s, n]) => s!"{go s}+{num n}"
        | _ => "bits"
      | (``Slice.mk, #[c, p, _]) => s!"({go c}:{num p})"
      | (``Slice.ofCell, #[c]) => go c
      | (n, _) => n.toString

def foreignCode : String := "a code read at run time"

/-- Where a state is in the code, for the log. -/
def placeStr (s : Expr) : MetaM String := do
  let cc := s.getArg! 8
  unless cc.isAppOfArity ``SCont.code 3 do return (toString cc.getAppFn).takeRight 20
  if (cc.getArg! 0).hasFVar then return foreignCode
  return pathStr (← cellPaths.get) 60 (cc.getArg! 0)

/-- The values and registers of a state, short, for the log. -/
def stateStr (s : Expr) : MetaM String := do
  let short (e : Expr) : MetaM String := do
    let t := ((← ppExpr e).pretty 1000000).replace "\n" " "
    return if t.length ≤ 70 then t else s!"{t.take 40}..{t.takeRight 25}"
  let vals (l : Expr) : MetaM String := do
    let mut l := l
    let mut out := ""
    for _ in [0:300] do
      unless l.isAppOfArity ``List.cons 3 do break
      let v := l.getArg! 1
      let what := (v.getAppFn.constName?.map (·.getString!)).getD "?"
      out := out ++ s!" {what}({", ".intercalate (← (v.getAppArgs.toList.take 2).mapM short)})"
      l := l.appArg!
    return out
  return s!"[{← vals (s.getArg! 0)} ] c7 [{← vals (s.getArg! 7)} ] c4 {← short (s.getArg! 5)} c5 {← short (s.getArg! 6)} c0 {(← short (s.getArg! 1))} hash of the others {(mkAppN (s.getArg! 1) #[s.getArg! 2, s.getArg! 3, s.getArg! 4]).hash}"

/-- `ENGINE_AT=PLACE`: the states met at a place of the code, for the log (why do they not come together?). -/
def atPlace (what : String) (s : Expr) : MetaM Unit := do
  if let some p ← IO.getEnv "ENGINE_AT" then
    if (← placeStr s) == p then trc s!"at the place, {what}: {← stateStr s}"

theorem ordinary_no {c : Cell} (h : c.special = false) (h' : c.special = true) : False := by rw [h] at h'; cases h'

/-- A proof of `False` from the hypothesis `x`, if it is refuted at once: a closed condition, the negation of a
condition of the path; at a fork also by linear arithmetic. -/
def refuted? (x : Expr) (fork : Bool := false) : MetaM (Option Expr) := do
  let ty ← inferType x
  if ty.hasFVar then
    for d in ← getLCtx do
      if d.isImplementationDetail || d.toExpr == x then continue
      if ty.isAppOfArity ``Not 1 && d.type == ty.appArg! then return some (mkApp x d.toExpr)
      if d.type.isAppOfArity ``Not 1 && d.type.appArg! == ty then return some (mkApp d.toExpr x)
    if let some (_, a, b) := ty.eq? then if a.isAppOfArity ``Cell.special 1 && b.isConstOf ``Bool.true then
      return (← ordinary? a.appArg!).map fun h => mkApp3 (mkConst ``ordinary_no) a.appArg! h x
    if fork && ty.sizeWithoutSharing < 1000 then
      let t0 ← IO.monoMsNow
      let r ← Check.omegaLinked? (mkConst ``False) #[x]
      omegaMs.modify (· + ((← IO.monoMsNow) - t0))
      return r
    return none
  if heavy ty then return none
  -- a closed condition on numerals
  let .some inst ← trySynthInstance (← mkAppM ``Decidable #[ty]) | return none
  let d := mkApp2 (mkConst ``Decidable.decide) ty inst
  if (← kwhnf d).isConstOf ``Bool.false then
    let pf := mkApp3 (mkConst ``of_decide_eq_false) ty inst (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false))
    return some (mkApp pf x)
  return none

/-- What `v'` is said of `v`, `h : v = v'`. -/
def through (v v' h : Expr) : Expr × Expr → Expr × Expr := fun (q, h') => (q, mkApp6 (mkConst ``Eq.trans [1]) (mkConst ``Value) v v' q h h')

/-- What the context says a value `v` is: a term with a constructor for its head and the proof of `v = it`: `v` itself, an entry of
an array written out, a hypothesis `v = it`, or one that asks a global version the path has (`k ≤ gv → v = it`). -/
def valueOf? (v : Expr) (fuel : Nat := 1000) : MetaM (Option (Expr × Expr)) := do
  let fuel + 1 := fuel | return none
  let ctor (e : Expr) : MetaM Bool := do
    let some c := e.getAppFn.constName? | return false
    return (← getEnv).isConstructor c
  if ← ctor v then return some (v, ← mkEqRefl v)
  if v.isAppOfArity ``GetElem?.getElem! 8 && ((v.getArg! 6).isAppOf ``List.toArray || (v.getArg! 6).isAppOf ``Array.mk) then
    let w ← kwhnf v
    if ← ctor w then return some (w, ← mkEqRefl v)
  -- the parameters of the run after `RANDU256`: all but the seed are as they were
  if v.isAppOfArity ``GetElem?.getElem! 8 && (v.getArg! 6).isAppOfArity ``seeded 2 then
    if let some i := (v.getArg! 7).nat? <|> (v.getArg! 7).rawNatLit? then
      if i != 6 then
        let (p, w) := ((v.getArg! 6).getArg! 0, (v.getArg! 6).getArg! 1)
        let h := mkApp4 (mkConst ``seeded_get) p w (v.getArg! 7) (← mkDecideProof (← mkAppM ``Ne #[v.getArg! 7, mkNatLit 6]))
        let some (_, _, v') := (← inferType h).eq? | throwError "engine: seeded_get"
        return (← valueOf? v' fuel).map (through v v' h)
  -- the parameters of the message, where there are other globals or another seed
  if v.isAppOfArity ``inMsgValue 2 then
    if let (``List.toArray, #[_, l]) := (v.getArg! 0).getAppFnArgs then if let (``List.cons, #[_, a, l]) := l.appArg!.getAppFnArgs then
      if l.isAppOfArity ``List.cons 3 then
        let h := mkApp3 (mkConst ``inMsgValue_head) a l (v.getArg! 1)
        let some (_, _, v') := (← inferType h).eq? | throwError "engine: inMsgValue_head"
        return (← valueOf? v' fuel).map (through v v' h)
      if a.isAppOfArity ``SVal.any 1 && a.appArg!.isAppOfArity ``Value.tuple 1 then
        if let (``seeded, #[p, w]) := a.appArg!.appArg!.getAppFnArgs then
          let h := mkApp3 (mkConst ``inMsgValue_seeded) p w (v.getArg! 1)
          let some (_, _, v') := (← inferType h).eq? | throwError "engine: inMsgValue_seeded"
          return (← valueOf? v' fuel).map (through v v' h)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some (_, w, q) := d.type.eq? then
      if w == v && (← ctor q) then return some (q, d.toExpr)
    else if d.type.isArrow then
      let some (_, w, q) := d.type.bindingBody!.eq? | continue
      unless w == v && (← ctor q) do continue
      let h? ← (← getLCtx).findDeclM? fun h => do
        if h.isImplementationDetail then return none
        if h.type == d.type.bindingDomain! then return some h.toExpr
        let (``LE.le, #[_, _, a, x]) := d.type.bindingDomain!.getAppFnArgs | return none
        let (``LE.le, #[_, _, b, y]) := h.type.getAppFnArgs | return none
        let (some a, some b) := (a.nat?, b.nat?) | return none
        if x == y && a ≤ b then return some (← mkAppM ``Nat.le_trans #[← mkDecideProof (← mkLe (mkNatLit a) (mkNatLit b)), h.toExpr])
        return none
      if let some h := h? then return some (q, mkApp d.toExpr h)
  return none

/-- As `again_cell`, of a value taken for an optional cell (`STDICT` of a parameter of the environment: `MYCODE`). -/
theorem again_maybe {v : Value} {a : Option Cell} {P : Option Cell → Prop} (h : v = (SVal.maybe a).den) (p : P a) : ∀ b, v = (SVal.maybe b).den → P b := by
  intro b hb
  have : b = a := by
    rw [h] at hb
    cases a <;> cases b <;> simp_all [SVal.den]
  exact this ▸ p

/-- `b` = `v = F x → …`, `x` its loose variable, `F` one of the constructors of values: a proof of `v = F a`, `a`, the theorem that
goes on with `a` in the place of `x`. -/
def again? (cx : Cx) (b : Expr) : MetaM (Option (Expr × Expr × Name)) := do
  unless b.isForall && !b.bindingBody!.hasLooseBVar 0 do return none
  let some (_, v, r) := b.bindingDomain!.eq? | return none
  if v.hasLooseBVars then return none
  let some lem := (match r.getAppFnArgs with
    | (``Option.some, #[_, .bvar 0]) => some ``again_some
    | (``Except.ok, #[_, _, .bvar 0]) => if v.isAppOf ``Slice.skipMessageAddr then some ``again_ok else none
    | (``Value.tuple, #[.bvar 0]) => some ``again_tuple
    | (``Value.cell, #[.bvar 0]) => some ``again_cell
    | (``Value.slice, #[.bvar 0]) => some ``again_slice
    | (``Value.builder, #[.bvar 0]) => some ``again_builder
    | (``SVal.den, #[m]) => if m.isAppOfArity ``SVal.maybe 1 && m.appArg! == .bvar 0 then some ``again_maybe else none
    | (``Value.int, #[i]) => if i.isAppOfArity ``IntVal.num 1 && i.appArg! == .bvar 0 then some ``again_num else none
    | _ => none) | return none
  let v ← normTerm v
  let known? ← match ← valueOf? v with
    | some r => pure (some r)
    | none => if lem == ``again_ok then cx.read v else pure none
  let some (q, h) := known? | return none
  if lem == ``again_maybe then
    let cell := mkConst ``Cell
    return match q.getAppFnArgs with
      | (``Value.cell, #[c]) => some (h, mkApp2 (mkConst ``Option.some [0]) cell c, lem)
      | (``Value.null, _) => some (h, mkApp (mkConst ``Option.none [0]) cell, lem)
      | _ => none
  unless q.getAppFn == r.getAppFn do return none
  if lem == ``again_num then
    unless q.appArg!.isAppOfArity ``IntVal.num 1 do return none
    return some (h, q.appArg!.appArg!, lem)
  return some (h, q.appArg!, lem)

/-- `False` from the hypothesis `x`: `v = c`, where `v` is known to be another constructor. -/
def otherValue? (x : Expr) : MetaM (Option Expr) := do
  let some (ty, v, r) := (← inferType x).eq? | return none
  unless ty.isConstOf ``Value || ty.isAppOfArity ``Option 1 do return none
  let some (q, h) ← valueOf? v | return none
  if h == x then return none
  let differ (a b : Expr) : MetaM Bool := do
    let (some c, some d) := (a.getAppFn.constName?, b.getAppFn.constName?) | return false
    return c != d && (← getEnv).isConstructor c && (← getEnv).isConstructor d
  let no := mkConst ``False
  -- `r = q`
  let e ← mkEqTrans (← mkEqSymm x) h
  if ← differ r q then return some (← mkNoConfusion no e)
  if r.isAppOfArity ``Value.int 1 && q.isAppOfArity ``Value.int 1 && (← differ r.appArg! q.appArg!) then
    return some (← mkNoConfusion no (← mkAppM ``int_inj #[e]))
  return none

/-- `withLocalDecl` without the question whether the type is a class, which unfolds it. -/
def withDecl {α : Type} (nm : Name) (ty : Expr) (k : Expr → EM α) : EM α :=
  controlAt MetaM fun run => withLocalDeclNoLocalInstanceUpdate nm .default ty fun x => run (k x)

theorem list_cases (motive : List Value → Prop) (l : List Value) (h0 : motive []) (h1 : ∀ (v : Value) (l : List Value), motive (v :: l)) : motive l := by
  cases l with
  | nil => exact h0
  | cons v l => exact h1 v l

/-- The variable an evaluation is stuck on. -/
def stuckOn? (e : Expr) (fuel : Nat := 100) : MetaM (Option Expr) := do
  let fuel + 1 := fuel | return none
  let e ← kwhnf e
  match e.getAppFn with
  | .fvar _ => return if e.isFVar then some e else none
  | .proj _ _ s => stuckOn? s fuel
  | .const n _ => match (← getEnv).find? n with
    | some (.recInfo v) => if e.getAppNumArgs > v.getMajorIdx then stuckOn? (e.getArg! v.getMajorIdx) fuel else return none
    | _ => return none
  | _ => return none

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
    if ty.isConstOf ``Cell && b.isForall && b.bindingDomain!.isAppOfArity ``Loaded 4 then
      let c ← normTerm (b.bindingDomain!.getArg! 2)
      let libs ← kwhnf (b.bindingDomain!.getArg! 0)
      let gv ← kwhnf (b.bindingDomain!.getArg! 1)
      if let some hc ← ordinary? c then
        let body := b.bindingBody!  -- over the cell and the hypothesis, which it does not mention
        let motive := .lam nm ty (body.lowerLooseBVars 1 1) .default
        let pf ← close cx (motive.beta #[c]) false fuel
        return mkAppN (mkConst ``Loaded.elim) #[libs, gv, c, motive, hc, pf]
      if cx.terms then
        let motive := .lam nm ty (b.bindingBody!.lowerLooseBVars 1 1) .default
        let pf ← close cx (motive.beta #[mkApp3 (mkConst ``resolvedCell) libs gv c]) false fuel
        return mkAppN (mkConst ``Loaded.term) #[libs, gv, c, motive, pf]
    -- a value taken apart before
    if let some (h, a, lem) ← again? cx b then
      let motive := .lam nm ty (b.bindingBody!.lowerLooseBVars 1 1) .default
      let pf ← close cx (motive.beta #[a]) false fuel
      return mkAppN (mkConst lem) #[b.bindingDomain!.appFn!.appArg!, a, motive, h, pf]
    if cx.terms && ty.isConstOf ``Cell then if let some (_, v, r) := (if b.isForall then b.bindingDomain!.eq? else none) then
      if let (``dictRef, #[c, p, k]) := v.getAppFnArgs then
        if !v.hasLooseBVars && r.isAppOfArity ``Option.some 2 && r.appArg! == .bvar 0 && !b.bindingBody!.hasLooseBVar 0 then
          let motive := .lam nm ty (b.bindingBody!.lowerLooseBVars 1 1) .default
          let .forallE _ d _ _ ← inferType (mkApp4 (mkConst ``some_ref) motive c p k) | throwError "engine: some_ref"
          let .forallE _ eqn _ _ := d | throwError "engine: some_ref"
          let some (_, _, t) := eqn.eq? | throwError "engine: some_ref"
          let pf ← close cx (.forallE `h eqn (motive.beta #[t.appArg!]) .default) false fuel
          return mkApp5 (mkConst ``some_ref) motive c p k pf
    if cx.terms then if let some (_, v, r) := (if b.isForall then b.bindingDomain!.eq? else none) then
      if v.isAppOfArity ``Slice.skipMessageAddr 2 && !v.hasLooseBVars && r.isAppOfArity ``Except.ok 3 && r.appArg! == .bvar 0 && !b.bindingBody!.hasLooseBVar 0 then
        if let (``Slice.mk, #[c, p, k]) := (v.getArg! 0).getAppFnArgs then
          let motive := .lam nm ty (b.bindingBody!.lowerLooseBVars 1 1) .default
          let p ← normTerm p
          let gv := v.getArg! 1
          let r := mkApp3 (mkConst ``Slice.mk) c (mkApp3 (mkConst ``addrEnd) c p gv) k
          let pf ← close cx (b.instantiate1 r) false fuel
          return mkAppN (mkConst ``addr_rest) #[c, p, k, gv, motive, pf]
    -- (not `withLocalDecl`: it looks whether the type is a class, by unfolding it)
    withDecl (if nm.hasMacroScopes || nm.isAnonymous then `h else nm) (← normTerm ty) fun x => do
      if ← isProp ty then
        if let some no ← (do if let some no ← otherValue? x then return some no else refuted? x fork) then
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
    | (``Int.rec, #[_, f, g, n]) =>
      -- a `match` on the sign of an integer that is not known
      let zero := toExpr (0 : Int)
      let h ← close cx (.forallE `h (← mkLe zero n) (mkApp f (mkApp (mkConst ``Int.toNat) n)) .default) false fuel
      let h' ← close cx (.forallE `m (mkConst ``Nat) (.forallE `h (← mkEq n (mkApp (mkConst ``Int.negSucc) (.bvar 0))) (.app g (.bvar 1)) .default) .default) false fuel
      let pf := mkAppN (mkConst ``int_sign) #[f, g, n, h, h']
      return pf
    | (``Option.rec, #[α, _, g, f, o]) =>
      let h ← close cx (.forallE `h (← mkEq o (mkApp (mkConst ``Option.none [0]) α)) g .default) true fuel
      if cx.terms then if let (``dictRef, #[c, p, r]) := o.getAppFnArgs then
        let .forallE _ _ body _ ← inferType (mkApp5 (mkConst ``opt_cases_ref) f g c p r) | throwError "engine: opt_cases_ref"
        let .forallE _ (.forallE _ ty _ _) _ _ := body | throwError "engine: opt_cases_ref"
        let some (_, _, some') := ty.eq? | throwError "engine: opt_cases_ref"
        let h' ← close cx (.forallE `h (← mkEq o some') (.app f some'.appArg!) .default) true fuel
        return mkApp7 (mkConst ``opt_cases_ref) f g c p r h h'
      let h' ← close cx (.forallE `c α (.forallE `h (← mkEq o (mkApp2 (mkConst ``Option.some [0]) α (.bvar 0))) (.app f (.bvar 1)) .default) .default) true fuel
      return mkAppN (mkConst ``opt_cases) #[α, f, g, o, h, h']
    | (``Int.NonNeg, #[k]) =>
      -- `a ≤ b` of integers
      match (← kwhnf k).getAppFnArgs with
      | (``Int.ofNat, #[m]) => return mkExpectedPropHint (mkApp (mkConst ``Int.NonNeg.mk) m) w
      | _ => leaf cx .side (← normTerm p)
    | (``Stuck, #[i]) => throwBlocked s!"no rule for {(← ppExpr i).pretty.take 100}"
    | (``False, _) => throwBlocked "a rule that does not take these arguments"
    | _ =>
      -- the globals where a handler starts: nothing is known of the list, it is taken apart as far as the instruction looks
      if cx.splits < 256 then if let some x ← stuckOn? w then
        let ty ← inferType x
        if ty.isAppOfArity ``List 1 && ty.appArg!.isConstOf ``Value then
          let cx' := { cx with splits := cx.splits + 1 }
          let motive ← mkLambdaFVars #[x] p
          let value := mkConst ``Value
          let h0 ← close cx' (motive.beta #[mkApp (mkConst ``List.nil [0]) value]) false fuel
          let h1 ← withDecl `v value fun v => withDecl `globals ty fun l => do
            let pf ← close cx' (motive.beta #[mkApp3 (mkConst ``List.cons [0]) value v l]) false fuel
            mkLambdaFVars #[v, l] (← instantiateMVars pf)
          return mkApp4 (mkConst ``list_cases) motive x h0 h1
      leaf cx .side w

/-- What a state decoded is about to run: the instruction, on what kinds of values, with what continuations in `c0`, `c1`, `c2`. -/
def atInstr (s : Expr) : MetaM String := do
  let cc := s.getArg! 8
  let what ← if !cc.isAppOfArity ``SCont.code 3 then pure s!"{cc.getAppFn}" else do
    let c := cc.getArg! 1
    let c ← if c.isConst then pure ((← unfoldDefinition? c).getD c) else pure c
    match c.getAppFnArgs with
    | (``Code.op, a) | (``Code.sub, a) | (``Code.tab, a) | (``Code.miss, a) => do
      let i := if c.isAppOf ``Code.op || c.isAppOf ``Code.miss then a[2]! else a[3]!
      pure ((← ppExpr i).pretty.take 100)
    | (n, _) => pure s!"{n}"
  let head (e : Expr) : String := (e.getAppFn.constName?.map (·.componentsRev.head!.toString)).getD "?"
  let mut kinds := #[]
  let mut l := s.getArg! 0
  for _ in [0:5] do
    if let (``List.cons, #[_, v, t]) := l.getAppFnArgs then
      kinds := kinds.push (head v)
      l := t
  return s!"{what} on {kinds}, continuations {head (s.getArg! 1)} {head (s.getArg! 2)} {head (s.getArg! 3)}"

/-- `x` with the leaves of `s`, unless it is blocked, or fails: then why. -/
def attempt {α : Type} (x : EM α) : EM (Except String α) := do
  let saved ← get
  let mctx ← getMCtx
  try return .ok (← x)
  catch e =>
    let back (why : String) : EM (Except String α) := do
      set saved
      setMCtx mctx
      return .error why
    match e with
    | .internal id kv => if id == blockedId then back (kv.getString `why) else throw e
    | _ => if e.isRuntime then throw e else back s!"{(← e.toMessageData.toString).take 300}"

/-- A proof of `Later Γ n s` (`good`: of `Good Γ n s`), `s` written out, by one evaluation: up to the next fork, or as many
steps as the engine can take. The leaves are what is left. -/
def segment (cx : Cx) (s : Expr) (good : Bool := false) : EM Expr := do
  place.set (← placeStr s)
  trc s!"seg {← segments.get} heads {cx.heads.length} at {← place.get} ({(← IO.monoMsNow) % 1000000})"
  if let some W := ← watch.get then if (s.getArg! 8).isAppOfArity ``SCont.code 3 then
    if let some m ← markAt? ((s.getArg! 8).getArg! 0) then W.mark m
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
      -- the instruction and the kinds of the values on top of the stack
      unless why.startsWith "no rule" do
        why := s!"{why}, {← atInstr s'}"
      if good then throwError "engine: the first instruction of a loop: {why}"
      leaf cx (.blocked why) (mkApp3 (mkConst ``Later) cx.Γ cx.n s)
    else go lo

/-! ## Loops -/

theorem later_count {Γ : Ctx} {n : Nat} {s : Nat → SState} (k : Nat) (h0 : k = 0 → Later Γ n (s 0))
    (h1 : ∀ m, k = Nat.succ m → Later Γ n (s (Nat.succ m))) : Later Γ n (s k) := by
  cases k with
  | zero => exact h0 rfl
  | succ m => exact h1 m rfl

theorem good_count {Γ : Ctx} {n : Nat} {s : Nat → SState} (k : Nat) (h0 : k = 0 → Good Γ n (s 0))
    (h1 : ∀ m, k = Nat.succ m → Good Γ n (s (Nat.succ m))) : Good Γ n (s k) := by
  cases k with
  | zero => exact h0 rfl
  | succ m => exact h1 m rfl

/-- The state `s` with `k` turns of its `REPEAT` left. -/
def withTurns (s k : Expr) : Expr :=
  mkAppN s.getAppFn (s.getAppArgs.set! 8 (mkApp (s.getArg! 8).appFn! k))

/-- `segment`; before a turn of a `REPEAT` of a number of turns that is not known, for none left and for some. -/
def segments' (cx : Cx) (s : Expr) (good : Bool := false) : EM Expr := do
  let some k := countOf? s | segment cx s good
  let nat := mkConst ``Nat
  let h0 ← withLocalDeclD `hturns (← mkEq k (mkNatLit 0)) fun h => do
    mkLambdaFVars #[h] (← instantiateMVars (← segment cx (withTurns s (mkNatLit 0)) good))
  let h1 ← withLocalDeclD `turns nat fun m => do
    let m' := mkApp (mkConst ``Nat.succ) m
    withLocalDeclD `hturns (← mkEq k m') fun h => do
      mkLambdaFVars #[m, h] (← instantiateMVars (← segment cx (withTurns s m') good))
  return mkAppN (mkConst (if good then ``good_count else ``later_count)) #[cx.Γ, cx.n, .lam `k nat (withTurns s (.bvar 0)) .default, k, h0, h1]

/-- The continuation that waits for the end of `k`, if `k` says which: the `c0` saved in it, what comes after a loop. -/
def waitsFor? (k : Expr) : Option Expr :=
  let saved (r : Expr) : Option Expr := do
    guard (r.isAppOfArity ``SRegs.mk 7 && (r.getArg! 0).isAppOfArity ``Option.some 2)
    return (r.getArg! 0).appArg!
  match k.getAppFnArgs with
  | (``SCont.code, #[_, _, r]) => saved r
  | (``SCont.clo, #[_, _, r, _, _]) => saved r
  | (``SCont.env, #[_, r]) => saved r
  | (``SCont.whileBody, #[_, _, a]) => some a
  | (``SCont.whileCond, #[_, _, a]) => some a
  | (``SCont.untilBody, #[_, a]) => some a
  | (``SCont.repeatBody, #[_, a, _]) => some a
  | _ => none

/-- The continuations that wait for the end of what runs: its own `c0` where it is about to be entered (the code after a loop has the one of before the loop
saved, that of the state is the loop's then), else `c0`, the one saved in that or that comes after a loop, and so on. -/
def waiting (s : Expr) : Array Expr := Id.run do
  let mut out := #[]
  let mut k := (waitsFor? (s.getArg! 8)).getD (s.getArg! 1)
  for _ in [0:1000] do
    out := out.push k
    let some r := waitsFor? k | break
    k := r
  return out

/-- Whether the state `s` is in a turn of the loop at whose head `h` is: the loop waits for the end of what runs. -/
def inLoop (h s : Expr) : Bool :=
  match loopOf (h.getArg! 8) <|> loopOf (h.getArg! 1) with
  | some l => (loopOf (s.getArg! 8) == some l) || (waiting s).any (loopOf · == some l)
  | none => true
where
  /-- The code of a loop. -/
  loopOf (k : Expr) : Option (Array Expr) := match k.getAppFnArgs with
    | (``SCont.whileBody, #[c, b, _]) => some #[c, b]
    | (``SCont.whileCond, #[c, b, _]) => some #[c, b]
    | (``SCont.untilBody, #[b, _]) => some #[b]
    | (``SCont.againBody, #[b]) => some #[b]
    | (``SCont.repeatBody, #[b, _, _]) => some #[b]
    | _ => none

/-- The states met while the turns of the loop at hand are tried (`loop?`), and how many they may be: the paths through a body with many forks are not put
together there. -/
initialize probed : IO.Ref Nat ← IO.mkRef 0
def probeLimit : Nat := 1500

/-- The heads of loops, by their code and the kinds of the values, that have no family, and why (`loop?`): not tried again. -/
initialize loopFails : IO.Ref (Std.HashMap Expr String) ← IO.mkRef {}

/-- The code about to run, the kinds of the values on the stack. -/
def loopKey (s : Expr) : Expr := Id.run do
  let mut l := s.getArg! 0
  let mut out := #[]
  while l.isAppOfArity ``List.cons 3 do
    out := out.push (l.getArg! 1).getAppFn
    l := l.appArg!
  let cc := headCode s
  return mkAppN (if cc.isAppOfArity ``SCont.code 3 then cc.getArg! 0 else cc) out

/-- The constructors of the values of a state, on the stack and in `c7`. -/
abbrev Kinds := Array Name × Array Name

def stateKinds (s : Expr) : Kinds := (kindsOf (s.getArg! 0), kindsOf (s.getArg! 7))

/-- The kinds that have both, if there are as many values. -/
def Kinds.join (a b : Kinds) : Option Kinds := do
  guard (a.1.size == b.1.size && a.2.size == b.2.size)
  return (a.1.zipWith kindOf b.1, a.2.zipWith kindOf b.2)

/-- The state `s` with values of these kinds, and that both stand for the same state of the VM (the hypotheses of `Later.same`); `none` where they are of these
kinds, or cannot be. -/
def joined (T : Kinds) (s : Expr) : Option (Expr × Array Expr) := do
  let a := s.getAppArgs
  let K := stateKinds s
  guard (K != T && K.1.size == T.1.size && K.2.size == T.2.size)
  let l ← listAs T.1.toList a[0]!
  let r ← listAs T.2.toList a[7]!
  let refl (l : Expr) := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``List [0]) (mkConst ``Value)) (mkApp (mkConst ``denList) l)
  return (mkAppN s.getAppFn ((a.set! 0 l.inst).set! 7 r.inst),
    #[l.pf.getD (refl a[0]!)] ++ (a[1:5].toArray.map genCont.reflCont) ++ #[r.pf.getD (refl a[7]!), genCont.reflCont a[8]!])

/-- A proof about `s` from one about `joined s`. -/
def ofJoined (cx : Cx) (s inst : Expr) (pfs : Array Expr) (pf : Expr) : MetaM Expr := do
  let a := s.getAppArgs
  let b := inst.getAppArgs
  let hc ← mkDecideProof (← mkLe a[9]! b[9]!)
  return mkAppN (mkConst ``Later.same) (#[cx.Γ, cx.n, a[0]!, b[0]!] ++ a[1:5].toArray ++ b[1:5].toArray ++
    #[a[5]!, a[6]!, a[7]!, b[7]!, a[8]!, b[8]!, a[9]!, b[9]!] ++ pfs ++ #[hc, pf])

/-- `p` with variables (loose, to be instantiated) where the states `back` differ from it. -/
def generalize (xs : Array Expr) (p : Expr) (back : Array Expr) : EM (Expr × Array (Name × Expr)) := do
  if back.isEmpty then return (p, #[])
  let go (moved : Array Expr) : MetaM (Expr × Gen) := do
    let G : Gen := { xs, news := ← IO.mkRef #[], olds := ← IO.mkRef {}, moved }
    let x := p.getAppArgs
    let ys (i : Nat) : Array Expr := back.map (·.getArg! i)
    let mut z := #[← G.list x[0]! (ys 0)]
    for i in [1:5] do
      unless (ys i).all (· == x[i]!) do throwError "engine: a loop that changes a continuation"
      z := z.push x[i]!
    z := z.push (← G.at `c4 (mkConst ``Cell) x[5]! (ys 5))
    z := z.push (← G.at `c5 (mkConst ``Cell) x[6]! (ys 6))
    z := z.push (← G.list x[7]! (ys 7))
    -- (the turns left of a `REPEAT`)
    let cc ← if x[8]!.isAppOfArity ``SCont.repeatBody 3 && (ys 8).all (·.isAppOfArity ``SCont.repeatBody 3) then
        pure (mkApp x[8]!.appFn! (← G.at `turns (mkConst ``Nat) x[8]!.appArg! ((ys 8).map (·.appArg!))))
      else pure x[8]!
    z := z.push cc |>.push x[9]!
    return (mkAppN p.getAppFn z, G)
  let (_, G) ← go #[]
  -- (what is made of a variable that moves moves)
  let moved := (← G.olds.get).fold (init := #[]) fun acc x bs => if bs.all (· == x) then acc else acc.push x
  let (q, G) ← go moved
  return (q, (← G.news.get).map fun (nm, ty, _) => (nm, ty))

/-- The state `s` without what the values are that are made of variables met on the way (not of `outer`): in the family of a loop their places have a variable, whatever
they are. -/
def probeKey (outer : LocalContext) (s : Expr) : MetaM Expr := do
  let o : GenOpts := { roots := outer.contains, keep := true }
  let a := s.getAppArgs
  let zero := mkConst ``Nat.zero
  let one (c : Expr) : Expr := if anyFVar c (!outer.contains ·) then zero else c
  let go : GenM Expr := do
    let l ← genValues o false 100000 a[0]!
    let mut ks := #[]
    for i in [1, 2, 3, 4, 8] do ks := ks.push (← genCont o 10000 a[i]!).pat
    let r ← genValues o true 100000 a[7]!
    return mkAppN s.getAppFn #[l.pat, ks[0]!, ks[1]!, ks[2]!, ks[3]!, one a[5]!, one a[6]!, r.pat, ks[4]!, a[9]!]
  let (p, vars) ← go.run #[]
  let news : Std.HashSet Expr := (Array.range vars.size).foldl (fun st k => st.insert (genVar k)) {}
  return p.replace fun e => if news.contains e then some zero else none

/-- The states of the head `h` reached from the state `s` in `fuel` evaluations on each path, without a proof; `found` is run at
each, in its context. Not looked at: what comes after the loop, a state that differs from one met before (`seen`) only by values made of variables met on the
way (`probeKey`). When there are too many the ones found must do: the family is a guess, the proof of a turn shows whether it is one. The states of the head of a loop
in the turn (`inner`: the last one of the path, over variables of its own) are widened as they come, not followed one after another. -/
def probeStates (cx : Cx) (outer : LocalContext) (seen : IO.Ref (Std.HashSet Expr)) (h s : Expr) (found : Expr → MetaM Unit) (fuel : Nat)
    (inner : List (Expr × Array Expr) := []) : EM Unit := do
  let fuel + 1 := fuel | return
  if (← probed.get) > probeLimit then return
  unless inLoop h s do trc s!"  (out of the loop at {← placeStr s})"; return
  let key ← probeKey outer s
  if (← seen.get).contains key then atPlace "probed, seen" s; return
  atPlace "probed" s
  seen.modify (·.insert key)
  probed.modify (· + 1)
  let go (s : Expr) (inner : List (Expr × Array Expr)) : EM Unit := do
    -- (the same evaluation as in the proof, whose terms are dropped)
    let (_, leaves) ← (segments' cx s).run #[]
    for l in leaves do
      unless l.kind matches .later do
        if let .blocked why := l.kind then trc s!"  (stopped: {why})"
        continue
      l.goal.withContext do
        let s' := (← instantiateMVars (← l.goal.getType)).getArg! 2
        if sameHead h s' then atPlace "a turn" s'; found s' else probeStates cx outer seen h s' found fuel inner
  unless isHead s && !sameHead h s do return ← go s inner
  let some (t, xs) := inner.find? (sameHead ·.1 s) | return ← go s ((s, #[]) :: inner)
  if (matchState xs (withCh t (s.getArg! 9)) s (Array.replicate xs.size none)).isSome then return
  match ← attempt (generalize xs t #[s]) with
  | .error _ => go s ((s, #[]) :: inner)
  | .ok (t', new) =>
    withLocalDeclsDND new fun ys => do
      let t' := t'.replaceFVars ((Array.range ys.size).map genVar) ys
      go t' ((t', xs ++ ys) :: inner)

/-- `fixed` with the values of the state `p` of a head that are of none of its variables `xs`. -/
def withFixed (fixed : Std.HashSet Expr) (p : Expr) (xs : Array Expr) : Std.HashSet Expr := Id.run do
  let own (e : Expr) : Bool := anyFVar e fun x => xs.contains (.fvar x)
  let mut out := fixed
  for i in [5, 6] do
    let c := p.getArg! i
    unless own c do out := out.insert c
  let mut todo := #[p.getArg! 0, p.getArg! 7]
  for _ in [0:100000] do
    let some l := todo.back? | break
    todo := todo.pop
    if l.isAppOfArity ``List.cons 3 then
      let v := l.getArg! 1
      todo := todo.push l.appArg!
      if v.isAppOfArity ``SVal.tuple 1 then todo := todo.push v.appArg!
      unless own v do out := out.insert v
  return out

/-- The induction of a loop for the family `p` of the states of its head over the variables `xs`, and its instance at
the state `s`. `walks`: the variables that walk over an action list, from what they are in `s`. -/
def loopProof (cx : Cx) (s : Expr) (xs : Array Expr) (p : Expr) (walks : Array Expr) : EM Expr := do
  let nat := mkConst ``Nat
  -- (a variable that was only in a term which a turn changes, an amount in a builder, is in the family no more: nothing says what it is in `s`)
  let xs := xs.filter fun x => p.containsFVar x.fvarId!
  let walks := walks.filter xs.contains
  let keeps := (if xs.contains (p.getArg! 5) then match cx.data? with
      | some (q, _) => #[(p.getArg! 5, q)]
      | none => #[] else #[]) ++ (if xs.contains (p.getArg! 6) then #[(p.getArg! 6, cx.acts)] else #[])
  let s1 := withCh s (headCh s)
  let some inst := matchState xs p s1 (Array.replicate xs.size none) | throwError "engine: the head of a loop"
  let some vals := inst.mapM id | throwError "engine: a variable of the family of a loop"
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
          let cx' := { cx with n := k, heads := { state := p, vars := xs, keeps, ih, le } :: heads, fixed := withFixed cx.fixed p xs }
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

/-- The kinds of the values of the states that came back to the head at hand. -/
initialize kindsMet : IO.Ref (Array Kinds) ← IO.mkRef #[]

/-- A loop, from the state `s` of its head: the family of the states of the head is found by running its body, what a turn
changes made variables, `turns` times at most. `own`: the variables of a state generalized, which the family has; if nothing
else is in the state (`wide`), it is the family. -/
def loop? (cx : Cx) (s : Expr) (own : Array Expr) (wide : Bool) (T? : Option Kinds := none) (turns : Nat := 5) : EM (Option Expr) := do
  -- variables of its own: what is known of those of the state does not hold of the others of the family
  withLocalDeclsDND (← own.mapM fun x => return (← x.fvarId!.getUserName, ← inferType x)) fun xs => do
    let p := (withCh s (headCh s)).replaceFVars own xs
    -- (the state came back to this head around as none of its family: what differs from that moves too)
    let like (t : Expr) : MetaM Expr := do
      kindsMet.modify (·.push (stateKinds t))
      return ((T?.bind (joined · t)).map (·.1)).getD t
    let prior ← ((cx.heads.filterMap fun h => if sameHead h.state s then some h.state else none) ++ cx.unrolled.filter (sameHead · s)).toArray.mapM fun t => (like t : MetaM Expr)
    -- (a first turn that changed the kinds, null and then a cell, says nothing of the others)
    let prior := if T?.isNone then prior.filter (loopKey · == loopKey s) else prior
    if wide then loopProof cx s xs p #[] else widen like prior turns xs p
where
  widen (like : Expr → MetaM Expr) (prior : Array Expr) : Nat → Array Expr → Expr → EM (Option Expr)
    | 0, _, _ => throwError "engine: a loop of whose states no family was found"
    | k + 1, xs, p => do
      let found ← IO.mkRef #[]
      let saved ← get
      let mctx ← getMCtx
      -- the cells that a turn leaves as they are or moves to their first reference, the tag of an action read
      let walks ← IO.mkRef (← xs.filterM fun x => return (← inferType x).isConstOf ``Cell && x != p.getArg! 5 && x != p.getArg! 6)
      probeStates cx (← getLCtx) (← IO.mkRef {}) p p (fuel := 400) fun s' => do
        let s' ← like s'
        found.modify (·.push s')
        let some inst := matchState xs (withCh p (s'.getArg! 9)) s' (Array.replicate xs.size none) | return
        walks.set (← (← walks.get).filterM fun x => do
          let some y := (xs.idxOf? x).bind (inst[·]!) | return true
          return y == x || (firstRef? y == some x && (← walkStep? x x).isSome))
      set saved
      setMCtx mctx
      let (p', new) ← generalize xs p ((← found.get) ++ prior)
      trc s!"  turns found: {(← found.get).size}, variables {xs.size} + {new.size}"
      if new.isEmpty then return some (← loopProof cx s xs p (← walks.get))
      withLocalDeclsDND new fun ys => widen like prior k (xs ++ ys) (p'.replaceFVars ((Array.range ys.size).map genVar) ys)

/-- Where two terms differ but for the variables `xs` of the first, for the log: the first `max` places. -/
def termDiff (xs : Array Expr) (max : Nat) (a b : Expr) (acc : Array (Expr × Expr)) : Array (Expr × Expr) :=
  if a == b || acc.size ≥ max || xs.contains a then acc else
  match a, b with
  | .app f x, .app g y => if f.getAppFn == g.getAppFn && f.getAppNumArgs == g.getAppNumArgs && f.getAppFn.isConst then
      termDiff xs max x y (termDiff xs max f g acc) else acc.push (a, b)
  | _, _ => acc.push (a, b)

def showDiff (xs : Array Expr) (a b : Expr) : MetaM String := do
  let show' (e : Expr) : MetaM String := do
    try return (((← ppExpr e).pretty 200).replace "\n" " ").take 90 catch _ => return "?"
  return "; ".intercalate (← (termDiff xs 6 a b #[]).toList.mapM fun (a, b) => do return s!"{← show' a} ~ {← show' b}")

/-- The state `s` of the head of a loop around: by the hypothesis of its induction. -/
def byHead? (cx : Cx) (s : Expr) : EM (Option Expr) := do
  for h in cx.heads do
    unless sameHead h.state s && chOf s ≤ chOf h.state do continue
    let p := h.state
    let fits (s : Expr) := matchState h.vars (withCh p (s.getArg! 9)) s (Array.replicate h.vars.size none)
    -- (a family of joined kinds, `joined`)
    let s₀ := s
    let j? := if (fits s).isSome then none else joined (stateKinds p) s
    let s := (j?.map (·.1)).getD s
    let some inst := fits s
      | do trc s!"  not the family of the head at {← placeStr h.state}: {← showDiff h.vars p s}"
           continue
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
    let pf := mkAppN (mkConst ``Later.chain) (#[cx.Γ, cx.n] ++ a[0:9].toArray ++ #[s.getArg! 9, a[9]!, hch, pf])
    return some (← match j? with | some (inst, pfs) => ofJoined cx s₀ inst pfs pf | none => pure pf)
  return none

/-- A proof of `Later Γ n s` with what is left of it. `own`, `wide`: of a state generalized, as `loop?` takes them. -/
def expand (cx : Cx) (s : Expr) (own : Array Expr) (wide : Bool) : EM Expr := do
  if (s.getArg! 8).isAppOfArity ``SCont.code 3 && ((s.getArg! 8).getArg! 0).hasFVar then
    return ← leaf cx (.blocked "the code that runs is not the contract's own: it comes out of the message or of the data") (mkApp3 (mkConst ``Later) cx.Γ cx.n s)
  if let some pf ← byHead? cx s then return pf
  if isHead s then
    -- a state more general than those of the turn it is met in comes back as none of the family, and would go round in a loop of its own: the states themselves
    -- come back as some of it, or it is widened there (where a run may be let go of, a general state that is stopped is one more try, no more)
    if cx.terms && (cx.heads.drop (cx.heads.length - cx.around)).any (sameHead ·.state s) then
      return ← leaf cx (.blocked "a general state comes back to the head of a loop around as none of its states") (mkApp3 (mkConst ``Later) cx.Γ cx.n s)
    -- a turn that comes back in another shape again and again
    if (cx.heads.filter (sameHead ·.state s)).length ≥ 3 then
      return ← leaf cx (.blocked "a loop whose turns change the kinds of the values again and again") (mkApp3 (mkConst ``Later) cx.Γ cx.n s)
    let t0 ← IO.monoMsNow
    let key := loopKey s
    let r ← match (← loopFails.get)[key]? with
      | some why => pure (.error why)
      | none => do
        probed.set 0
        kindsMet.set #[]
        let mut r ← attempt (loop? cx s own wide)
        if let .error why := r then
          -- the kinds that have all that were met, more of them each time
          let mut why := why
          let mut T := stateKinds s
          for _ in [0:4] do
            unless (why.splitOn "changes the kind of a value").length > 1 do break
            let some T' := (← kindsMet.get).foldlM (·.join ·) T | break
            if T' == T then break
            T := T'
            let some (s', pfs) := joined T s | break
            let r' ← attempt do (← loop? cx s' own wide (T? := some T)).mapM fun pf => (ofJoined cx s s' pfs pf : MetaM Expr)
            match r' with
            | .ok _ => r := r'; break
            | .error w => why := w
        if let .error why := r then loopFails.modify (·.insert key why)
        pure r
    trc s!"loop {(← IO.monoMsNow) - t0} ms, {← probed.get} states tried"
    -- (a loop whose first turn changes the kinds of its values, null and then a cell: the turn is run, the head comes back with the kinds that stay)
    match r with
    | .ok (some pf) => return pf
    | .ok none => pure ()
    | .error why =>
      trc s!"  no loop: {why}"
      -- (a `REPEAT` of a number written in the code ends)
      if (isHead.turnsOf? s).isSome && (countOf? s).isNone then return ← segment cx s
      if (cx.unrolled.filter (sameHead · s)).length ≥ 8 then
        return ← leaf cx (.blocked s!"a loop whose turns change the kinds of the values, the depth of the stack or the continuations: {why}") (mkApp3 (mkConst ``Later) cx.Γ cx.n s)
      return ← segments' { cx with unrolled := s :: cx.unrolled } s
  segments' cx s

/-! ## The whole of a run

The states a run goes on from are goals, taken one after another. The proof of each becomes a theorem of its own, over the
variables and hypotheses it uses: a state met again (after a fork whose branches come together, or whose difference is not
looked at further on) is an instance of it, if the hypotheses it needs are there. -/

/-- Something left of a run. -/
structure Left where
  msg : MessageData
  /-- An instruction without a rule, or without one for such values: another form of the state would seldom help. -/
  noRule : Bool := false
  /-- Then the place and the reason, `Solver.hard`. -/
  key : String := ""
  deriving Inhabited

/-- A state searched before: `body` = `Later Γ n s` over the variables `args`, its theorem `type` = `∀ args, body` (`none`:
something was left of it). -/
structure Entry where
  body : Expr
  type : Expr
  args : Array Expr
  thm : Option Expr
  /-- What was left of it, and in how many general states it was searched. -/
  left : Array Left := #[]
  level : Nat := 0

/-! ### The most general state of a shape (General.lean) -/

/-- A state `s` generalized: `pat` is a state over the variables `genVar k`, the `k`-th of the type and the value `vars[k]`;
`keeps`: the variables something is asked of, with it and its proof for the value. `inst`: the instance of `pat`; `pfs`: the
parts of `s` stand for those of `inst` (the hypotheses of `Later.same`). -/
structure General where
  pat : Expr
  vars : Array (Name × Expr × Expr)
  keeps : Array (Nat × Expr × Expr)
  inst : Expr
  pfs : Array Expr

/-- `s` generalized; `data?`, `acts?`: the proofs of what is asked of `c4` and of `c5`, here with the predicate (`none`: they stay). -/
def general (cx : Cx) (s : Expr) (wide : Bool) (data? : Option Expr) (acts? : Option (Expr × Expr)) : MetaM General := do
  let built ← IO.mkRef #[]
  let o : GenOpts := { roots := cx.roots.contains, wide, keep := !cx.anyData, stays := cx.stays, fixed := cx.fixed, ordinary := ordinary?, built := if cx.terms then some built else none }
  let a := s.getAppArgs
  let data? := if o.keep && (!cx.terms || a[5]!.isAppOf ``Cell.mk) && !(anyFVar a[5]! (!o.roots ·)) || o.fixed.contains a[5]! then none else data?
  let acts? := if o.fixed.contains a[6]! then none else acts?
  let list := mkApp (mkConst ``List [0]) (mkConst ``Value)
  let cell := mkConst ``Cell
  let go : GenM _ := do
    -- the data and the actions
    let cell := mkConst ``Cell
    let mut keeps : Array (Nat × Expr × Expr) := #[]
    let mut c4 := a[5]!
    let mut c5 := a[6]!
    if let (some h, some (q, _)) := (data?, cx.data?) then
      keeps := keeps.push ((← get).size, q, h)
      c4 ← genNew `c4 cell c4
    else if c4.isFVar && !o.roots c4.fvarId! && !o.fixed.contains c4 then c4 ← genNew `c4 cell c4
    if let some (A, h) := acts? then
      keeps := keeps.push ((← get).size, A, h)
      c5 ← genNew `c5 cell c5
    else if c5.isFVar && !o.roots c5.fvarId! && !o.fixed.contains c5 then c5 ← genNew `c5 cell c5
    -- data or actions that stay as they are: so do the values made of the same variables
    let stay := if o.keep then (if c4 == a[5]! then (collectFVars {} c4).fvarIds else #[]) ++ (if c5 == a[6]! then (collectFVars {} c5).fvarIds else #[])
      else #[]
    let o := { o with
      data := if o.keep && c4 != a[5]! then some (a[5]!, c4) else none
      roots := if stay.isEmpty then o.roots else fun x => o.roots x || stay.contains x }
    let l ← genValues o false 100000 a[0]!
    let mut ks : Array GenPart := #[]
    for i in [1, 2, 3, 4, 8] do ks := ks.push (← genCont o 10000 a[i]!)
    let r ← genValues o true 100000 a[7]!
    -- (a continuation with values of its own is entered at the start of a chain)
    let ch := if a[8]!.isAppOf ``SCont.clo then a[9]! else match a[9]!.nat? <|> a[9]!.rawNatLit? with
      | some k => if k ≤ 2 then mkNatLit 2 else a[9]!
      | none => a[9]!
    let refl (l : Expr) := mkApp2 (mkConst ``Eq.refl [1]) list (mkApp (mkConst ``denList) l)
    let state (p : GenPart → Expr) (c4 c5 : Expr) :=
      mkAppN s.getAppFn #[p l, p ks[0]!, p ks[1]!, p ks[2]!, p ks[3]!, c4, c5, p r, p ks[4]!, ch]
    let cont (i j : Nat) := ks[i]!.pf.getD (genCont.reflCont a[j]!)
    return (state (·.pat) c4 c5, keeps, state (·.inst) a[5]! a[6]!,
      #[l.pf.getD (refl a[0]!), cont 0 1, cont 1 2, cont 2 3, cont 3 4, r.pf.getD (refl a[7]!), cont 4 8])
  let ((pat, keeps, inst, pfs), vars) ← go.run #[]
  let keeps := keeps ++ (← built.get)
  return { pat, vars, keeps, inst, pfs }

/-- What an argument of the theorem of a general state is: the `k`-th value, what is asked of it, the steps left, a variable of the
context, a hypothesis on the variables around (or another of its type, in which the steps left are the loose variable). -/
inductive GenArg | val (k : Nat) | keep (k : Nat) | steps | var (x : Expr) | hyp (x type : Expr)
  deriving Inhabited

/-- What is known of a general state. -/
inductive GenEntry
  | thm (thm : Expr) (args : Array GenArg)
  /-- Something was left of it. -/
  | failed
  /-- It leads to an instruction without a rule. -/
  | noRule (left : Array Left)
  deriving Inhabited

/-- A proof of `p` from the hypotheses of the loops around, `p` with the steps left here where one of them has those at its head: that they are no more than the
steps of a head, the hypothesis of an induction for fewer steps. (What is proved after a loop has the steps of its turn, and rests on the hypotheses of the
loops around.) -/
def Cx.fewer? (cx : Cx) (p : Expr) : MetaM (Option Expr) := do
  for h in cx.heads do
    let le ← inferType h.le
    if le == p then return some h.le
    let .forallE _ nat (.forallE _ lt b _) _ := p | continue
    unless lt.isAppOfArity ``LT.lt 4 && lt.appArg! == cx.n do continue
    let .forallE _ _ (.forallE _ _ b' _) _ ← inferType h.ih | continue
    unless b' == b do continue
    return some <| ← withLocalDeclD `m nat fun m => do
      withLocalDeclD `hm (← mkLt m cx.n) fun hm => do
        mkLambdaFVars #[m, hm] (mkApp2 h.ih m (← mkAppM ``Nat.lt_of_lt_of_le #[hm, h.le]))
  return none

/-- The proof of `Later Γ n s` from the theorem of its general state; `none`: it is one of another context, or asks what this one does not
know. -/
def General.use (g : General) (cx : Cx) (s thm : Expr) (args : Array GenArg) : MetaM (Option Expr) := do
  let lctx ← getLCtx
  let arg : GenArg → MetaM (Option Expr)
    | .val k => return some g.vars[k]!.2.2
    | .keep k => return some g.keeps[k]!.2.2
    | .steps => return some cx.n
    | .var x => return if lctx.contains x.fvarId! then some x else none
    | .hyp x type => do
      let type := type.instantiate1 cx.n
      if (lctx.find? x.fvarId!).any (·.type == type) then return some x
      if let some h := lctx.findDecl? fun d => if !d.isImplementationDetail && d.type == type then some d.toExpr else none then return some h
      cx.fewer? type
  let mut vals := #[]
  for a in args do
    let some v ← arg a | return none
    vals := vals.push v
  let a := s.getAppArgs
  let b := g.inst.getAppArgs
  let hc ← mkDecideProof (← mkLe a[9]! b[9]!)
  return some (mkAppN (mkConst ``Later.same) (#[cx.Γ, cx.n, a[0]!, b[0]!] ++ a[1:5].toArray ++ b[1:5].toArray ++
    #[a[5]!, a[6]!, a[7]!, b[7]!, a[8]!, b[8]!, a[9]!, b[9]!] ++ g.pfs ++ #[hc, mkAppN thm vals]))

/-- The context without the variables and hypotheses that neither the search around nor `e` needs; what is known of the variables that stay
stays. -/
def smallCtx (cx : Cx) (e : Expr) : MetaM (LocalContext × LocalInstances) := do
  let lctx ← getLCtx
  let all := cx.heads.foldl (init := #[cx.Γ, cx.hΓ, cx.n, cx.acts, e]) fun acc h =>
    acc ++ #[h.state, h.ih, h.le] ++ h.vars ++ h.keeps.map (·.2)
  let mut todo := all.foldl (fun st e => collectFVars st e) {} |>.fvarIds
  let mut need : Std.HashSet FVarId := {}
  while !todo.isEmpty do
    let x := todo.back!
    todo := todo.pop
    if need.contains x then continue
    need := need.insert x
    let some d := lctx.find? x | continue
    todo := todo ++ (collectFVars {} d.type).fvarIds
    if let some v := d.value? then todo := todo ++ (collectFVars {} v).fvarIds
  let mut props : Std.HashSet FVarId := {}
  unless cx.anyData do
    for d in lctx do if ← isProp d.type then props := props.insert d.fvarId
  let gone := lctx.foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail || cx.roots.contains d.fvarId || need.contains d.fvarId ||
        (!cx.anyData && props.contains d.fvarId && !anyFVar d.type fun x => !(cx.roots.contains x || need.contains x)) then acc else acc.push d.fvarId
  let goneSet : Std.HashSet FVarId := gone.foldl (·.insert ·) {}
  return (gone.foldl (·.erase ·) lctx, (← getLocalInstances).filter fun i => !goneSet.contains i.fvar.fvarId!)

/-- The time (ms of the monotonic clock) when the search of the kind of runs at hand is over, before the end of all (`Check.deadlineOver`). -/
initialize kindDeadline : IO.Ref (Option Nat) ← IO.mkRef none

def timeOver : BaseIO Bool := do
  if ← Check.deadlineOver then return true
  let some d ← kindDeadline.get | return false
  return d < (← IO.monoMsNow)

/-- `mkAuxLemma`, checked by the kernel at once: an error is thrown here, about the state at hand, and not reported when all is over. -/
def lemmaNow (levels : List Name) (type value : Expr) : MetaM Name := withOptions (Elab.async.set · false) do mkAuxLemma levels type value

/-- How deep the search goes, by its fuel, how many forks and jumps one path may have, how often it may come by one place. -/
def searchFuel : Nat := 100000
def pathLimit : Nat := 1000
def visitLimit : Nat := 100

/-- How many returns to one place of the code wait one in another: of a function that calls itself. -/
def nested (s : Expr) : Nat := Id.run do
  let mut seen : Std.HashMap Expr Nat := {}
  let mut most := 0
  for k in waiting s do
    if k.isAppOfArity ``SCont.code 3 || k.isAppOfArity ``SCont.clo 5 then
      let n := seen[k.getArg! 0]?.getD 0 + 1
      seen := seen.insert (k.getArg! 0) n
      most := max most n
  return most
def nestLimit : Nat := 8

/-- When a search ends before everything is searched. -/
inductive Stop
  | never
  /-- At the first thing left but for instructions without a rule. -/
  | failed
  | always

/-- The variables around the goal `g` as those of the start (the fields of data taken apart, what a loop keeps the same): values made of them
stay in a general state. -/
def Cx.at (cx : Cx) (g : MVarId) : MetaM Cx := do
  if cx.anyData then return cx
  return { cx with roots := (← g.getDecl).lctx.getFVarIds.foldl (·.insert ·) cx.roots }

/-- What is done with the leaves the search leaves, and what it has found. -/
structure Solver where
  /-- The end of a path or a side condition: the report, if it is not proved. The flag: of a general state, where it is given up soon. -/
  finish : Bool → LeafKind → MVarId → TacticM (Option MessageData)
  /-- The hypotheses of a turn of a loop taken apart: the goals it becomes. -/
  turn : MVarId → TacticM (List MVarId)
  /-- What else tells two states apart (`engine.masters`: what the path knows of the sender). -/
  facts : MetaM (Array Expr) := return #[]
  /-- Whose the message is by conditions on what the run has read (`roots`: the variables it does not): propositions without it, with their proofs. They are made
  hypotheses, so that a general state, without what was read, keeps them. -/
  named : (roots : FVarId → Bool) → MetaM (Array (Expr × Expr)) := fun _ => return #[]
  /-- `Cx.prove`. -/
  prove : Expr → MetaM (Option Expr) := fun _ => return none
  /-- `Cx.read`. -/
  read : Expr → MetaM (Option (Expr × Expr)) := fun _ => return none
  /-- What is asked of new data and of the actions is asked at once, where they are made (`Cx.prove` names the place), once with the same facts. -/
  eager : Bool := false
  told : IO.Ref (Std.HashSet Expr)
  /-- What is not shown of a run may be let go of (`blocked`). -/
  free : Bool := false
  /-- The places let go of in the search for the lists (`ENGINE_FREE`): not searched again, where that is allowed. -/
  known : Std.HashSet String := {}
  /-- Whether the state could be let go of: the run is told by one who may do anything. -/
  letGo : String → Cx → MVarId → TacticM Bool := fun _ _ _ => return false
  /-- A blocked state: the reports of what is not proved of it. -/
  blocked : String → Cx → MVarId → TacticM (Array MessageData)
  reports : IO.Ref (Array Left)
  memo : IO.Ref (Std.HashMap Expr (Array Entry))
  /-- The general states searched, by their patterns: theorems that ask different things of the variables around, or one failure. -/
  gens : IO.Ref (Std.HashMap Expr (Array GenEntry))
  /-- The shapes met. -/
  seen : IO.Ref (Std.HashSet Expr)
  /-- How many shapes there are of a place of the code (with the continuations and the depth of the stack). -/
  shapes : IO.Ref (Std.HashMap (Array Expr × Nat) Nat)
  /-- What is known of the states met at such a place, each shape of which was new: the values of the first, which integers were others in another, how many. -/
  firsts : IO.Ref (Std.HashMap (Array Expr × Nat) (Array Expr × Array Bool × Nat))
  /-- The proofs that data satisfy the invariant. -/
  kept : IO.Ref (Std.HashMap Expr (Option Expr))
  /-- The states met again. -/
  hits : IO.Ref Nat
  stop : Stop := .never
  /-- How many general states the search is in. -/
  level : Nat := 0
  /-- The places, each with the reason, where a run that is in no general state was let go of. In a general state a run is let go of only there: elsewhere the
  state it was made of may go on where it does not (an optional cell for a cell, any number for one the instruction takes). -/
  hard : IO.Ref (Std.HashSet String)

def Solver.over (S : Solver) : TacticM Bool := do
  match S.stop with
  | .never => return false
  -- (where a run may be let go of the state itself is tried next: what is searched on here would be searched again)
  | .failed => return (← S.reports.get).any fun l => S.free || !l.noRule
  | .always => return !(← S.reports.get).isEmpty

def Solver.report (S : Solver) (left : Array Left) : TacticM Unit := S.reports.modify (· ++ left)

/-- Each reason once. -/
def once (left : Array Left) : Array Left :=
  left.foldl (init := #[]) fun rs l => if l.key != "" && rs.any (·.key == l.key) then rs else rs.push l

/-- Whether all that was left is where a run in no general state was let go of for the same reasons: now it is let go of there. -/
def Solver.settled (S : Solver) (left : Array Left) : TacticM Bool := do
  let hard ← S.hard.get
  return S.free && !left.isEmpty && left.all fun l => l.noRule && hard.contains l.key

def Solver.remember (S : Solver) (key : Expr) (e : Entry) : TacticM Unit :=
  S.memo.modify fun m => m.insert key ((m[key]?.getD #[]).push e)

/-- What entries are looked for by: the code about to run. -/
def memoKey (s : Expr) (facts : Array Expr := #[]) : Expr := (mkAppN · facts) <|
  let cc := headCode s
  if cc.isAppOfArity ``SCont.code 3 then cc.getArg! 0 else cc

/-- Why the path that comes to the state `s` after `depth` states (counted twice) is not followed, if so; the context with this one. -/
def tooLong (cx : Cx) (s : Expr) (depth : Nat) : Option String × Cx :=
  let met := (cx.visits.find? (memoKey s)).getD 0 + 1
  (if depth > 2 * pathLimit then some s!"a path of more than {pathLimit} forks and jumps, a recursion?"
    else if met > visitLimit then some s!"a path that comes by one place more than {visitLimit} times, a recursion?"
    else if nested s > nestLimit then some "a function that calls itself"
    else none, { cx with visits := cx.visits.insert (memoKey s) met })

/-- What a state searched before says of another. -/
inductive Met
  | no
  /-- The same state, and it was not proved. -/
  | failed
  | proof (e : Expr)

/-- The goal type `t` as an instance of `e` in the current context; `prove`: a hypothesis that is not one of the context. -/
def Entry.use (e : Entry) (t : Expr) (prove : Expr → TacticM (Option Expr) := fun _ => return none) : TacticM Met := do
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
          match lctx.findDecl? fun x => if !x.isImplementationDetail && x.type == d then some x.toExpr else none with
          | some h => pure (some h)
          | none => prove d
        else pure none
    let some v := v? | return .no
    vals := vals.push v
    ty := b.instantiate1 v
  return .proof (mkAppN thm vals)

/-- A proof that the data `c4` satisfy the predicate of `cx.data?`, if there is one. -/
def Solver.keeps? (S : Solver) (cx : Cx) (c4 : Expr) : TacticM (Option Expr) := do
  let some (q, _) := cx.data? | return none
  let lctx ← getLCtx
  if let some r := (← S.kept.get)[c4]? then
    match r with
    | none => return none
    | some h => if !anyFVar h (!lctx.contains ·) then return some h
  let (h, leaves) ← (keepProof cx q c4).run #[]
  let mut ok := true
  for l in leaves do if ok then ok := (← S.finish true l.kind l.goal).isNone
  let r ← if ok then some <$> instantiateMVars h else pure none
  S.kept.modify (·.insert c4 r)
  return r

/-- What is asked of the data and of the actions of the state `g` is about, if they are new. -/
def Solver.tell (S : Solver) (cx : Cx) (g : MVarId) : TacticM Unit := g.withContext do
  let (``Later, #[_, _, s]) := (← instantiateMVars (← g.getType)).getAppFnArgs | return
  let facts ← S.facts
  let new (k : Nat) : TacticM Bool := do
    let key := mkApp (mkAppN (s.getArg! k) facts) (toExpr k)
    if (← S.told.get).contains key then return false
    S.told.modify (·.insert key)
    return true
  unless (s.getArg! 5).isFVar || (s.getArg! 5).isAppOf ``Cell.mk || !(← new 5) do
    if (← IO.getEnv "ENGINE_MASTERS") == some "2" then logLine s!"[new data] {((← ppExpr (s.getArg! 5)).pretty 1000000).take 6000}"
    discard <| Check.timed "told: data" (S.keeps? cx (s.getArg! 5))
  if ((s.getArg! 6).isAppOf ``OutAction.sendMsg || (s.getArg! 6).isAppOf ``OutAction.setCode) && (← new 6) then discard <| acts? cx.prove cx.acts (s.getArg! 6)

/-- The most that is known of an action list of what is asked of it: that it has no message yet, a reserve (`ActsBy`), else what is asked. -/
def actsMost? (cx : Cx) (c5 : Expr) : MetaM (Option (Expr × Expr)) := do
  if cx.acts.isAppOfArity ``ActsBy 6 then
    let K := cx.acts.getAppArgs[0:4].toArray
    let bool (b : Bool) : Expr := mkConst (if b then ``Bool.true else ``Bool.false)
    return (← actsBy? cx.prove K c5).map fun (held, sent, h) => (mkAppN (mkConst ``ActsBy) (K ++ #[bool held, bool sent]), h)
  return (← acts? cx.prove cx.acts c5).map (cx.acts, ·)

/-- The code about to run and all that is left as it is by a generalization. -/
def shapeKey (s : Expr) : Array Expr × Nat := Id.run do
  let a := s.getAppArgs
  let mut l := a[0]!
  let mut n := 0
  while l.isAppOfArity ``List.cons 3 do l := l.appArg!; n := n + 1
  return (#[memoKey s] ++ a[1:5].toArray, n)

/-- The values of a state, those of the stack and then those of `c7`. -/
def valuesOf (s : Expr) : Array Expr := Id.run do
  let mut out := #[]
  for i in [0, 7] do
    let mut l := s.getArg! i
    while l.isAppOfArity ``List.cons 3 do
      out := out.push (l.getArg! 1)
      l := l.appArg!
  return out

/-- The state `s` with a variable for each integer at the places `moved` (of `valuesOf`), all else as it is. -/
def generalInts (s : Expr) (moved : Array Bool) : MetaM General := do
  let a := s.getAppArgs
  let rec list (l : Expr) (i : Nat) : Nat → StateT (Array (Name × Expr × Expr)) MetaM (Expr × Nat)
    | 0 => return (l, i)
    | fuel + 1 => do
      unless l.isAppOfArity ``List.cons 3 do return (l, i)
      let v := l.getArg! 1
      let v' ← if moved[i]?.getD false && v.isAppOfArity ``SVal.int 1 then do
          let k := (← get).size
          modify (·.push (`i, mkConst ``Int, v.appArg!))
          pure (mkApp v.appFn! (genVar k))
        else pure v
      let (t, j) ← list l.appArg! (i + 1) fuel
      return (mkApp2 l.appFn!.appFn! v' t, j)
  let ((l, r), vars) ← (do
    let (l, i) ← list a[0]! 0 100000
    let (r, _) ← list a[7]! i 100000
    return (l, r)).run #[]
  let refl (l : Expr) := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``List [0]) (mkConst ``Value)) (mkApp (mkConst ``denList) l)
  return { pat := mkAppN s.getAppFn ((a.set! 0 l).set! 7 r), vars, keeps := #[], inst := s,
           pfs := #[refl a[0]!] ++ (a[1:5].toArray.map genCont.reflCont) ++ #[refl a[7]!, genCont.reflCont a[8]!] }

/-- The time of the parts of the search, for the log. -/
initialize timers : IO.Ref (Std.HashMap String (Nat × Nat)) ← IO.mkRef {}

def timed {α : Type} (nm : String) (x : TacticM α) : TacticM α := do
  let t0 ← IO.monoMsNow
  let r ← x
  let t := (← IO.monoMsNow) - t0
  timers.modify fun m => let (a, b) := m[nm]?.getD (0, 0); m.insert nm (a + t, b + 1)
  return r

mutual

/-- Proves the goal `goal`, `Later Γ n s`; whether nothing is left of it. `fuel` bounds the states on a path. -/
def solve (S : Solver) (cx : Cx) (goal : MVarId) (fuel : Nat) : TacticM Bool := goal.withContext do
  let fuel + 1 := fuel | throwError "engine: a path too long"
  let names ← S.named cx.roots.contains
  unless names.isEmpty do
    let mut g := goal
    for (p, pf) in names do g := (← (← g.assert `hname p pf).intro1P).2
    return ← solve S cx g fuel
  let t ← instantiateMVars (← goal.getType)
  let s := t.getArg! 2
  let facts ← S.facts
  let known : Met ← timed "memo" do
    for e in ((← S.memo.get)[memoKey s facts]?.getD #[]).reverse do
      match ← e.use t fun p => (cx.fewer? p : MetaM _) with
      | .no => pure ()
      | .failed =>
        -- (what a general state around left of it says nothing of it where a run may be let go of)
        unless S.free && (S.level == 0 && e.level > 0 || (← S.settled e.left)) do
          if S.free then S.report e.left
          return .failed
      | r => return r
    return .no
  match known with
  | .no => pure ()
  | .failed => S.hits.modify (· + 1); if let some W := ← watch.get then W.again; return false
  | .proof pf => S.hits.modify (· + 1); if let some W := ← watch.get then W.again; goal.assign pf; return true
  let level := engine.general.get (← getOptions)
  if level > 0 && !cx.heads.any (fun h => sameHead h.state s) then
    -- the shape: the state generalized, whatever its data and actions are
    let shape ← if level > 1 then pure s else timed "shape" do
      let p := (← general cx s false none none).pat.getAppArgs
      pure (mkAppN s.getAppFn ((p.set! 5 (mkConst ``Cell.empty)).set! 6 (mkConst ``Cell.empty)))
    let head := isHead s && cx.anyData
    let shape := mkAppN shape facts
    if level > 1 || head || (← S.seen.get).contains shape then
      -- integers written out are variables at the head of a loop and where there are many shapes
      let many := head || (← S.shapes.get)[shapeKey s]?.getD 0 ≥ 4
      if many then
        if let some r ← solveGeneral S cx goal s true fuel then return r
      if let some r ← solveGeneral S cx goal s false fuel then return r
    else
      S.seen.modify (·.insert shape)
      -- the `y` of a chain of `if (x >= 2^64) { x >>= 64; y <<= 32; }` is another number on each path: each shape is met once. The integers that were others
      -- on another path, and only these, are variables then (a cell stays the action list it is, a length the number an instruction asks for)
      let vals := valuesOf s
      let known := (← S.firsts.get)[shapeKey s]?
      let (vals₀, moved, n) := known.getD (vals, vals.map fun _ => false, 0)
      let moved := if vals.size != vals₀.size then moved else (Array.range vals.size).map fun i =>
        moved[i]! || vals[i]! != vals₀[i]! && vals[i]!.isAppOfArity ``SVal.int 1 && vals₀[i]!.isAppOfArity ``SVal.int 1 &&
          !(cx.fixed.contains vals[i]!) && !(vals[i]!.hasFVar && !anyFVar vals[i]! (!cx.roots.contains ·) && cx.stays vals[i]!)
      S.firsts.modify (·.insert (shapeKey s) (vals₀, moved, n + 1))
      let gave := 1000000
      -- (of the rule `Tx.Guarded` alone, whose ends ask of the data, the sender and the messages: elsewhere an invariant needs the integers at most places)
      if cx.terms && n ≥ 4 && n < gave && vals.size == vals₀.size && moved.any id then
        if let some r ← solveGeneral S cx goal s false fuel (g? := some (← generalInts s moved)) then return r
        -- (where an integer must be known this fails: once at a place, or each state would be searched twice, and each after it twice again)
        trc "  the integers must be known here"
        S.firsts.modify (·.insert (shapeKey s) (vals₀, moved, gave))
  solveState S cx goal #[] false fuel
termination_by (fuel, 0)

/-- The goal `goal`, `Later Γ n s`, by the theorem of the general state of `s`, which is searched if it was not: whether nothing
is left; `none`: the theorem fails. -/
def solveGeneral (S : Solver) (cx : Cx) (goal : MVarId) (s : Expr) (wide : Bool) (fuel : Nat) (g? : Option General := none) : TacticM (Option Bool) :=
    goal.withContext do
  let g ← timed "general" do
    if let some g := g? then return g
    general cx s wide (← S.keeps? cx (s.getArg! 5)) (← if cx.data?.isSome then actsMost? cx (s.getArg! 6) else pure none)
  -- (what is known of its variables tells two states apart too: the theorem of one asks for it)
  let key := mkAppN g.pat ((← S.facts) ++ g.keeps.map fun (k, q, _) => mkApp q (genVar k))
  let entries := (← S.gens.get)[key]?.getD #[]
  for e in entries do
    match e with
    | .failed => return none
    | .noRule left =>
      if ← S.settled left then continue
      S.hits.modify (· + 1)
      if let some W := ← watch.get then W.again
      if wide || S.stop matches .always || S.free && S.level < 2 then return none
      if S.free then S.report left
      return some false
    | .thm thm args =>
      if let some pf ← timed "use" do g.use cx s thm args then
        S.hits.modify (· + 1)
        if let some W := ← watch.get then W.again
        goal.assign pf
        return some true
  let entries := entries.filter (· matches .thm ..)
  if entries.size ≥ 4 then return none
  if entries.isEmpty && g?.isNone then S.shapes.modify fun m => m.insert (shapeKey s) (m[shapeKey s]?.getD 0 + 1)
  let (lctx, insts) ← timed "context" (smallCtx cx g.pat)
  let reports ← IO.mkRef (#[] : Array Left)
  let entry ← withLCtx lctx insts do
    withLocalDeclsDND (g.vars.map fun (nm, ty, _) => (nm, ty)) fun ys => do
      withLocalDeclsDND (g.keeps.map fun (k, q, _) => (if q == cx.acts || q.isAppOf ``ActsBy then `hacts else if cx.data?.any (·.1 == q) then `hdata else `hkeep, q.beta #[ys[k]!])) fun hs => do
        let p := g.pat.replaceFVars ((Array.range ys.size).map genVar) ys
        let goal' ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``Later) cx.Γ cx.n p)
        let cx := { cx with around := cx.heads.length }
        let S' := { S with reports, level := S.level + 1, stop := match S.stop with | .always => .always | _ => .failed }
        -- the data of which only the invariant is known, taken apart by it (at the head of a loop its turn does that)
        let gs ← if cx.anyData || !g.keeps.any (fun (_, q, _) => cx.data?.any (·.1 == q)) || isHead s then pure [goal'.mvarId!] else S.turn goal'.mvarId!
        let mut ok := true
        for g' in gs do
          let cx' ← if gs == [goal'.mvarId!] then pure cx else cx.at g'
          if ok then ok ← solveState S' cx' g' (if gs == [goal'.mvarId!] then ys else #[]) wide fuel
        if ok then
          let pf ← instantiateMVars goal'
          let pf ← if gs == [goal'.mvarId!] then pure pf else do
            let c ← Closure.mkValueTypeClosure (← instantiateMVars (← inferType goal')) pf true
            pure <| mkAppN (mkConst (← lemmaNow c.levelParams.toList c.type c.value) c.levelArgs.toList) c.exprArgs
          let args ← pf.getAppArgs.mapM fun x => do
            if let some k := ys.idxOf? x then return GenArg.val k
            if let some k := hs.idxOf? x then return GenArg.keep k
            if x == cx.n then return .steps
            unless x.isFVar do throwError "engine: an argument of a theorem"
            let type ← x.fvarId!.getType
            return if ← isProp type then .hyp x (type.abstract #[cx.n]) else .var x
          return GenEntry.thm pf.getAppFn args
        let left := once (← reports.get)
        return if left.all (·.noRule) then .noRule left else .failed
  S.gens.modify (·.insert key (if entry matches .thm .. then entries.push entry else #[entry]))
  match entry with
  | .thm thm args =>
    let some pf ← timed "use" do g.use cx s thm args | throwError "engine: the theorem of a general state"
    goal.assign pf
    return some true
  | .noRule left =>
    -- where a run may be let go of the state itself is tried, but not in many general states one in another (the way to the place would be gone over and over)
    if wide || S.stop matches .always || S.free && S.level < 2 then
      trc s!"  the general state is stopped{if wide then " (wide)" else ""}: {", ".intercalate (left.toList.map (·.key))}"
      return none
    S.report left
    return some false
  | .failed =>
    trc s!"  the general state fails{if wide then " (wide)" else ""}: {((← reports.get).find? (!·.noRule)).isSome}"
    return none
termination_by (fuel, 1)

/-- The goal `goal`, `Later Γ n s`, by the run from `s`, as a theorem of its own. `own`, `wide`: of a state generalized, as `loop?`
takes them. -/
def solveState (S : Solver) (cx : Cx) (goal : MVarId) (own : Array Expr) (wide : Bool) (fuel : Nat) : TacticM Bool := goal.withContext do
  let fuel + 1 := fuel | throwError "engine: a path too long"
  let t ← instantiateMVars (← goal.getType)
  let s := t.getArg! 2
  if ← timeOver then
    S.reports.modify (·.push { msg := m!"  path: {Check.stoppedByBudget}the time is over, at {← placeStr s}" })
    return false
  atPlace s!"{(← S.facts).size} facts" s
  let before := (← S.reports.get).size
  let (pf, leaves) ← timed "expand" ((expand cx s own wide).run #[])
  let ok ← solveAll S leaves.toList fuel
  let pf ← timed "proof" (instantiateMVars pf)
  if ok then
    let c ← timed "closure" (Closure.mkValueTypeClosure t pf true)
    let thm := mkConst (← timed "lemma" (lemmaNow c.levelParams.toList c.type c.value)) c.levelArgs.toList
    goal.assign (mkAppN thm c.exprArgs)
    if own.isEmpty then S.remember (memoKey s (← S.facts)) { body := t, type := c.type, args := c.exprArgs, thm := some thm }
  else
    goal.assign pf
    if own.isEmpty then S.remember (memoKey s (← S.facts)) { body := t, type := t, args := #[], thm := none, left := once (← S.reports.get)[before:].toArray, level := S.level }
  return ok
termination_by (fuel, 0)

/-- A turn of a loop: `g` is `Good Γ n s`. -/
def solveTurn (S : Solver) (cx : Cx) (g : MVarId) (fuel : Nat) : TacticM Bool := g.withContext do
  let fuel + 1 := fuel | throwError "engine: a path too long"
  let t ← instantiateMVars (← g.getType)
  let (pf, leaves) ← (segments' cx (t.getArg! 2) true).run #[]
  let ok ← solveAll S leaves.toList fuel
  g.assign (← instantiateMVars pf)
  return ok
termination_by (fuel, 0)

def solveAll (S : Solver) (l : List Leaf) (fuel : Nat) : TacticM Bool := do
  match l with
  | [] => return true
  | l :: ls =>
    if ← S.over then return false
    if let some W := ← watch.get then l.goal.withContext do W.state (← instantiateMVars (← l.goal.getType))
    let back ← match ← watch.get with | some W => W.save | none => pure (pure ())
    let ok ← match l.kind with
      | .later => do
        if S.eager then timed "told" (S.tell l.cx l.goal)
        let mctx ← getMCtx
        let before := (← S.reports.get).size
        -- a run let go of before, or for which there is no time: no look at it (the general states around give way as at any other place)
        let over ← timeOver
        let at' ← if S.free && (over || !S.known.isEmpty) then l.goal.withContext do placeStr ((← instantiateMVars (← l.goal.getType)).getArg! 2) else pure ""
        let skipped ← if S.free && (over || S.known.contains at') then
            S.letGo (if over then "the time is over" else "let go of in the search for the lists") l.cx l.goal
          else pure false
        if skipped then return ← solveAll S ls fuel
        -- (what the engine throws on the way is about a state after this one: of this run it is that it was not followed)
        -- (a function that calls itself is no loop: its path would go on until the stack of the search is full)
        let (long, cx') := tooLong l.cx ((← instantiateMVars (← l.goal.getType)).getArg! 2) (searchFuel - fuel)
        let ok ← if let some why := long then do
            let rs ← S.blocked why l.cx l.goal
            S.reports.modify (· ++ rs.map fun msg => { msg, noRule := true })
            pure rs.isEmpty
          else tryCatchRuntimeEx (solve S cx' l.goal fuel) fun e => do
          -- (too deep a term is one of this place too; the heartbeats are those of the whole)
          if e.isRuntime && !e.isMaxRecDepth then throw e
          trc s!"thrown at {← place.get}: {(← (e.toMessageData.toString : IO String)).take 20000}"
          let msg := m!"  path: {Check.stoppedNoRule}(the engine: {e.toMessageData}), at {← l.goal.withContext do place.get}"
          let key := s!"{← l.goal.withContext do placeStr ((← instantiateMVars (← l.goal.getType)).getArg! 2)}|thrown"
          let after ← getMCtx
          if S.free && S.level > 0 && (← S.hard.get).contains key then
            setMCtx mctx
            if ← S.letGo "an error of the engine" l.cx l.goal then return true
            setMCtx after
          S.report #[{ msg, noRule := true, key }]
          pure false
        if ok || S.level > 0 || !S.free then pure ok else
        -- what is not shown of this run may not be asked of it
        let whys := (← S.reports.get)[before:].toArray
        for w in whys do if w.key != "" then S.hard.modify (·.insert w.key)
        let why ← match whys[0]? with
          | some r => pure (((← r.msg.toString).trim.replace "path: " "").take 300)
          | none => pure "not shown"
        let after ← getMCtx
        setMCtx mctx
        if (← S.blocked why l.cx l.goal).isEmpty then
          S.reports.modify (·.extract 0 before)
          pure true
        else
          setMCtx after
          pure false
      | .turn => do
        let mut ok := true
        for g in ← S.turn l.goal do ok := (← solveTurn S (← l.cx.at g) g fuel) && ok
        pure ok
      | .blocked why => do
        let key := s!"{← l.goal.withContext do placeStr ((← instantiateMVars (← l.goal.getType)).getArg! 2)}|{why}"
        if S.free && S.level > 0 && !(← S.hard.get).contains key then
          S.report #[{ msg := m!"  path: {Check.stoppedNoRule}(the engine: {why}), at {(key.splitOn "|").head!}", noRule := true, key }]
          return (← solveAll S ls fuel) && false
        if S.level == 0 then S.hard.modify (·.insert key)
        let rs ← S.blocked why l.cx l.goal
        S.reports.modify (· ++ rs.map fun msg => { msg, noRule := true })
        pure rs.isEmpty
      | k => match ← timed "end" (S.finish (S.level > 0) k l.goal) with
        | none => pure true
        | some r => S.reports.modify (·.push { msg := r }); pure false
    back
    return (← solveAll S ls fuel) && ok
termination_by (fuel, l.length + 1)

end

end TvmLean.Engine
