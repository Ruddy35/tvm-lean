import TvmLean.Proofs.Check.Rules
import TvmLean.Proofs.Check.MapReport
import TvmLean.Proofs.Tx.Standard

/-!
# Checking the rules for any contract

The rules of TvmLean/Proofs/Tx/Standard.lean at the end of a path: `check_standard` writes one out for its literal lists of
places in the data (`standardRules`), then it is proved as any other (`proveRule`, TvmLean/Proofs/Check/Rules.lean).

`Probe` is the rule that holds of everything: at the end of a path it prints, for `contract-check --standard` to read, a
line `[probe] JSON` with what the path is (its conditions and actions in words, TvmLean/Proofs/Check/MapReport.lean) and
which rules hold of it with which places: the fields of the data it knows and those it keeps, the keys the message is
signed with, the counters it carries that grow, the addresses of the data the sender is, where its messages go. A place is
tried by proving the rule for it, so what the line says holds is true of its path; what it does not say was not tried or not
shown. The rules chosen from these lines are proved apart: nothing rests on the probe.
-/

namespace TvmLean.Check

open Lean Meta Elab Tactic
open TvmLean.Tx

deriving instance ToExpr for Tx.Part
deriving instance ToExpr for Tx.Place
deriving instance ToExpr for Tx.SigPlace
deriving instance ToExpr for Tx.Who

/-- The half of `CounterGuard` that the probe tries first: the message carries the counter. -/
def _root_.TvmLean.Tx.CounterSeen (s : Place) (w q : Nat) (e : Env) (old _new _actions : Cell) : Prop :=
  bitsToNat ((e.body.advanceBits q).readBits w) = s.num old

/-- The rules `check_standard` writes out. -/
def standardRules : Array Name := #[``Tx.ExternalSigned, ``Tx.CounterGuard, ``Tx.FieldKept, ``Tx.RestKept, ``Tx.DataKept,
  ``Tx.SendsBy, ``Tx.SendsTo, ``Tx.SendsBack, ``Tx.SendsWithin, ``Tx.CodeBy, ``Tx.Authorised, ``Tx.CounterSeen]

theorem natLenBits_le {n k : Nat} (h : n < 2 ^ k) : natLenBits n ≤ k := by
  unfold natLenBits
  split
  · exact Nat.zero_le _
  · rename_i h0
    exact (Nat.log2_lt (by simpa using h0)).2 h

theorem readBits_size_le (s : Slice) (n : Nat) : (s.readBits n).size ≤ n := by
  simp only [Slice.readBits, Array.size_extract]
  omega

theorem bitsToNat_readBits_lt (s : Slice) (n : Nat) : bitsToNat (s.readBits n) < 2 ^ n :=
  Nat.lt_of_lt_of_le (bitsToNat_lt_pow _) (Nat.pow_le_pow_right (by decide) (readBits_size_le s n))

/-- The length in bytes of an amount read by `LDGRAMS` fits its 4 bits when it is stored again. -/
theorem coinsLen_lt (s s2 : Slice) :
    (natLenBits (bitsToNat (s.readBits (bitsToNat (s2.readBits 4) * 8))) + 7) / 8 < 2 ^ 4 := by
  have h1 := bitsToNat_readBits_lt s2 4
  have h2 := natLenBits_le (bitsToNat_readBits_lt s (bitsToNat (s2.readBits 4) * 8))
  omega

/-- A bound `x < m` of the context with `m ≤ 2 ^ n`, both literals: the proof of `x < 2 ^ n`. -/
def boundOf? (x : Expr) (n : Nat) : MetaM (Option Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``LT.lt 4 && ty.getArg! 2 == x do continue
    let some m := (ty.getArg! 3).nat? | continue
    unless m ≤ 2 ^ n do continue
    let goal ← mkAppM ``LT.lt #[x, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit n]]
    let le ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit m, mkNatLit (2 ^ n)])
    let lt ← mkAppM ``Nat.lt_of_lt_of_le #[d.toExpr, le]
    return some (← mkExpectedTypeHint lt goal)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    -- `¬m ≤ x`, as a failed check of the code leaves it
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Not 1 && ty.appArg!.isAppOfArity ``LE.le 4 && ty.appArg!.getArg! 3 == x do continue
    let some m := (ty.appArg!.getArg! 2).nat? | continue
    unless m ≤ 2 ^ n do continue
    let goal ← mkAppM ``LT.lt #[x, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit n]]
    let le ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit m, mkNatLit (2 ^ n)])
    let lt ← mkAppM ``Nat.lt_of_lt_of_le #[← mkAppM ``Nat.lt_of_not_le #[d.toExpr], le]
    return some (← mkExpectedTypeHint lt goal)
  -- the length of an amount read from bits
  if n == 4 && x.isAppOfArity ``HDiv.hDiv 6 then
    if let some y := x.find? fun y => y.isAppOfArity ``natLenBits 1 && y.appArg!.isAppOfArity ``bitsToNat 1 then
      let r := y.appArg!.appArg!
      if r.isAppOfArity ``Slice.readBits 2 then
        if let some r2 := (r.getArg! 1).find? (·.isAppOfArity ``Slice.readBits 2) then
          let pf ← mkAppM ``coinsLen_lt #[r.getArg! 0, r2.getArg! 0]
          let goal ← mkAppM ``LT.lt #[x, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit n]]
          if ← withReducible (isDefEq (← inferType pf) goal) then return some pf
  return none

/-- The number a field of the data holds, read: `bitsToNat (natToBits x n)` is `x` when the path knows `x` fits. -/
simproc fieldNumber (bitsToNat (natToBits _ _)) := fun e => do
  let x := e.appArg!.appFn!.appArg!
  let some n := e.appArg!.appArg!.nat? | return .continue
  let some h ← boundOf? x n | return .continue
  return .done { expr := x, proof? := some (← mkAppM ``bitsToNat_natToBits_of_lt #[h]) }

/-- A rule of `standardRules` written out: the places one by one, what is at them in the data the run knows. -/
macro "check_standard" : tactic => `(tactic| simp only [Tx.ExternalSigned, Tx.CounterGuard, Tx.CounterSeen, Tx.FieldKept, Tx.RestKept,
  Tx.DataKept, Tx.SendsBy, Tx.SendsTo, Tx.SendsBack, Tx.SendsWithin, Tx.CodeBy, Tx.Authorised, Tx.Who.Is,
  Tx.initCell, Tx.SigPlace.cell, Tx.SigPlace.bits, Tx.Place.num, Tx.Place.get, Tx.Place.amount, Tx.Place.Same, Tx.endOf, Tx.Part.size, Tx.Env.sender,
  List.mem_cons, List.not_mem_nil, or_false, false_or, exists_eq_left, exists_eq_or_imp, forall_eq_or_imp, forall_eq,
  exists_eq_left, false_and, and_false, exists_false, not_false_eq_true, not_or, and_imp, Nat.zero_add, Nat.add_zero,
  Nat.reduceAdd, reduceCtorEq, true_and, and_true, or_true, true_or, fieldNumber, check_close])

/-- What is left of a slice, stored in an empty builder. -/
@[check_close] theorem mkOrdinary_toCellRemaining (s : Slice) :
    Cell.mkOrdinary s.toCellRemaining.bits s.toCellRemaining.refs = s.toCellRemaining := rfl

/-- The amount `STGRAMS` stored, read as `Place.amount` does. -/
@[check_close] theorem amount_stored (x : Nat) :
    bitsToNat (natToBits x ((natLenBits x + 7) / 8 * 8)) = x := bits_coins x

/-- An action list of messages and reserves installs no code. -/
theorem _root_.TvmLean.Tx.codeBy_of_safe {who : List Who} {e : Env} {old new acts : Cell} (h : SafeActs acts) :
    CodeBy who e old new acts := fun ⟨c, hc⟩ => (h.noSetCode c hc).elim

theorem _root_.TvmLean.Tx.codeBy_of_authorised {who : List Who} {e : Env} {old new acts : Cell}
    (h : Authorised who e old) : CodeBy who e old new acts := fun _ => h

/-- The rule that holds of everything, for the probe. -/
def _root_.TvmLean.Tx.Probe (_e : Env) (_old _new _actions : Cell) : Prop := True

/-- A field of the data as a path knows it. -/
structure KnownField where
  place : Tx.Place
  /-- its bits as the run knows them -/
  term : Expr
  /-- `num`, `int`, `addr`, `none` (no address), `coins`, `bits`, or the bits of a literal -/
  kind : String

/-- The parts of a concatenation, in order. -/
def flatParts (e : Expr) : (fuel : Nat := 256) → Array Expr
  | 0 => #[e]
  | n + 1 =>
    if e.isAppOfArity ``HAppend.hAppend 6 then flatParts (e.getArg! 4) n ++ flatParts (e.getArg! 5) n else #[e]

/-- The fields of the data the run knows, `c.bits = f₁ ++ (f₂ ++ ...)`, up to the first whose width is not known: an
address by its bits or by their three parts, an amount by its length and its bytes. -/
def knownFields (c : Expr) : MetaM (Array KnownField) := do
  let some (bits, _) ← partsOf? c false | return #[]
  let ps := flatParts bits
  let mut out : Array KnownField := #[]
  let mut before : Array Tx.Part := #[]
  let mut i := 0
  for _ in [0:ps.size] do
    let some f := ps[i]? | break
    let width (j : Nat) : MetaM Lin := do
      match ps[j]? with
      | some g => linOf (← sizeOf g).1
      | none => return { const := 0 }
    let n ← width i
    unless n.terms.isEmpty do break
    let mut used := 1
    let mut term := f
    let mut part : Tx.Part := .bits n.const
    let mut kind := if f.isAppOfArity ``natToBits 2 then "num" else if f.isAppOfArity ``twosBits 2 then "int" else "bits"
    let lit := Report.bitsLit? f
    if f.isAppOfArity ``Layout.Addr.bits 1 then
      kind := "addr"
    else if lit == some [true, false, false] && (← width (i + 1)).beq { const := 8 } && (← width (i + 2)).beq { const := 256 } then
      part := .bits 267; kind := "addr"; used := 3
      term := ← mkAppM ``HAppend.hAppend #[ps[i + 1]!, ps[i + 2]!]
    else if lit == some [false, false] then
      part := .optAddr; kind := "none"
    else if f.isAppOfArity ``natToBits 2 && n.const == 4 then
      let x := f.getArg! 0
      if (← width (i + 1)).beq ((← linOf x).scale 8) then
        part := .coins; kind := "coins"; used := 2
      -- an amount read whole, its bytes not told apart from what follows
      else if (← getLCtx).any fun d => !d.isImplementationDetail && (d.type.find? fun y =>
          y.isAppOfArity ``HMul.hMul 6 && ((y.getArg! 4 == x && (y.getArg! 5).nat? == some 8) ||
            (y.getArg! 5 == x && (y.getArg! 4).nat? == some 8))).isSome then
        part := .coins; kind := "coins"; used := ps.size
    else if let some bs := lit then kind := String.mk (bs.map fun b => if b then '1' else '0')
    out := out.push { place := { after := before.toList, part }, kind, term }
    before := before.push part
    i := i + used
  return out

/-- Closes a part of a rule at once or not at all: the same on both sides, a fact of the path. -/
def closeQuick : (fuel : Nat) → MVarId → TacticM Bool
  | 0, _ => return false
  | fuel + 1, g => g.withContext do
    let ty ← whnfR (← instantiateMVars (← g.getType))
    if ty.isConstOf ``True then return true
    if ty.isAppOfArity ``And 2 then
      for p in #[ty.getArg! 0, ty.getArg! 1] do
        unless ← closeQuick fuel (← mkFreshExprSyntheticOpaqueMVar p).mvarId! do return false
      return true
    if ty.isAppOfArity ``Or 2 then
      for p in #[ty.getArg! 0, ty.getArg! 1] do
        if ← closeQuick fuel (← mkFreshExprSyntheticOpaqueMVar p).mvarId! then return true
      return false
    for c in #[← `(tactic| with_reducible rfl), ← `(tactic| with_reducible assumption),
        ← `(tactic| (symm; with_reducible assumption))] do
      if ← closeChecked g c 20000 then return true
    return false

/-- Closes an equation of numbers by one of the conditions of the path that speak of a variable of `a` and of `b`, each
written as the rules write slices first. -/
def closeByLinked (g : MVarId) (a b : Expr) : TacticM Bool := g.withContext do
  let vs := (collectFVars {} a).fvarIds
  let bs := (collectFVars {} b).fvarIds.filter fun f => !vs.contains f
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Eq 3 && vs.any ty.containsFVar && ((ty.find? (· == b)).isSome || bs.any ty.containsFVar) do continue
    let (h, g') ← (← g.assert `hlinked ty d.toExpr).intro1P
    let id := mkIdent (← g'.withContext h.getUserName)
    let c ← `(tactic| (
      try simp only [Slice.advanceBits, Nat.add_assoc, Nat.reduceAdd, Int.natCast_inj, Int.ofNat_inj, beq_iff_eq] at $id:ident ⊢
      first | exact $id | exact Eq.symm $id))
    if ← closeChecked g' c 100000 then return true
  return false

/-- `CounterSeen` for the field `a` of the data and the bits `b` of the message. -/
def closeCounter (a b : Expr) (g : MVarId) : TacticM Bool := do
  if ← closeQuick 8 g then return true
  closeByLinked g a b

/-- Whether the rule `R e old new actions` (`R` an expression) is shown at the end of the path `g`; with `quick` only if it
is by `closeQuick`: most tries fail, and the closers of `proveRule` take long to. -/
def tryRule (g : MVarId) (R : Expr) (args : Array Syntax) (e old new actions : Expr) (quick : Bool := false)
    (closer? : Option (MVarId → TacticM Bool) := none) : TacticM Bool := g.withContext do
  let s ← saveState
  let t0 ← IO.monoMsNow
  let m ← mkFreshExprSyntheticOpaqueMVar (mkAppN R #[e, old, new, actions]).headBeta
  let close (g : MVarId) : TacticM Bool := do
    if let some c := closer? then c g else if quick then closeQuick 8 g else return (← proveRule args #[] 32 g).isEmpty
  let ok ← try
      match ← tryTac m.mvarId! (← `(tactic| check_rule_prep [])) 200000 with
      | some gs => gs.allM close
      | none => close m.mvarId!
    catch _ => pure false
  s.restore
  progressLine s!"  tried {((toString (← ppExpr R)).take 90).replace "\n" " "}: {ok} in {(← IO.monoMsNow) - t0} ms"
  return ok

/-- Whether a condition of the path speaks of a variable of `a` and of a term that satisfies `b`. -/
def linked (a : Expr) (b : Expr → Bool) : MetaM Bool := do
  let vs := (collectFVars {} a).fvarIds
  if vs.isEmpty then return false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ← isProp ty do continue
    if vs.any ty.containsFVar && (ty.find? b).isSome then return true
  return false

/-- Whether the action list `c5` has a message by its form: `some false` if it has none, `none` if it is not all known. -/
def hasSend? (c5 : Expr) : (fuel : Nat := 300) → MetaM (Option Bool)
  | 0 => return none
  | fuel + 1 => do
    let c5 ← whnfR (← projTerm c5)
    if c5.isConstOf ``Cell.empty then return some false
    if c5.isAppOfArity ``TvmLean.OutAction.sendMsg 3 then return some true
    if c5.isAppOfArity ``TvmLean.OutAction.reserve 3 then return ← hasSend? (c5.getArg! 2) fuel
    if c5.isAppOfArity ``TvmLean.OutAction.reserveExtra 4 then return ← hasSend? (c5.getArg! 2) fuel
    if c5.isAppOfArity ``TvmLean.OutAction.setCode 2 then return ← hasSend? (c5.getArg! 0) fuel
    return none

/-- What the path knows of the bits of the message's body: `(q, w, term)`, `w` bits from the bit `q`: the fields of the
layout the run found (`body = ⟨cell, position, _⟩`, `cell.bits = ... ++ field ++ ...`), or the reads of `body` and of slices
moved forward from it among the conditions. -/
def bodyReads (body : Expr) : MetaM (Array (Nat × Nat × Expr)) := do
  let base ← linOf (← projTerm (mkApp (mkConst ``Slice.bitPos) body))
  let mut out : Array (Nat × Nat × Expr) := #[]
  if body.isAppOfArity ``Slice.mk 3 then
    if let some (bits, _) ← partsOf? (body.getArg! 0) false then
      let mut p : Lin := {}
      for f in flatParts bits do
        let n ← linOf (← sizeOf f).1
        if let some d := p.sub? base then
          unless d.terms.isEmpty && n.terms.isEmpty do break
          out := out.push (d.const, n.const, f)
        p := p.add n
  let reads ← IO.mkRef out
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    ty.forEach fun x => do
      unless x.isAppOfArity ``Slice.readBits 2 && !x.hasLooseBVars do return
      let some w := (x.getArg! 1).nat? | return
      let s := x.getArg! 0
      let q? ← if s == body then pure (some 0) else if s.isAppOfArity ``Slice.mk 3 then do
          match (← linOf (s.getArg! 1)).sub? base with
          | some d => pure (if d.terms.isEmpty then some d.const else none)
          | none => pure none
        else pure none
      if let some q := q? then
        reads.modify fun a => if a.any fun (q', w', _) => q' == q && w' == w then a else a.push (q, w, x)
  reads.get

/-- A hypothesis that says nothing of the path: what the header and the parameters are, the action list. -/
def isPlumbing (ty : Expr) : MetaM Bool := do
  if [``Env.Params, ``Env.WF, ``SafeActs, ``Acts].any ty.isAppOf ||
      (ty.getAppFn.constName?.any fun n => ["IntHeader", "ExtHeader"].contains n.getString!) then return true
  if let some (_, a, b) := ty.eq? then
    if b.isAppOf ``Env.mk || a.isAppOf ``Env.mk then return true
  let lctx ← getLCtx
  return (collectFVars {} ty).fvarIds.any fun f => (lctx.find? f).any fun d => d.userName.eraseMacroScopes == `fuel

/-- The path as `tools/contract-map` reads one (`Report.pathJson`, TvmLean/Proofs/Check/MapReport.lean): its conditions, the
layouts of its cells, the data and the actions it leaves, as trees. -/
def pathTree (id : String) (body old new actions : Expr) : MetaM Json := do
  let mut inputs : Array Expr := #[]
  let mut xs : Array Expr := #[]
  let mut tys : Array Expr := #[]
  let mut c0 : Report.Ctx := {}
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ← isProp ty then
      unless (← isNoise ty) || (← isPlumbing ty) do tys := tys.push ty
      continue
    let n := d.userName.eraseMacroScopes
    if let some (_, j) := Report.envNames.find? (·.1 == n) then
      c0 := { c0 with names := c0.names.insert d.toExpr j }
      inputs := inputs.push d.toExpr
    else if n == `body || n == `msg then inputs := inputs.push d.toExpr
    else xs := xs.push d.toExpr
  let cell := mkConst ``Cell
  -- the data and the body as inputs, each given by an equation
  withLocalDeclsDND #[(`data, mkApp (mkConst ``Option [.zero]) cell), (`body, mkConst ``Slice)] fun ds => do
    let isBody ← mkEq ds[1]! body
    let given := #[← mkEq ds[0]! (← mkAppM ``Option.some #[old])] ++ (if body.isFVar then #[] else #[isBody])
    let inputs := inputs ++ (if body.isFVar then #[ds[0]!] else ds)
    let v ← Report.viewPath inputs xs (given ++ tys) (← mkAppM ``Prod.mk #[new, actions]) c0
    let mut c := v.ctx
    let mut trail : Array Json := #[]
    for ty? in v.conds do
      let some ty := ty? | continue
      if let some (_, a, b) := ty.eq? then
        if let some (x, t) := (Report.defines? c 8 a b).orElse fun _ => Report.defines? c 8 b a then
          c := { c with names := c.names.insert x (Report.nameParams 200 (← Report.term c 64 t)) }
          continue
      trail := trail.push (Json.mkObj [("cond", ← Report.cond c 64 ty), ("raw", toJson (← Report.plain ty 400))])
    for (f, e) in c.written do
      c := { c with same := c.same.push (Report.arr "=" #[f, ← Report.term { c with addrs := #[] } 64 e]) }
    trail := (c.same.map fun s => Json.mkObj [("cond", s), ("raw", toJson "the layouts of the cells")]) ++ trail
    let (new, actions) := if v.body.isAppOfArity ``Prod.mk 4 then (v.body.getArg! 2, v.body.getArg! 3) else (new, actions)
    let outcome := Json.mkObj [("exit", Report.arr "n" #[toJson (0 : Nat)]), ("data", ← Report.cellTree c 64 new),
      ("actions", Json.arr (← Report.actions c 300 actions))]
    return Report.nameParams 200 <| Json.mkObj [("constructor", toJson id), ("kind", toJson "commit"),
      ("pos", toJson ""), ("trail", Json.arr trail), ("layouts", Json.arr v.layouts), ("outcome", outcome)]

def placeJson (s : Tx.Place) : Json :=
  let part : Tx.Part → Json
    | .bits n => toJson n
    | .coins => "coins"
    | .optAddr => "optAddr"
  Json.mkObj [("after", Json.arr (s.after.map part).toArray), ("part", part s.part)]

def sigJson : Tx.SigPlace → Json
  | .after q => Json.arr #["after", toJson q]
  | .ref q i => Json.arr #["ref", toJson q, toJson i]
  | .last => Json.arr #["last"]

/-- The probe at the end of the path `g`, whose goal is `Probe e old new actions`. -/
def probe (g : MVarId) (args : Array Syntax) : TacticM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let e := ty.getArg! 0
  let old := ty.getArg! 1
  let new := ty.getArg! 2
  let actions := ty.getArg! 3
  let kind ← whnf (← envReduce (← mkAppM ``Env.kind #[e]))
  let body ← envReduce (← mkAppM ``Env.body #[e])
  let fields ← knownFields old
  let noOne := toExpr ([] : List Tx.Who)
  let holds (R : Expr) : TacticM Bool := tryRule g R args e old new actions
  let quick (R : Expr) : TacticM Bool := tryRule g R args e old new actions true
  let auth (who : Tx.Who) : MetaM Expr := do
    let sub := mkApp (mkConst ``Tx.Authorised) (toExpr [who])
    withLocalDeclsD #[(`e, fun _ => pure (mkConst ``Tx.Env)), (`old, fun _ => pure (mkConst ``Cell)),
      (`new, fun _ => pure (mkConst ``Cell)), (`acts, fun _ => pure (mkConst ``Cell))] fun xs =>
      mkLambdaFVars xs (mkApp2 sub xs[0]! xs[1]!)
  let mut o : List (String × Json) := [("kind", toJson (kind.constName?.getD .anonymous |>.getString!))]
  o := o ++ [("fields", Json.arr (fields.map fun f => Json.mkObj [("place", placeJson f.place), ("kind", toJson f.kind)]))]
  -- the data: kept, or which fields of it
  let kept ← quick (mkApp (mkConst ``Tx.DataKept) noOne)
  o := o ++ [("dataKept", toJson kept)]
  let mut keptFields : Array Tx.Place := #[]
  unless kept do
    let mut ks : Array Json := #[]
    for f in fields do
      if ← quick (mkApp2 (mkConst ``Tx.FieldKept) (toExpr f.place) noOne) then
        ks := ks.push (placeJson f.place)
        keptFields := keptFields.push f.place
    let all := match fields.back? with
      | some f => f.place.after ++ [f.place.part]
      | none => []
    let rest ← quick (mkApp2 (mkConst ``Tx.RestKept) (toExpr all) noOne)
    o := o ++ [("kept", Json.arr ks), ("restKept", toJson rest)]
  -- who sent the message
  if kind.isConstOf ``MsgKind.internal then
    let src ← envReduce (← mkAppM ``Env.sender #[e])
    let mut from' : Array Json := #[]
    for f in fields do
      unless f.kind == "addr" do continue
      unless src.hasFVar && (src == f.term || (← linked f.term fun x => x == src)) do continue
      if ← holds (← auth (.sender f.place)) then from' := from'.push (placeJson f.place)
    o := o ++ [("from", Json.arr from')]
    -- a contract of a code of the data: the sender compared with the hash of a cell built there
    if ← linked src fun x => x.isAppOf ``cellHash then
      let mut sibs : Array Json := #[]
      let n ← match ← partsOf? old true with
        | some (r, _) => pure ((← linOf (← sizeOf r).1).const)
        | none => pure 0
      for i in [0:min n 4] do
        if ← holds (← auth (.sibling i)) then sibs := sibs.push (toJson i)
      o := o ++ [("siblings", Json.arr sibs)]
  if kind.isConstOf ``MsgKind.external || kind.isConstOf ``MsgKind.internal then
    let reads ← bodyReads body
    let signed := (← getLCtx).any fun d => !d.isImplementationDetail && (d.type.find? (·.isAppOf ``chkSignU)).isSome
    if signed then
      let mut places : Array Tx.SigPlace := #[]
      for (q, w, _) in reads do
        if w == 512 then places := places ++ #[.after q, .ref q 0]
      places := places.push .last
      let mut sigs : Array Json := #[]
      for f in fields do
        unless f.place.part == .bits 256 do continue
        unless ← linked f.term (·.isAppOf ``chkSignU) do continue
        for s in places do
          if ← holds (← auth (.signer f.place s)) then
            sigs := sigs.push (Json.mkObj [("key", placeJson f.place), ("sig", sigJson s)])
            break
      o := o ++ [("signature", toJson true), ("sigs", Json.arr sigs)]
    if kind.isConstOf ``MsgKind.external then
      let mut counters : Array Json := #[]
      for f in fields do
        let .bits w := f.place.part | continue
        if w > 64 || w < 8 || keptFields.contains f.place then continue
        for (q, w', x) in reads do
          if w' != w then continue
          let vs := (collectFVars {} x).fvarIds
          unless x == f.term || (← linked f.term fun y => y == x || y.isFVar && vs.contains y.fvarId!) do continue
          let seen := mkApp3 (mkConst ``Tx.CounterSeen) (toExpr f.place) (toExpr w) (toExpr q)
          unless ← tryRule g seen args e old new actions (closer? := some (closeCounter f.term x)) do continue
          if ← holds (mkApp3 (mkConst ``Tx.CounterGuard) (toExpr f.place) (toExpr w) (toExpr q)) then
            counters := counters.push (Json.mkObj [("place", placeJson f.place), ("w", toJson w), ("q", toJson q)])
      o := o ++ [("counters", Json.arr counters)]
  -- what it sends
  let quiet ← if (← hasSend? actions) == some false then holds (mkApp (mkConst ``Tx.SendsBy) noOne) else pure false
  o := o ++ [("quiet", toJson quiet)]
  unless quiet do
    let addrs := fields.filter fun f => f.kind == "addr"
    let mut to' : Array Json := #[]
    let known := (← hasSend? actions).isSome
    let toKnown ← if known && !addrs.isEmpty then holds (mkApp (mkConst ``Tx.SendsTo) (toExpr (addrs.map (·.place)).toList)) else pure false
    if toKnown then
      for f in addrs do
        if ← holds (mkApp (mkConst ``Tx.SendsTo) (toExpr [f.place])) then to' := to'.push (placeJson f.place)
      if to'.isEmpty then to' := addrs.map fun f => placeJson f.place
    let back ← if known && kind.isConstOf ``MsgKind.internal then holds (mkApp (mkConst ``Tx.SendsBack) noOne) else pure false
    let within ← if known then holds (mkApp (mkConst ``Tx.SendsWithin) noOne) else pure false
    o := o ++ [("to", Json.arr to'), ("back", toJson back), ("within", toJson within)]
  o := o ++ [("codeKept", toJson (← holds (mkApp (mkConst ``Tx.CodeBy) noOne)))]
  -- the path itself
  let tree ← try pathTree "" body old new actions catch ex => pure (Json.mkObj [("error", toJson (← ex.toMessageData.toString))])
  o := o ++ [("path", tree)]
  let line := s!"[probe] {(Json.mkObj o).compress}"
  progressLine line
  logInfo line

@[tactic checkRulePrep] def evalCheckStandardPrep : Tactic := fun stx => do
  let args := stx[2].getArgs
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).headBeta
  if ty.isAppOfArity ``Tx.Probe 4 then
    probe (← g.replaceTargetDefEq ty) args
    g.assign (mkConst ``True.intro)
    replaceMainGoal []
    return
  -- a rule of `standardRules`, or a name given to one, written out first
  let known (ty : Expr) : Bool := match ty.getAppFn.constName? with
    | some n => standardRules.contains n
    | none => false
  let ty ← if known ty then pure ty else match ← unfoldDefinition? ty with
    | some ty' => pure ty'.headBeta
    | none => throwUnsupportedSyntax
  unless known ty do throwUnsupportedSyntax
  -- no code installed: by the form of the action list, else whoever may
  if ty.isAppOfArity ``Tx.CodeBy 5 then
    let acts ← whnfR (← projTerm (ty.getArg! 4))
    let g ← g.replaceTargetDefEq (mkAppN ty.getAppFn (ty.getAppArgs.set! 4 acts))
    if let some [] ← tryTac g (← `(tactic| (refine Tx.codeBy_of_safe ?_; safe_acts_close))) then
      replaceMainGoal []
      return
    let [g'] ← g.apply (mkConst ``Tx.codeBy_of_authorised) | throwUnsupportedSyntax
    replaceMainGoal [g']
    evalTactic (← `(tactic| check_standard))
    return
  replaceMainGoal [← g.replaceTargetDefEq ty]
  evalTactic (← `(tactic| check_standard))

end TvmLean.Check
