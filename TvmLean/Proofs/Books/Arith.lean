import TvmLean.Proofs.Books.Search
import TvmLean.Proofs.Books.Facts
import TvmLean.Proofs.Engine.Run
import TvmLean.Proofs.Engine.Search

/-!
# Inequalities with products and rounded divisions: `books_arith`

Closes a goal `a ≤ b`, `a < b`, `a = b`, `False` over `Int` or `Nat`, or "this amount fits in `VarUInteger 16`", from the comparisons among the
hypotheses. What a rounded division gives is an integer known by its product with the divisor, a natural number one that is not negative; a
minimum (`if a ≤ b then a else b`) is taken by its two cases. The certificate comes from TvmLean/Proofs/Books/Search.lean and is checked by the
kernel (`Poly.refuted`).
-/

namespace TvmLean.Books

open Lean Meta Elab Tactic Poly

/-- A line for the file `BOOKS_LOG`, if the environment names one: what was tried, for who looks for the cause of a failure. -/
def note (m : MetaM MessageData) : MetaM Unit := do
  let some f ← IO.getEnv "BOOKS_LOG" | return
  let text ← (← addMessageContext (← m)).toString
  let h ← IO.FS.Handle.mk f .append
  h.putStrLn text

namespace Arith

/-- A sum of natural numbers in one form: the terms in order, the constant last. -/
structure Sum where
  terms : Array (Expr × Nat) := #[]
  const : Nat := 0
  deriving Inhabited

def Sum.add (a b : Sum) (k : Nat := 1) : Sum := Id.run do
  let mut r := a
  for (e, c) in b.terms do
    match r.terms.findIdx? (·.1 == e) with
    | some i => r := { r with terms := r.terms.modify i fun (e, d) => (e, d + k * c) }
    | none => r := { r with terms := r.terms.push (e, k * c) }
  return { r with const := r.const + k * b.const }

def Sum.expr (s : Sum) : Expr :=
  let l := s.terms.qsort fun a b => a.1.hash < b.1.hash
  l.foldl (fun e (t, c) => mkApp3 (.const `sum []) e t (mkRawNatLit c)) (mkRawNatLit s.const)

mutual
/-- `n` as a sum, the places of the reads in it in one form. For comparison only. -/
partial def sumOf (n : Expr) : (fuel : Nat := 200) → Sum
  | 0 => { terms := #[(n, 1)] }
  | fuel + 1 =>
    if let some k := n.nat? then { const := k } else
    match n.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => (sumOf a fuel).add (sumOf b fuel)
    | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      if let some k := b.nat? then ({} : Sum).add (sumOf a fuel) k
      else if let some k := a.nat? then ({} : Sum).add (sumOf b fuel) k
      else { terms := #[(n, 1)] }
    | (``Slice.bitPos, #[s]) => match s.getAppFnArgs with
      | (``Slice.mk, #[_, p, _]) => sumOf p fuel
      | (``Slice.ofCell, _) => {}
      | _ => { terms := #[(n, 1)] }
    | (``Engine.gramsLen, #[c, q, _]) => { terms := #[(readKey c (sumOf q fuel) { const := 4 } fuel, 1)] }
    | _ => { terms := #[(natKey n fuel, 1)] }
/-- The number read at a place, by the cell, the place and the width. -/
partial def readKey (c : Expr) (p n : Sum) : (fuel : Nat) → Expr
  | 0 => c
  | fuel + 1 => mkApp3 (.const `read []) (cellKey c fuel) p.expr n.expr
partial def cellKey (c : Expr) : (fuel : Nat) → Expr
  | 0 => c
  | fuel + 1 => match c.getAppFnArgs with
    | (``Slice.cell, #[s]) => match s.getAppFnArgs with
      | (``Slice.mk, #[c, _, _]) => cellKey c fuel
      | (``Slice.ofCell, #[c]) => cellKey c fuel
      | _ => c
    | _ => c
partial def natKey (n : Expr) : (fuel : Nat) → Expr
  | 0 => n
  | fuel + 1 => match n.getAppFnArgs with
    | (``bitsToNat, #[b]) => match b.getAppFnArgs with
      | (``Slice.readBits, #[s, k]) => match s.getAppFnArgs with
        | (``Slice.mk, #[c, p, _]) => readKey c (sumOf p fuel) (sumOf k fuel) fuel
        | (``Slice.ofCell, #[c]) => readKey c {} (sumOf k fuel) fuel
        | _ => readKey (mkApp (mkConst ``Slice.cell) s) { terms := #[(mkApp (mkConst ``Slice.bitPos) s, 1)] } (sumOf k fuel) fuel
      | _ => n
    | _ => n
end

/-- What stands for an atom when two are compared. -/
def keyOf (e : Expr) : Expr := match e.getAppFnArgs with
  | (``Int.ofNat, #[n]) => mkApp (mkConst ``Int.ofNat) (natKey n 200)
  | _ => e

structure St where
  atoms : Array Expr := #[]
  keys : Array Expr := #[]
  /-- the quotients of divisions among the atoms: the atom, `x`, `y`, the mode -/
  divs : Array (Nat × Expr × Expr × Expr) := #[]

abbrev M := StateRefT St MetaM

def intTy : Expr := mkConst ``Int

def atomOf (e : Expr) : M Nat := do
  let s ← get
  if let some i := s.atoms.findIdx? (· == e) then return i
  let k := keyOf e
  if let some i := s.keys.findIdx? (· == k) then
    if let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) s.atoms[i]! e then return i
  set { s with atoms := s.atoms.push e, keys := s.keys.push k }
  return s.atoms.size

/-- `(divModRound x y r).1` in either way of writing it. -/
def quotient? (e : Expr) : Option (Expr × Expr × Expr) := do
  let p ← match e with
    | .proj ``Prod 0 p => some p
    | _ => match e.getAppFnArgs with | (``Prod.fst, #[_, _, p]) => some p | _ => none
  let (``divModRound, #[x, y, r]) := p.getAppFnArgs | none
  return (x, y, r)

def isInt (t : Expr) : Bool := t.isConstOf ``Int
def isNat (t : Expr) : Bool := t.isConstOf ``Nat

mutual
def reify (e : Expr) : (fuel : Nat := 400) → M E
  | 0 => return .atom (← atomOf e)
  | fuel + 1 => do
    let e := e.consumeMData
    match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Int.add, #[a, b]) => return .add (← reify a fuel) (← reify b fuel)
    | (``HSub.hSub, #[_, _, _, _, a, b]) | (``Int.sub, #[a, b]) => return .sub (← reify a fuel) (← reify b fuel)
    | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Int.mul, #[a, b]) => return .mul (← reify a fuel) (← reify b fuel)
    | (``Neg.neg, #[_, _, a]) | (``Int.neg, #[a]) => return .neg (← reify a fuel)
    | (``Nat.cast, #[_, _, n]) | (``Int.ofNat, #[n]) | (``IntCast.intCast, #[_, _, n]) => reifyNat n fuel
    | (``Int.negSucc, #[n]) => match n.nat? <|> n.rawNatLit? with
      | some k => return .num (.negSucc k)
      | none => return .atom (← atomOf e)
    | (``OfNat.ofNat, #[_, n, _]) => match n.nat? <|> n.rawNatLit? with
      | some k => return .num k
      | none => return .atom (← atomOf e)
    | (``HPow.hPow, #[_, _, _, _, a, b]) => match e.int?, a.int?, b.nat? with
      | _, some a, some b => return .num (a ^ b)
      | _, _, _ => return .atom (← atomOf e)
    | _ =>
      if let some (x, y, r) := quotient? e then
        discard <| reify x fuel
        discard <| reify y fuel
        let i ← atomOf e
        unless (← get).divs.any (·.1 == i) do modify fun s => { s with divs := s.divs.push (i, x, y, r) }
        return .atom i
      return .atom (← atomOf e)
/-- The term of `Int.ofNat n`. -/
def reifyNat (n : Expr) : (fuel : Nat) → M E
  | 0 => return .atom (← atomOf (mkApp (mkConst ``Int.ofNat) n))
  | fuel + 1 => do
    let n := n.consumeMData
    if let some k := n.nat? <|> n.rawNatLit? then return .num k
    match n.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Nat.add, #[a, b]) => return .add (← reifyNat a fuel) (← reifyNat b fuel)
    | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Nat.mul, #[a, b]) => return .mul (← reifyNat a fuel) (← reifyNat b fuel)
    | (``HPow.hPow, #[_, _, _, _, a, b]) => match a.nat?, b.nat? with
      | some a, some b => return .num ((a ^ b : Nat) : Int)
      | _, _ => return .atom (← atomOf (mkApp (mkConst ``Int.ofNat) n))
    | _ => return .atom (← atomOf (mkApp (mkConst ``Int.ofNat) n))
end

/-- A fact `pf : 0 ≤ t`, or (`ne`) `pf : ¬a = b`. -/
inductive Raw where
  | nonneg (t pf : Expr)
  | ne (a b pf : Expr)

def zeroLe? (ty : Expr) : Option Expr := match ty.getAppFnArgs with
  | (``LE.le, #[_, _, _, t]) => some t
  | _ => none

/-- What `pf : ty` says about numbers. -/
def rawOf (pf ty : Expr) : (fuel : Nat := 12) → MetaM (Array Raw)
  | 0 => return #[]
  | fuel + 1 => do
    let ty := (← instantiateMVars ty).consumeMData.headBeta
    let by' (lem : Name) (args : Array Expr) : MetaM (Array Raw) := do
      let pf ← mkAppM lem args
      rawOf pf (← inferType pf) fuel
    let fact (lem : Name) : MetaM (Array Raw) := do
      let pf ← mkAppM lem #[pf]
      let some t := zeroLe? (← instantiateMVars (← inferType pf)) | return #[]
      return #[.nonneg t pf]
    match ty.getAppFnArgs with
    | (``And, #[p, q]) => return (← rawOf (mkApp3 (mkConst ``And.left) p q pf) p fuel) ++ (← rawOf (mkApp3 (mkConst ``And.right) p q pf) q fuel)
    | (``LE.le, #[t, _, a, b]) =>
      if isInt t then if a.int? == some 0 then return #[.nonneg b pf] else fact ``fact_le else if isNat t then by' ``nat_le #[pf] else return #[]
    | (``LT.lt, #[t, _, a, b]) =>
      if isInt t then fact ``fact_lt else if isNat t then
        if b.nat? == some 16 then
          if a.isAppOfArity ``Engine.bytesLen 1 then return ← by' ``bytes_lt #[pf]
          if a.isAppOf ``HDiv.hDiv && (a.find? (·.isAppOf ``natLenBits)).isSome then return ← (try by' ``short_lt #[pf] catch _ => by' ``nat_lt #[pf])
        by' ``nat_lt #[pf]
      else return #[]
    | (``GE.ge, #[t, i, a, b]) => rawOf pf (mkAppN (mkConst ``LE.le [0]) #[t, i, b, a]) fuel
    | (``GT.gt, #[t, i, a, b]) => rawOf pf (mkAppN (mkConst ``LT.lt [0]) #[t, i, b, a]) fuel
    | (``Eq, #[t, a, b]) =>
      if isInt t then
        if a.isAppOf ``ite && b.int? == some 0 then return ← (try by' ``flag_eq #[pf] catch _ => return (← fact ``fact_eq) ++ (← fact ``fact_eq'))
        return (← fact ``fact_eq) ++ (← fact ``fact_eq')
      else if isNat t then by' ``nat_eq #[pf]
      else if t.isConstOf ``Bool && a.isAppOfArity ``Decidable.decide 2 then
        if b.isConstOf ``Bool.true then by' ``of_decide_eq_true #[pf] else if b.isConstOf ``Bool.false then by' ``of_decide_eq_false #[pf] else return #[]
      else return #[]
    | (``Ne, #[t, a, b]) => rawOf pf (mkNot (mkApp3 (mkConst ``Eq [1]) t a b)) fuel
    | (``Engine.Fits, #[_]) => do
      let some ty' ← unfoldDefinition? ty | return #[]
      rawOf pf ty' fuel
    | (``Not, #[p]) =>
      let p := p.consumeMData.headBeta
      match p.getAppFnArgs with
      | (``Not, #[_]) => by' ``of_not_not #[pf]
      | (``Ne, #[t, a, b]) => rawOf (mkApp2 (mkConst ``of_not_not) (mkApp3 (mkConst ``Eq [1]) t a b) pf) (mkApp3 (mkConst ``Eq [1]) t a b) fuel
      | (``LE.le, #[t, _, _, _]) => if isInt t then fact ``fact_not_le else if isNat t then by' ``nat_not_le #[pf] else return #[]
      | (``GE.ge, #[t, i, a, b]) => rawOf pf (mkNot (mkAppN (mkConst ``LE.le [0]) #[t, i, b, a])) fuel
      | (``GT.gt, #[t, i, a, b]) => rawOf pf (mkNot (mkAppN (mkConst ``LT.lt [0]) #[t, i, b, a])) fuel
      | (``LT.lt, #[t, _, a, b]) =>
        if isInt t then fact ``fact_not_lt else if isNat t then
          if b.nat? == some 16 then
            if a.isAppOfArity ``Engine.bytesLen 1 then return ← by' ``bytes_not #[pf]
            if a.isAppOf ``HDiv.hDiv && (a.find? (·.isAppOf ``natLenBits)).isSome then return ← (try by' ``short_not #[pf] catch _ => by' ``nat_not_lt #[pf])
          by' ``nat_not_lt #[pf]
        else return #[]
      | (``Eq, #[t, a, b]) =>
        if isInt t then
          if a.isAppOf ``ite && b.int? == some 0 then if let some r ← (try some <$> by' ``flag_ne #[pf] catch _ => return none) then return r
          return #[.ne a b pf]
        else if isNat t then by' ``nat_ne #[pf]
        else return #[]
      | _ => return #[]
    | _ => return #[]

/-- A fact as a term over the atoms. -/
structure Fact where
  e : E
  p : P
  t : Expr
  pf : Expr
  /-- introduced with the goal: it speaks of what the goal does -/
  near : Bool := false
  deriving Inhabited

def factOf (t pf : Expr) : M Fact := do
  let e ← reify t
  return { e, p := e.poly, t, pf }

def P.atoms (p : P) : List Nat := (p.flatMap (·.1)).eraseDups

/-- The facts that speak of nothing but the atoms of the first one, those a quotient among them is made of, and those a comparison
of few numbers leads to (`wide`: a minimum is one of two numbers, and below the other). -/
def relevant (s : St) (facts : Array Fact) (wide : Bool) : MetaM (Array Fact) := do
  let some goal := facts[0]? | return #[]
  let mut known := P.atoms goal.p
  if wide then for f in facts do if f.near then known := (known ++ P.atoms f.p).eraseDups
  for round in [0:8] do
    let n := known.length
    if wide && round < 2 then
      for f in facts do
        let l := P.atoms f.p
        if l.length ≤ 3 && l.any known.contains && f.p.all fun (m, z) => m.length ≤ 1 && z.natAbs < 2 ^ 64 then
          known := (known ++ l).eraseDups
    for (i, x, y, _) in s.divs do
      if known.contains i then
        let some f := facts.find? fun f => f.p.length > 1 && (P.atoms f.p).contains i && (f.t.find? (· == y)).isSome && (f.t.find? (· == x)).isSome | continue
        known := (known ++ P.atoms f.p).eraseDups
    if known.length == n then break
  return #[goal] ++ (facts.extract 1 facts.size).filter fun f => !f.p.isEmpty && (P.atoms f.p).all known.contains && (f.p.length > 1 || f.p.any fun (m, z) => !m.isEmpty || z < 0)

def natLit (n : Nat) : Expr := mkRawNatLit n
def intLit (z : Int) : Expr := match z with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (natLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (natLit n)

def quoteE : E → Expr
  | .atom i => mkApp (mkConst ``E.atom) (natLit i)
  | .num z => mkApp (mkConst ``E.num) (intLit z)
  | .add a b => mkApp2 (mkConst ``E.add) (quoteE a) (quoteE b)
  | .sub a b => mkApp2 (mkConst ``E.sub) (quoteE a) (quoteE b)
  | .mul a b => mkApp2 (mkConst ``E.mul) (quoteE a) (quoteE b)
  | .neg a => mkApp (mkConst ``E.neg) (quoteE a)

def quoteList (ty : Expr) (l : List Expr) : Expr :=
  l.foldr (fun a t => mkApp3 (mkConst ``List.cons [0]) ty a t) (mkApp (mkConst ``List.nil [0]) ty)

/-- `False` from the facts by a certificate, its check left to the kernel. -/
def proofOf (s : St) (facts : Array Fact) (cert : List (Nat × List Nat)) : MetaM Expr := do
  -- the facts used
  let used := (cert.flatMap (·.2)).eraseDups
  let place (i : Nat) : Nat := (used.idxOf? i).getD 0
  let facts := used.map fun i => facts[i]!
  -- the atoms used
  let atoms := (facts.flatMap fun f => P.atoms f.p ++ atomsIn f.e).eraseDups
  let ρ := mkApp (mkConst ``Poly.atoms) (quoteList intTy (atoms.map fun i => s.atoms[i]!))
  let es := facts.map fun f => rename (fun i => (atoms.idxOf? i).getD 0) f.e
  let natTy := mkConst ``Nat
  let listNat := mkApp (mkConst ``List [0]) natTy
  let pairTy := mkApp2 (mkConst ``Prod [0, 0]) natTy listNat
  let certE := quoteList pairTy (cert.map fun (c, l) =>
    mkApp4 (mkConst ``Prod.mk [0, 0]) natTy listNat (natLit c) (quoteList natTy (l.map fun i => natLit (place i))))
  let esE := quoteList (mkConst ``E) (es.map quoteE)
  let rec all : List E → List Fact → Expr × Expr
    | e :: es, f :: fs =>
      let (t, pf) := all es fs
      let le := mkApp4 (mkConst ``LE.le [0]) intTy (mkConst ``Int.instLEInt) (intLit 0) (mkApp2 (mkConst ``E.val) ρ (quoteE e))
      (mkAnd le t, mkApp4 (mkConst ``And.intro) le t f.pf pf)
    | _, _ => (mkConst ``True, mkConst ``True.intro)
  let (_, pf) := all es facts
  let ok := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkAppN (mkConst ``Poly.refuted) #[esE, certE, ok, ρ, pf]
where
  atomsIn : E → List Nat
    | .atom i => [i]
    | .num _ => []
    | .add a b | .sub a b | .mul a b => atomsIn a ++ atomsIn b
    | .neg a => atomsIn a
  rename (f : Nat → Nat) : E → E
    | .atom i => .atom (f i)
    | .num z => .num z
    | .add a b => .add (rename f a) (rename f b)
    | .sub a b => .sub (rename f a) (rename f b)
    | .mul a b => .mul (rename f a) (rename f b)
    | .neg a => .neg (rename f a)

/-- `False` from `goal`, the fact to refute, and the others. -/
def refuteWith (goal : Fact) (facts : Array Fact) (rounds most : Nat) (wide : Bool := false) : M (Option Expr) := do
  let s ← get
  let fs ← relevant s (#[goal] ++ facts) wide
  -- the atoms that are not negative, each a fact of its own
  let mut fs := fs
  for i in (fs.flatMap fun f => (P.atoms f.p).toArray).toList.eraseDups do
    if let (``Int.ofNat, #[n]) := s.atoms[i]!.getAppFnArgs then
      let e := E.atom i
      unless fs.any (fun f => f.p == e.poly) do fs := fs.push { e, p := e.poly, t := s.atoms[i]!, pf := mkApp (mkConst ``nat_nonneg) n }
      -- a number read in so many bits
      if let (``bitsToNat, #[b]) := n.getAppFnArgs then if let (``Slice.readBits, #[sl, k]) := b.getAppFnArgs then if let some k' := k.nat? then
        if k' ≤ 256 then
          let m : Nat := 2 ^ k' - 1
          let e := E.sub (.num m) (.atom i)
          let mE := toExpr m
          let hm := mkExpectedPropHint (← mkEqRefl (toExpr (m + 1))) (← mkEq (← mkAppM ``HPow.hPow #[toExpr 2, k]) (← mkAdd mE (toExpr 1)))
          fs := fs.push { e, p := e.poly, t := s.atoms[i]!, pf := mkAppN (mkConst ``read_le) #[sl, k, mE, hm] }
  let atomFact (i : Nat) : Option Nat := fs.findIdx? fun f => f.p == [([i], 1)]
  let cert := Search.certificate (fs.map (·.p)) atomFact rounds most
  note do return m!"{if cert.isSome then "refuted" else "NOT refuted"}: {repr (fs.map (·.p)).toList}{if cert.isSome then m!"" else m!"\n  atoms {s.atoms.toList.zipIdx}"}"
  let some cert := cert | return none
  return some (← proofOf s fs cert)

def leZero (t : Expr) : Expr := mkApp4 (mkConst ``LE.le [0]) intTy (mkConst ``Int.instLEInt) (toExpr (0 : Int)) t
def ltZero (t : Expr) : Expr := mkApp4 (mkConst ``LT.lt [0]) intTy (mkConst ``Int.instLTInt) (toExpr (0 : Int)) t

/-- `0 ≤ t` or (`strict`) `0 < t` from the facts. -/
def prove (t : Expr) (strict : Bool) (facts : Array Fact) : M (Option Expr) := do
  let ty := if strict then ltZero t else leZero t
  withLocalDeclD `h (mkNot ty) fun h => do
    let #[.nonneg u pf] ← rawOf h (mkNot ty) | return none
    let some no ← refuteWith (← factOf u pf) facts 2 200 | return none
    return some (mkApp2 (mkConst ``of_not_not) ty (← mkLambdaFVars #[h] no))

/-- The cast of a sum or a product of natural numbers as that of the parts: the same term to the kernel. -/
partial def spread (e : Expr) : Expr :=
  let nat (n : Expr) : Option Expr := match n.consumeMData.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => some (mkIntAdd (cast a) (cast b))
    | (``HMul.hMul, #[_, _, _, _, a, b]) => some (mkIntMul (cast a) (cast b))
    | _ => none
  match e.getAppFnArgs with
  | (``Int.ofNat, #[n]) | (``Nat.cast, #[_, _, n]) | (``IntCast.intCast, #[_, _, n]) => match nat n with
    | some e => spread e
    | none => e
  | (``HAdd.hAdd, #[t, _, _, _, a, b]) | (``HSub.hSub, #[t, _, _, _, a, b]) | (``HMul.hMul, #[t, _, _, _, a, b]) =>
    if isInt t then mkApp2 e.appFn!.appFn! (spread a) (spread b) else e
  | (``Neg.neg, #[_, _, a]) => mkApp e.appFn! (spread a)
  | _ => e
where cast (n : Expr) : Expr := mkApp (mkConst ``Int.ofNat) n

/-- `ty` with `t'` for `t`, and its proof from `pf : ty` and `h : t = t'`. -/
def rewriteIn (pf ty t t' h : Expr) : MetaM (Expr × Expr) := do
  let α ← inferType t
  let motive := abstracted ty t α
  let ty' := motive.bindingBody!.instantiate1 t'
  return (mkExpectedPropHint (← mkAppM ``Eq.mp #[← mkAppM ``congrArg #[motive, h], pf]) ty', ty')
where
  /-- `t` as the variable of the binder, at any depth. -/
  abstracted (ty t α : Expr) : Expr :=
    let x := mkFVar ⟨`books.rewrite.z⟩
    let body := ty.replace fun e => if e == t then some x else none
    .lam `z α (body.abstract #[x]) .default

/-- The first subterm without bound variables that `p` takes, the inner ones first. -/
def innermost? (p : Expr → Bool) (e : Expr) : Option Expr := Id.run do
  let mut e := e
  let mut found := none
  for _ in [0:100] do
    let some t := e.find? (fun t => p t && !t.hasLooseBVars && some t != found) | return found
    found := some t
    -- inside it
    let some inner := t.getAppArgs.findSome? (·.find? fun t => p t && !t.hasLooseBVars) | return found
    e := inner
    found := none
  return found

/-- `Int.ofNat (Int.toNat x)` in any of the ways to write the cast. -/
def castToNat? (e : Expr) : Option Expr := match e.getAppFnArgs with
  | (``Int.ofNat, #[n]) | (``Nat.cast, #[_, _, n]) | (``IntCast.intCast, #[_, _, n]) => match n.getAppFnArgs with
    | (``Int.toNat, #[x]) => some x
    | _ => none
  | _ => none

/-- What a division leaves, `(divModRound x y r).2`. -/
def rest? (e : Expr) : Option (Expr × Expr × Expr) := do
  let p ← match e with
    | .proj ``Prod 1 p => some p
    | _ => match e.getAppFnArgs with | (``Prod.snd, #[_, _, p]) => some p | _ => none
  let (``divModRound, #[x, y, r]) := p.getAppFnArgs | none
  return (x, y, r)

/-- One bit read with a sign: `-1` or `0`. -/
def signedBit? (e : Expr) : Option Expr := do
  let (``bitsToIntSignedTwos, #[b]) := e.getAppFnArgs | none
  let (``Slice.readBits, #[s, n]) := b.getAppFnArgs | none
  guard (n.nat? == some 1)
  return s

/-- The sizes of known bits as numbers: the same term to the kernel. -/
def foldSizes (e : Expr) : MetaM Expr := do
  let mut e := e
  for _ in [0:200] do
    let some t := e.find? fun t => t.isAppOfArity ``Array.size 2 && !t.hasFVar && !t.hasLooseBVars | return e
    let n ← match ← Engine.kwhnf t with
      | .lit (.natVal n) => pure n
      | _ => return e
    let n := toExpr n
    e := e.replace fun x => if x == t then some n else none
  return e

def isIte (e : Expr) : Bool := e.isAppOfArity ``ite 5 && (isInt (e.getArg! 0) || isNat (e.getArg! 0))

/-! ### What a path knows, once for all that is asked of it -/

structure Ctx where
  facts : Array Fact := #[]
  /-- inequalities not known to be strict yet: `(a, b, pf : ¬a = b)` -/
  nes : Array (Expr × Expr × Expr) := #[]
  /-- terms taken apart: `(t, t', pf : t = t')` -/
  eqs : Array (Expr × Expr × Expr) := #[]
  /-- those of which nothing is known -/
  left : Array Expr := #[]
  divs : Nat := 0

def isWhole (t : Expr) : Bool := (castToNat? t).isSome || (rest? t).isSome || (signedBit? t).isSome

def neTy (a b : Expr) : Expr := mkNot (mkApp3 (mkConst ``Eq [1]) intTy a b)

/-- The proof and the type of a fact. -/
def Raw.typed : Raw → Expr × Expr
  | .nonneg t pf => (pf, leZero t)
  | .ne a b pf => (pf, neTy a b)

def Raw.of (pf ty : Expr) : Option Raw := match ty.getAppFnArgs with
  | (``LE.le, #[_, _, _, t]) => some (.nonneg t pf)
  | (``Not, #[p]) => match p.getAppFnArgs with | (``Eq, #[_, a, b]) => some (.ne a b pf) | _ => none
  | _ => none

def Raw.rewrite (r : Raw) (t t' h : Expr) : MetaM Raw := do
  let (pf, ty) := r.typed
  unless (ty.find? (· == t)).isSome do return r
  let (pf, ty) ← rewriteIn pf ty t t' h
  return (Raw.of pf ty).getD r

def Raw.find (r : Raw) (p : Expr → Bool) : Option Expr := match r with
  | .nonneg t _ => innermost? p t
  | .ne a b _ => innermost? p a <|> innermost? p b

/-- What `pf : ty` says, the casts spread. -/
def raws (pf ty : Expr) : MetaM (Array Raw) := do
  return (← rawOf pf ty).map fun
    | .nonneg t pf => let t' := spread t; .nonneg t' (mkExpectedPropHint pf (leZero t'))
    | .ne a b pf => let (a, b) := (spread a, spread b); .ne a b (mkExpectedPropHint pf (neTy a b))

/-- An equation for a term of `isWhole`. -/
def equation? (c : Ctx) (t : Expr) : M (Option (Expr × Expr)) := do
  if let some x := castToNat? t then
    discard <| reify x
    let some h ← prove x false c.facts | return none
    return some (x, mkExpectedPropHint (mkApp2 (mkConst ``toNat_of) x h) (← mkEq t x))
  if let some sl := signedBit? t then
    let pf := mkApp (mkConst ``signed_bit) sl
    let some (_, _, t') := (← instantiateMVars (← inferType pf)).eq? | return none
    return some (t', mkExpectedPropHint pf (← mkEq t t'))
  let some (x, y, r) := rest? t | return none
  let some h ← prove y true c.facts | return none
  let pf ← mkAppOptM ``div_rest #[x, y, h, r]
  let some (_, _, t') := (← instantiateMVars (← inferType pf)).eq? | return none
  return some (t', mkExpectedPropHint pf (← mkEq t t'))

/-- The fact with its amounts, remainders and signs taken apart. -/
def Ctx.tidy (c : Ctx) (r : Raw) : (fuel : Nat := 40) → M (Ctx × Raw)
  | 0 => return (c, r)
  | fuel + 1 => do
    let some t := r.find fun t => isWhole t && !c.left.contains t | return (c, r)
    if let some (_, t', h) := c.eqs.find? (·.1 == t) then return ← c.tidy (← r.rewrite t t' h) fuel
    match ← equation? c t with
    | some (t', h) =>
      let c := { c with eqs := c.eqs.push (t, t', h) }
      c.tidy (← r.rewrite t t' h) fuel
    | none =>
      note (return m!"left as it is: {t}")
      let c := { c with left := c.left.push t }
      c.tidy r fuel

def Ctx.push (c : Ctx) (r : Raw) (near : Bool := false) : M Ctx := do
  match r with
  | .nonneg t pf =>
    let f ← factOf t pf
    if f.p.isEmpty then return c
    return { c with facts := c.facts.push { f with near } }
  | .ne a b pf =>
    discard <| reify a
    discard <| reify b
    return { c with nes := c.nes.push (a, b, pf) }

/-- Inequalities made strict where an order is known. -/
def Ctx.strict (c : Ctx) : M Ctx := do
  let mut c := c
  let mut left := #[]
  for (a, b, h) in c.nes do
    let pf? ← (do
      if let some h1 ← prove (← mkAppM ``HSub.hSub #[a, b]) false c.facts then return some (← mkAppM ``fact_ne #[h, h1])
      if let some h1 ← prove (← mkAppM ``HSub.hSub #[b, a]) false c.facts then return some (← mkAppM ``fact_ne' #[h, h1])
      return none : M (Option Expr))
    match pf? with
    | none => left := left.push (a, b, h)
    | some pf =>
      let some t := zeroLe? (← instantiateMVars (← inferType pf)) | continue
      c ← c.push (.nonneg t pf)
  return { c with nes := left }

/-- The quotients met since the last time, the inner ones first. -/
def Ctx.settle (c : Ctx) : M Ctx := do
  let mut c ← c.strict
  for _ in [0:60] do
    let some (_, x, y, r) := (← get).divs[c.divs]? | break
    c := { c with divs := c.divs + 1 }
    let some z := r.int? | continue
    unless z == -1 || z == 1 || z == 0 do continue
    let some hy ← prove y true c.facts | continue
    let (two, sign) := if z == -1 then (``div_floor, ``floor_nonneg) else if z == 1 then (``div_ceil, ``ceil_nonneg) else (``div_near, ``near_nonneg)
    let both ← mkAppOptM two #[x, y, hy]
    for r in ← rawOf both (← inferType both) do c ← c.push r
    if let some hx ← prove x false c.facts then
      let pf ← mkAppM sign #[hx, hy]
      c ← c.push (.nonneg (← inferType pf).appArg! pf)
    c ← c.strict
  return c

/-- With so many facts more. -/
def Ctx.adds (c : Ctx) (rs : Array Raw) (near : Bool := false) : M (Ctx × Array Raw) := do
  let mut c := { c with left := #[] }
  let mut out := #[]
  for r in rs do
    let (c', r) ← c.tidy r
    c ← c'.push r near
    out := out.push r
  return (← c.settle, out)

/-- All that the hypotheses say. -/
def Ctx.ofHyps (hyps : Array (Expr × Expr)) : M Ctx := do
  let rs := (← hyps.mapM fun (pf, ty) => raws pf ty).flatten
  -- those with nothing to take apart first: the others are, by them
  let mut c : Ctx := {}
  for r in rs do if (r.find isWhole).isNone then c ← c.push r
  c ← c.strict
  return (← c.adds (rs.filter fun r => (r.find isWhole).isSome)).1

/-- `False` from the facts and `goal`, taken apart already: a minimum in it by its cases. -/
def Ctx.refute (c : Ctx) (goal : Raw) : (fuel : Nat := 8) → M (Option Expr)
  | 0 => return none
  | fuel + 1 => do
    let .nonneg g pf := goal | return none
    if let some t := innermost? isIte g then
      let #[α, p, inst, a, b] := t.getAppArgs | return none
      let branch (q t' : Expr) (lem : Name) : M (Option Expr) := withLocalDeclD `hc q fun hc => do
        let h := mkAppN (mkConst lem [1]) #[p, inst, hc, α, a, b]
        let h := mkExpectedPropHint h (← mkEq t t')
        let mut c' := { c with facts := #[], nes := #[] }
        for f in c.facts do
          if (f.t.find? (· == t)).isSome then c' ← c'.push (← (Raw.nonneg f.t f.pf).rewrite t t' h) f.near else c' := { c' with facts := c'.facts.push f }
        for (x, y, pf) in c.nes do c' ← c'.push (← (Raw.ne x y pf).rewrite t t' h)
        let (c'', _) ← c'.adds (← raws hc q) (near := true)
        let some no ← c''.refute (← goal.rewrite t t' h) fuel | return none
        return some (← mkLambdaFVars #[hc] no)
      let some yes ← branch p a ``if_pos | return none
      let some no ← branch (mkNot p) b ``if_neg | return none
      return some (← mkAppM ``Or.elim #[mkApp (mkConst ``Classical.em) p, yes, no])
    let f ← factOf g pf
    let c ← c.settle
    if let some no ← refuteWith f c.facts 3 700 then return some no
    refuteWith f c.facts 3 700 (wide := true)

/-- The hypotheses that compare numbers. -/
def hypotheses : MetaM (Array (Expr × Expr)) := do
  let mut hyps := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``And 2 || t.isAppOfArity ``LE.le 4 || t.isAppOfArity ``LT.lt 4 || t.isAppOfArity ``Eq 3 || t.isAppOfArity ``Ne 3 || t.isAppOfArity ``Not 1
        || t.isAppOfArity ``GE.ge 4 || t.isAppOfArity ``GT.gt 4 || t.isAppOfArity ``Engine.Fits 1 then
      let t' ← foldSizes t
      hyps := hyps.push (if t' == t then d.toExpr else mkExpectedPropHint d.toExpr t', t')
  return hyps

/-- What the path knows, worked out. -/
structure Known where
  st : St
  ctx : Ctx

def known : MetaM Known := do
  let (ctx, st) ← (Ctx.ofHyps (← hypotheses)).run {}
  return ⟨st, ctx⟩

/-- Closes the goal by what is known; `new`: the hypotheses introduced since. -/
partial def closeBy (K : Known) (g : MVarId) (new : Array Raw := #[]) : MetaM Bool := g.withContext do
  let ty ← foldSizes (← instantiateMVars (← g.getType)).consumeMData.headBeta
  let intro (g : MVarId) : MetaM Bool := do
    let (h, g') ← (← g.replaceTargetDefEq ty).intro1P
    g'.withContext do
      let ((ctx, rs), st) ← (do K.ctx.adds (← raws (mkFVar h) (← h.getType)) (near := true) : M _).run K.st
      closeBy ⟨st, ctx⟩ g' (new ++ rs)
  if ty.isArrow then return ← intro g
  match ty.getAppFnArgs with
  | (``Not, _) | (``Ne, _) => return ← intro (← g.replaceTargetDefEq ty)
  | (``And, #[p, q]) =>
    let a ← mkFreshExprSyntheticOpaqueMVar p
    let b ← mkFreshExprSyntheticOpaqueMVar q
    unless ← closeBy K a.mvarId! new do return false
    unless ← closeBy K b.mvarId! new do return false
    g.assign (mkApp4 (mkConst ``And.intro) p q a b)
    return true
  | (``Eq, #[t, a, b]) =>
    unless isInt t || isNat t do return false
    let h1 ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[a, b])
    let h2 ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[b, a])
    unless ← closeBy K h1.mvarId! new do return false
    unless ← closeBy K h2.mvarId! new do return false
    g.assign (← mkAppM (if isInt t then ``Int.le_antisymm else ``Nat.le_antisymm) #[h1, h2])
    return true
  | (``False, _) =>
    let cands := if new.isEmpty then K.ctx.facts.map fun f => Raw.nonneg f.t f.pf else new
    for r in cands.reverse do
      if let some pf ← (K.ctx.refute r).run' K.st then
        g.assign pf
        return true
    return false
  | _ =>
    let some pf ← withLocalDeclD `h (mkNot ty) fun h => do
      let #[r] ← raws h (mkNot ty) | return none
      let some no ← (do
        let c := { K.ctx with left := #[] }
        let (c, r) ← c.tidy r
        c.refute r : M (Option Expr)).run' K.st | return none
      return some (mkApp2 (mkConst ``of_not_not) ty (← mkLambdaFVars #[h] no)) | return false
    g.assign pf
    return true

/-- See the module docstring. -/
def close (g : MVarId) : MetaM Bool := g.withContext do closeBy (← known) g

end Arith

/-- See the module docstring. -/
elab "books_arith" : tactic => do
  let g ← getMainGoal
  unless ← Arith.close g do throwError "books_arith: no certificate found"
  replaceMainGoal []

end TvmLean.Books
