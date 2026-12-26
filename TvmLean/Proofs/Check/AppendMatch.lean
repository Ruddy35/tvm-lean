import Lean
import TvmLean.Proofs.Layout.Field

/-!
# Checking an invariant over all transactions: concatenations matched part by part

At the end of a path the data left is a concatenation of the parts the code stored, `a₁ ++ (a₂ ++ a₃)`,
and the invariant asks that it is `b₁ ++ (b₂ ++ ?rest)`, its parts with unknowns (the witnesses of
`∃`, `checkExists` of TvmLean/Proofs/Check/Tactic.lean) and, for "the data starts with these fields", an
unknown rest. Unification of the two terms fails when the rest is empty, or when references are a
literal array. `appendMatch` unifies them part by part, the rest with what is left, `#[]` if nothing
is.
-/

namespace TvmLean.Check

open Lean Meta

theorem append_congr_right {α : Type} {A A' B B' : Array α} (h1 : A = A') (h2 : B = B') : A ++ B = A' ++ B' := by
  subst h1 h2; rfl

theorem append_nil_of {α : Type} {A A' N : Array α} (h1 : A = A') (h2 : #[] = N) : A = A' ++ N := by
  subst h1 h2; exact (Array.append_empty).symm

theorem nil_append_of {α : Type} {A N B : Array α} (h1 : #[] = N) (h2 : A = B) : A = N ++ B := by
  subst h1 h2; exact Array.empty_append.symm

theorem lit_append {α : Type} {l l1 l2 : List α} {A' B' : Array α} (h : l = l1 ++ l2) (h1 : l1.toArray = A')
    (h2 : l2.toArray = B') : l.toArray = A' ++ B' := by
  subst h h1 h2; simp

/-- A field that may be there or not (`Layout.Field.dict`, `optStdAddr`) with its value an unknown, against
the bits `a1` the code stored: the unknown a reference (or an address), or none, by the first bit. -/
def assignOptField (a1 b1 : Expr) : MetaM Unit := do
  unless b1.isAppOfArity ``Layout.Field.enc 1 do return
  let f ← whnfR b1.appArg!
  unless f.isAppOfArity ``Layout.Field.dict 1 || f.isAppOfArity ``Layout.Field.optStdAddr 1 do return
  let r ← instantiateMVars f.appArg!
  unless r.isMVar do return
  -- an address (`LDOPTSTDADDR`, or read from a message)
  if f.isAppOfArity ``Layout.Field.optStdAddr 1 && a1.isAppOfArity ``Layout.Addr.bits 1 then
    discard <| isDefEq r (← mkAppM ``Option.some #[a1.appArg!])
    return
  let some (_, x :: _) := (if a1.isAppOfArity ``List.toArray 2 then a1.appArg!.listLit? else none) | return
  let α := (← whnfR (← inferType r)).appArg!
  if x.isConstOf ``Bool.true then discard <| isDefEq r (← mkAppM ``Option.some #[← mkFreshExprMVar α])
  else if x.isConstOf ``Bool.false then discard <| isDefEq r (← mkAppOptM ``Option.none #[α])

/-- The bits or references of a field whose case is known, computed (`Field.enc (.dict (some c))` as
`#[true]`). -/
def reduceField (e : Expr) : MetaM Expr := do
  unless e.isAppOfArity ``Layout.Field.enc 1 || e.isAppOfArity ``Layout.Field.refs 1 do return e
  let e ← instantiateMVars e
  let r ← withDefault <| whnfCore (← withDefault (unfoldDefinition? e)).get!
  -- a `match` on an unknown case: as it was
  return if r.isAppOf ``List.toArray || r.isAppOf ``Layout.Addr.bits || r.isFVar then r else e

/-- The bits, the references or the kind of a cell that became known while the witnesses of an invariant
were found (`c.bits` of a reference `c` of the data, which the references of the data gave), as the run
knows them: those of a cell written out, or by the first hypothesis `c.bits = ...`. With the proof. -/
def cellPart? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e ← instantiateMVars e
  unless e.isAppOfArity ``Cell.bits 1 || e.isAppOfArity ``Cell.refs 1 || e.isAppOfArity ``Cell.special 1 do
    return none
  let c := e.appArg!
  if c.isAppOfArity ``Cell.mkOrdinary 2 then
    let r := if e.isAppOf ``Cell.bits then c.appFn!.appArg! else if e.isAppOf ``Cell.refs then c.appArg!
      else mkConst ``Bool.false
    return some (r, ← mkExpectedTypeHint (← mkEqRefl r) (← mkEq e r))
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, lhs, rhs) := (← instantiateMVars d.type).eq? | continue
    if lhs == e then return some (rhs, d.toExpr)
  return none

/-- The amount whose length in bytes this is, `(natLenBits x + 7) / 8` (`Layout.Field.coins`). -/
def coinsLenOf? (e : Expr) : Option Expr := do
  guard (e.isAppOfArity ``HDiv.hDiv 6 && (e.getArg! 5).nat? == some 8)
  let s := e.getArg! 4
  guard (s.isAppOfArity ``HAdd.hAdd 6 && (s.getArg! 5).nat? == some 7 && (s.getArg! 4).isAppOfArity ``natLenBits 1)
  return (s.getArg! 4).appArg!

/-- The bytes of the amount 0 (`natToBits 0 ((natLenBits 0 + 7) / 8 * 8)`): there are none. -/
def noBytes (e : Expr) : Bool :=
  e.isAppOfArity ``natToBits 2 && (e.getArg! 0).nat? == some 0 && (e.getArg! 1).isAppOfArity ``HMul.hMul 6 &&
    ((coinsLenOf? ((e.getArg! 1).getArg! 4)).bind (·.nat?)) == some 0

/-- A number stored as `n` bits (`b1`: `natToBits x n`, `twosBits x n`) against bits written out: if `x` is an
unknown, the number they are; if it is the length of an amount that is an unknown, and they are 0 (a compiler writes the
amount 0 as four constant bits), the amount 0. -/
def assignLitNum (xs : List Expr) (b1 : Expr) : MetaM Unit := do
  let signed := b1.isAppOfArity ``twosBits 2
  unless signed || b1.isAppOfArity ``natToBits 2 do return
  let some n := (← instantiateMVars (b1.getArg! 1)).nat? | return
  let x ← instantiateMVars (b1.getArg! 0)
  if let some y := coinsLenOf? x then
    if y.isMVar && n ≤ xs.length && (xs.take n).all (·.isConstOf ``Bool.false) then discard <| isDefEq y (mkNatLit 0)
    return
  unless x.isMVar && n ≤ xs.length do return
  let bits := xs.take n
  unless bits.all fun b => b.isConstOf ``Bool.true || b.isConstOf ``Bool.false do return
  let v : Nat := bits.foldl (fun v b => 2 * v + if b.isConstOf ``Bool.true then 1 else 0) 0
  let e := if signed then
      toExpr (if (bits.head?.map (·.isConstOf ``Bool.true)).getD false then (v : Int) - 2 ^ n else (v : Int))
    else mkNatLit v
  discard <| isDefEq x e

/-- The bits of a number written out, `l = natToBits x n` or `twosBits x n` with `x` a numeral, by evaluation;
`l` the first bits of `xs`. -/
def litNum? (α : Expr) (xs : List Expr) (b1 : Expr) : MetaM (Option (Nat × Expr)) := do
  let b1 ← instantiateMVars b1
  unless b1.isAppOfArity ``twosBits 2 || b1.isAppOfArity ``natToBits 2 do return none
  if b1.hasFVar || b1.hasExprMVar then return none
  let some n := (b1.getArg! 1).nat? <|> (b1.getArg! 1).rawNatLit? | return none
  unless n ≤ xs.length do return none
  let l ← mkAppM ``List.toArray #[← mkListLit α (xs.take n)]
  if l.hasFVar || l.hasExprMVar then return none
  let some h ← observing? (mkDecideProof (← mkEq l b1)) | return none
  return some (n, h)

/-- A proof of `a = b` found by unifying the parts of the two concatenations (nested to the right) in
order, each at reducible transparency; an unknown at the end of `b` is what is left of `a`. -/
def appendMatch (a b : Expr) : (fuel : Nat := 256) → MetaM (Option Expr)
  | 0 => return none
  | fuel + 1 => do
    let a ← instantiateMVars a
    let b ← instantiateMVars b
    if b.isMVar then
      if ← isDefEq b a then return some (← mkEqRefl a)
      return none
    -- the bits of `a`, if written out
    let lits (e : Expr) : List Expr := (do guard (e.isAppOfArity ``List.toArray 2); return (← e.appArg!.listLit?).2).getD []
    let nothing (e : Expr) : MetaM (Option Expr) := do
      unless noBytes e do return none
      let z ← mkAppOptM ``List.toArray #[mkConst ``Bool, ← mkAppOptM ``List.nil #[mkConst ``Bool]]
      observing? (mkDecideProof (← mkEq z e))
    unless b.isAppOfArity ``HAppend.hAppend 6 do
      if (lits a).isEmpty && a.isAppOfArity ``List.toArray 2 then
        if let some h ← nothing b then return some h
      assignOptField a b
      assignLitNum (lits a) b
      if let some (n, h) ← litNum? (mkConst ``Bool) (lits a) b then
        return if n == (lits a).length then some h else none
      if ← withReducible (isDefEq a (← reduceField b)) then return some (← mkEqRefl a)
      return none
    let B2 := b.getArg! 5
    if let some h1 ← nothing (b.getArg! 4) then
      let some h2 ← appendMatch a B2 fuel | return none
      return some (← mkAppM ``nil_append_of #[h1, h2])
    assignOptField (if a.isAppOfArity ``HAppend.hAppend 6 then a.getArg! 4 else a) (b.getArg! 4)
    let B1 ← reduceField (b.getArg! 4)
    assignLitNum (lits (if a.isAppOfArity ``HAppend.hAppend 6 then a.getArg! 4 else a)) B1
    if a.isAppOfArity ``HAppend.hAppend 6 then
      if let some (n, h1) ← litNum? (mkConst ``Bool) (lits (a.getArg! 4)) B1 then
        unless n == (lits (a.getArg! 4)).length do return none
        let some h2 ← appendMatch (a.getArg! 5) B2 fuel | return none
        return some (← mkAppM ``append_congr_right #[h1, h2])
      unless ← withReducible (isDefEq (a.getArg! 4) B1) do return none
      let some h2 ← appendMatch (a.getArg! 5) B2 fuel | return none
      return some (← mkAppM ``append_congr_right #[← mkEqRefl (a.getArg! 4), h2])
    -- a literal array: its first entries against a literal part
    let lit? (e : Expr) : Option (Expr × List Expr) := do
      guard (e.isAppOfArity ``List.toArray 2)
      let l ← e.appArg!.listLit?
      return (e.getArg! 0, l.2)
    if let (some (α, xs), some (_, ys)) := (lit? a, lit? B1) then
      if ys.length ≤ xs.length then
        let l1 ← mkListLit α (xs.take ys.length)
        let l2 ← mkListLit α (xs.drop ys.length)
        let A1 ← mkAppM ``List.toArray #[l1]
        let A2 ← mkAppM ``List.toArray #[l2]
        unless ← withReducible (isDefEq A1 B1) do return none
        let some h2 ← appendMatch A2 B2 fuel | return none
        let l := a.appArg!
        let h ← mkExpectedTypeHint (← mkEqRefl l) (← mkEq l (← mkAppM ``HAppend.hAppend #[l1, l2]))
        return some (← mkAppM ``lit_append #[h, ← mkEqRefl A1, h2])
    -- a literal array: a number stored in its first bits
    if let some (n, h1) ← litNum? (mkConst ``Bool) (lits a) B1 then
      let some (α, xs) := lit? a | return none
      let l1 ← mkListLit α (xs.take n)
      let l2 ← mkListLit α (xs.drop n)
      let some h2 ← appendMatch (← mkAppM ``List.toArray #[l2]) B2 fuel | return none
      let l := a.appArg!
      let h ← mkExpectedTypeHint (← mkEqRefl l) (← mkEq l (← mkAppM ``HAppend.hAppend #[l1, l2]))
      return some (← mkAppM ``lit_append #[h, h1, h2])
    -- the last part of `a`: nothing is left
    unless ← withReducible (isDefEq a B1) do return none
    let α := (← whnf (← inferType a)).appArg!
    let z ← mkAppOptM ``List.toArray #[α, ← mkAppOptM ``List.nil #[α]]
    let some h2 ← appendMatch z B2 fuel | return none
    return some (← mkAppM ``append_nil_of #[← mkEqRefl a, h2])

end TvmLean.Check
