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
    unless b.isAppOfArity ``HAppend.hAppend 6 do
      assignOptField a b
      if ← withReducible (isDefEq a (← reduceField b)) then return some (← mkEqRefl a)
      return none
    let B2 := b.getArg! 5
    assignOptField (if a.isAppOfArity ``HAppend.hAppend 6 then a.getArg! 4 else a) (b.getArg! 4)
    let B1 ← reduceField (b.getArg! 4)
    if a.isAppOfArity ``HAppend.hAppend 6 then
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
    -- the last part of `a`: nothing is left
    unless ← withReducible (isDefEq a B1) do return none
    let α := (← whnf (← inferType a)).appArg!
    let z ← mkAppOptM ``List.toArray #[α, ← mkAppOptM ``List.nil #[α]]
    let some h2 ← appendMatch z B2 fuel | return none
    return some (← mkAppM ``append_nil_of #[← mkEqRefl a, h2])

end TvmLean.Check
