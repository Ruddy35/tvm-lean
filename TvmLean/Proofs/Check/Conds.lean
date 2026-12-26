import Lean

/-!
# Conditions a path has decided already

`decideByHyps c`: a proof of `c` or of `¬c` read off the hypotheses of the path, without arithmetic:
`c` is one of them (or a part of a conjunction, or of the negation of a disjunction), made of such by
`∧`, `∨`, `¬`, or an equation `x = v` with a closed value `v` where the path has `x = v'` with another
one. A contract asks the same thing again and again: the opcode of the message compared with each
operation in turn (`readBits 32 = #[...]`), the sender with the owner, the length of a slice before
each read. `check_split` (TvmLean/Proofs/Check/Tactic.lean) asks this first: it takes time in the
number of hypotheses only, and what it decides is no path more (linear arithmetic knows nothing of
equations of bits, so the run went on down both ways of a condition already decided, the wrong one to
its end).
-/

namespace TvmLean.Check

open Lean Meta

theorem not_or_left {a b : Prop} (h : ¬(a ∨ b)) : ¬a := fun ha => h (Or.inl ha)
theorem not_or_right {a b : Prop} (h : ¬(a ∨ b)) : ¬b := fun hb => h (Or.inr hb)
theorem of_not_not {a : Prop} (h : ¬¬a) : a := Classical.byContradiction h
theorem ne_of_eq_value {α : Sort u} {x v w : α} (h : x = v) (hne : ¬v = w) : ¬x = w := fun e => hne (h.symm.trans e)
theorem not_and_left {a b : Prop} (h : ¬a) : ¬(a ∧ b) := fun hab => h hab.1
theorem not_and_right {a b : Prop} (h : ¬b) : ¬(a ∧ b) := fun hab => h hab.2
theorem not_or_of {a b : Prop} (ha : ¬a) (hb : ¬b) : ¬(a ∨ b) := fun h => h.elim ha hb

/-- What the hypotheses say: the propositions known to hold and those known not to, with proofs, and
the equations `x = v` with `v` closed, by `x`. -/
structure Facts where
  pos : Std.HashMap Expr Expr := {}
  neg : Std.HashMap Expr Expr := {}
  eqs : Std.HashMap Expr (Expr × Expr) := {}

/-- The proposition `p` negates, if it is `¬q` (or `q → False`). -/
def negated? (p : Expr) : Option Expr :=
  if p.isAppOfArity ``Not 1 then some p.appArg!.consumeMData
  else if p.isArrow && p.bindingBody!.isConstOf ``False then some p.bindingDomain!.consumeMData
  else none

/-- `Facts` with the proposition `p` (proof `h`) and its parts added (at most `depth` deep). -/
def Facts.add (f : Facts) (p h : Expr) : (depth : Nat := 64) → MetaM Facts
  | 0 => return f
  | depth + 1 => do
  let p := p.consumeMData
  let f := { f with pos := f.pos.insert p h }
  if p.isAppOfArity ``And 2 then
    let a := p.getArg! 0
    let b := p.getArg! 1
    return ← (← f.add a (mkApp3 (mkConst ``And.left) a b h) depth).add b (mkApp3 (mkConst ``And.right) a b h) depth
  if let some q := negated? p then
    let f := { f with neg := f.neg.insert q h }
    if q.isAppOfArity ``Or 2 then
      let a := q.getArg! 0
      let b := q.getArg! 1
      return ← (← f.add (mkNot a) (mkApp3 (mkConst ``not_or_left) a b h) depth).add (mkNot b)
        (mkApp3 (mkConst ``not_or_right) a b h) depth
    if let some r := negated? q then return ← f.add r (mkApp2 (mkConst ``of_not_not) r h) depth
    return f
  if let some (_, x, v) := p.eq? then
    if !v.hasFVar && !v.hasMVar && x.hasFVar then return { f with eqs := f.eqs.insert x (v, h) }
  return f

/-- The facts of the hypotheses of the context. -/
def contextFacts : MetaM Facts := do
  let mut f : Facts := {}
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    -- (only what may be a condition: not the terms of the context, nor a loop's hypothesis)
    unless ty.isAppOf ``And || ty.isAppOf ``Not || ty.isAppOf ``Eq || ty.isAppOf ``LE.le ||
      ty.isAppOf ``LT.lt || ty.isAppOf ``Or || ty.isArrow do continue
    unless ← isProp ty do continue
    f ← f.add ty d.toExpr
  return f

/-- A proof of `¬v = w` for closed values, by the kernel; `none` if they are equal. -/
def closedNe? (v w : Expr) : MetaM (Option Expr) := do
  if v.hasFVar || v.hasMVar || w.hasFVar || w.hasMVar then return none
  let ty := mkNot (← mkEq v w)
  try
    let pf ← mkDecideProof ty
    let name ← withOptions (Elab.async.set · false) (mkAuxLemma [] ty pf)
    return some (mkConst name)
  catch _ => return none

/-- `c` decided by the facts `f`: `(true, proof of c)` or `(false, proof of ¬c)` (at most `depth`
connectives deep). -/
def Facts.decide? (f : Facts) (c : Expr) : (depth : Nat := 64) → MetaM (Option (Bool × Expr))
  | 0 => return none
  | depth + 1 => do
  let c := c.consumeMData
  if let some h := f.pos[c]? then return some (true, h)
  if let some h := f.neg[c]? then return some (false, h)
  if c.isConstOf ``True then return some (true, mkConst ``trivial)
  if c.isConstOf ``False then return some (false, mkConst ``not_false)
  if c.isAppOfArity ``And 2 then
    let a := c.getArg! 0
    let b := c.getArg! 1
    let ra ← f.decide? a depth
    if let some (false, h) := ra then return some (false, mkApp3 (mkConst ``not_and_left) a b h)
    let rb ← f.decide? b depth
    if let some (false, h) := rb then return some (false, mkApp3 (mkConst ``not_and_right) a b h)
    let (some (_, ha), some (_, hb)) := (ra, rb) | return none
    return some (true, mkApp4 (mkConst ``And.intro) a b ha hb)
  if c.isAppOfArity ``Or 2 then
    let a := c.getArg! 0
    let b := c.getArg! 1
    let ra ← f.decide? a depth
    if let some (true, h) := ra then return some (true, mkApp3 (mkConst ``Or.inl) a b h)
    let rb ← f.decide? b depth
    if let some (true, h) := rb then return some (true, mkApp3 (mkConst ``Or.inr) a b h)
    let (some (_, ha), some (_, hb)) := (ra, rb) | return none
    return some (false, mkApp4 (mkConst ``not_or_of) a b ha hb)
  if let some a := negated? c then
    match ← f.decide? a depth with
    | some (true, h) => return some (false, mkApp2 (mkConst ``not_not_intro) a h)
    | some (false, h) => return some (true, h)
    | none => return none
  if let some (α, x, w) := c.eq? then
    if let some (v, h) := f.eqs[x]? then
      if v == w then return some (true, h)
      if let some hne ← closedNe? v w then
        let u ← getLevel α
        return some (false, mkAppN (mkConst ``ne_of_eq_value [u]) #[α, x, v, w, h, hne])
  return none

/-- `c` decided by the hypotheses of the context (see the module docstring), if they decide it. -/
def decideByHyps (c : Expr) : MetaM (Option (Bool × Expr)) := do
  let some (b, h) ← (← contextFacts).decide? (← instantiateMVars c) | return none
  -- (`¬c` may be written `c → False` in a hypothesis: the type `rewriteIte` expects)
  let ty := if b then c else mkNot c
  return some (b, ← mkExpectedTypeHint h ty)

end TvmLean.Check
