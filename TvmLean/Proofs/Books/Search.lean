import Lean
import TvmLean.Proofs.Books.Poly

/-!
# The search for a certificate

From facts `0 ≤ pᵢ` a sum of products of them, with coefficients that are not negative, that is a negative number (`Poly.refuted` checks it). The
products tried are the facts and the products of two of them, each multiplied by the atoms that bring one of its monomials to a monomial met before,
starting from those of the fact to refute; the coefficients are a linear program over the rationals, solved by the simplex method. Nothing here is
part of a proof: a wrong answer fails the check.
-/

namespace TvmLean.Books.Search

open Poly

/-- A product: its polynomial, the numbers of the facts it is made of. -/
structure Column where
  poly : P
  facts : List Nat
  deriving Inhabited

/-- `m / n`, if `n` divides `m`. -/
def quotient? : Mono → Mono → Option Mono
  | m, [] => some m
  | [], _ :: _ => none
  | i :: m, j :: n => if i == j then quotient? m n else if i < j then (quotient? m (j :: n)).map (i :: ·) else none

/-- Columns that hold a monomial no other column can cancel are of no use: leaves those that may be. -/
def prune (cols : Array Column) : (fuel : Nat := 50) → Array Column
  | 0 => cols
  | fuel + 1 => Id.run do
    let mut pos : Std.HashSet Mono := {}
    let mut neg : Std.HashSet Mono := {}
    for c in cols do for (m, z) in c.poly do
      if z > 0 then pos := pos.insert m else neg := neg.insert m
    let cols' := cols.filter fun c => c.poly.all fun (m, z) => if z > 0 then m.isEmpty || neg.contains m else m.isEmpty || pos.contains m
    if cols'.size == cols.size then return cols
    return prune cols' fuel

/-- A solution `c ≥ 0` of `Σ cⱼ Aⱼ = b`, `b ≥ 0`, the columns `Aⱼ` sparse, by the first phase of the simplex method. -/
def simplex (rows : Nat) (cols : Array (Array (Nat × Rat))) (b : Array Rat) (steps : Nat := 3000) : Option (Array Rat) := Id.run do
  let n := cols.size
  -- the table: a row of `n` numbers and the right side; the artificial variables are not kept, their basis marked by `n + i`
  let mut T : Array (Array Rat) := Array.replicate rows (Array.replicate (n + 1) 0)
  for (c, j) in cols.zipIdx do for (i, z) in c do T := T.modify i (·.set! j z)
  for i in [0:rows] do T := T.modify i (·.set! n b[i]!)
  let mut basis : Array Nat := (Array.range rows).map (n + ·)
  -- the cost: minus the sum of the rows of the artificial variables
  let mut cost : Array Rat := Array.replicate (n + 1) 0
  for i in [0:rows] do for j in [0:n + 1] do cost := cost.modify j (· - T[i]![j]!)
  for step in [0:steps] do
    if cost[n]! == 0 then break
    -- the entering variable: the steepest, later the first (Bland's rule does not cycle)
    let mut e := n
    let mut best : Rat := 0
    for j in [0:n] do
      if cost[j]! < best then
        e := j
        best := cost[j]!
        if step > 400 then break
    if e == n then return none
    let mut l := rows
    let mut ratio : Rat := 0
    for i in [0:rows] do
      let a := T[i]![e]!
      if a > 0 then
        let q := T[i]![n]! / a
        if l == rows || q < ratio || (q == ratio && basis[i]! < basis[l]!) then
          l := i
          ratio := q
    if l == rows then return none
    let a := T[l]![e]!
    let pivot := T[l]!.map (· / a)
    T := T.set! l pivot
    for i in [0:rows] do
      if i != l then
        let f := T[i]![e]!
        if f != 0 then T := T.modify i fun r => r.zipWith (fun x p => if p == 0 then x else x - f * p) pivot
    let f := cost[e]!
    cost := cost.zipWith (fun x p => if p == 0 then x else x - f * p) pivot
    basis := basis.set! l e
  if cost[n]! != 0 then return none
  let mut out := Array.replicate n (0 : Rat)
  for i in [0:rows] do if basis[i]! < n then out := out.set! basis[i]! T[i]![n]!
  return some out

/-- A certificate from these columns. -/
def solve (cols : Array Column) : Option (List (Nat × List Nat)) := Id.run do
  let cols := prune cols
  unless cols.any (fun c => c.poly.any fun (m, z) => m.isEmpty && z < 0) do return none
  let mut index : Std.HashMap Mono Nat := {([], 0)}
  for c in cols do for (m, _) in c.poly do
    unless index.contains m do index := index.insert m index.size
  let sparse := cols.map fun c => (c.poly.map fun (m, z) => (index[m]!, if m.isEmpty then -(z : Rat) else z)).toArray
  let b := (Array.replicate index.size (0 : Rat)).set! 0 1
  let some x := simplex index.size sparse b | return none
  let den := x.foldl (fun d q => Nat.lcm d q.den) 1
  let mut out := []
  for (q, j) in x.zipIdx do
    if q != 0 then out := ((q * den).num.toNat, cols[j]!.facts) :: out
  return some out

/-- The facts `ps`, the first of them the one to refute (the negation of what is to be shown); `atom i`: the number of the fact `0 ≤ atom i`, if it is one.
`wide`: how many of the facts are also multiplied with one another. -/
def certificate (ps : Array P) (atomFact : Nat → Option Nat) (rounds : Nat := 3) (most : Nat := 700) : Option (List (Nat × List Nat)) := Id.run do
  let single : Array Column := ps.zipIdx.map fun (p, i) => ⟨p, [i]⟩
  if let some c := solve single then return some c
  let isAtom (p : P) : Bool := match p with | [([_], 1)] => true | _ => false
  -- the bounds of a machine number help one by one only
  let compound := single.filter fun c => !isAtom c.poly && c.poly.all fun (_, z) => z.natAbs < 2 ^ 100
  let mut base := #[⟨[([], 1)], []⟩] ++ compound
  for i in [0:compound.size] do for j in [i:compound.size] do
    let (a, b) := (compound[i]!, compound[j]!)
    base := base.push ⟨P.mul a.poly b.poly, a.facts ++ b.facts⟩
  let mut known : Std.HashSet Mono := {[]}
  for (m, _) in ps[0]! do known := known.insert m
  let mut cols := single
  let mut seen : Std.HashSet (List Nat) := {}
  for c in single do seen := seen.insert c.facts
  for _ in [0:rounds] do
    let targets := known.toArray
    for c in base do
      if cols.size ≥ most then break
      for (t, _) in c.poly do
        for μ in targets do
          let some m := quotient? μ t | continue
          let some extra := m.mapM atomFact | continue
          let facts := (extra ++ c.facts).mergeSort
          if seen.contains facts then continue
          seen := seen.insert facts
          let p := P.mulTerm m 1 c.poly
          cols := cols.push ⟨p, facts⟩
          for (m, _) in p do known := known.insert m
    if let some c := solve cols then return some c
  return none

end TvmLean.Books.Search
