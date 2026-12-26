import Tests.Harness.Registry

/-!
# Integers at the borders of the digits of C++

`BigInt256` (`common/bigint.hpp`) holds a number in digits of 52 bits from -2^51 to 2^51 and has branches of its own where a number
is at the edge of a digit: 2^51, 2^103, 2^155, 2^207 (the digit above is 1, the one below -2^51), the powers next to them, a quotient
of numbers of several digits that is half-way. The numbers of the suites rarely lie there (`docs/audit/coverage-cpp.md`; finding 6 of
`docs/audit/reading.md` was found there). Here the stack of integers of one of the suite's own cases gets such numbers, whatever the
instruction does with them.
-/

namespace Tests.Gen.Digits

open TvmLean

private abbrev G := StateM StdGen

private def nat (lo hi : Nat) : G Nat := fun rng => randNat rng lo hi
private def pick (xs : Array Nat) : G Nat := return xs[(← nat 0 (xs.size - 1))]?.getD 0

private def edges : Array Nat := #[51, 52, 53, 103, 104, 105, 155, 156, 157, 207, 208, 209, 255, 256]

/-- A sum of a power of two at an edge, maybe another one, and a small number; or a small number, or an edge itself (a shift). -/
private def number : G Int := do
  let small : G Int := return Int.ofNat (← nat 0 4) - 2
  let power : G Int := return (if (← nat 0 1) = 0 then 1 else -1) * (2 : Int) ^ (← pick edges)
  let v ← match ← nat 0 9 with
    | 0 => small
    | 1 | 2 => pure <| Int.ofNat (← pick (edges ++ #[0, 1, 50, 102, 154, 206, 254, 257]))
    | 3 | 4 | 5 => pure <| (← power) + (← small)
    | 6 | 7 => pure <| (← power) + (← power) + (← small)
    | _ => pure <| Int.ofNat (← nat 0 (2 ^ (← pick edges))) * (if (← nat 0 1) = 0 then 1 else -1)
  return if -(2 : Int) ^ 256 ≤ v && v < 2 ^ 256 then v else v / 2 ^ 2

/-- The numbers for a stack of `n`: in a third of the cases the last `y` is even and one before it `q y + y / 2`, a quotient half-way,
or next to it. -/
private def numbers (n : Nat) : G (Array Int) := do
  let mut out := #[]
  for _ in [0:n] do out := out.push (← number)
  if n ≥ 2 && (← nat 0 2) = 0 then
    let y := 2 * (← number)
    let q := Int.ofNat (← nat 0 6) - 3
    let x := q * y + y / 2 + (Int.ofNat (← nat 0 2) - 1)
    if x.natAbs < 2 ^ 256 && y.natAbs < 2 ^ 256 then
      out := (out.set! (n - 1) y).set! (n - 2) x
      -- `MULDIV` and its kind: `x · 1 / y`, and `x · z / (y z)`
      if n ≥ 3 && (← nat 0 1) = 0 then out := (out.set! (n - 2) 1).set! (n - 3) x
  return out

private def isInts (c : OracleCase) : Bool :=
  c.codeCell?.isNone && c.program.size == 1 && c.initC7.isEmpty && !c.initStack.isEmpty && c.initStack.size ≤ 6 &&
    c.initStack.all fun v => match v with | .int (.num _) => true | _ => false

/-- `count` cases for a suite that has a case with only integers on the stack (the longest stack of the first twenty). -/
def casesOf (own : Array OracleCase) (count : Nat := 16) (seed : Nat := 7) : Array OracleCase := Id.run do
  let bases := (own.filter isInts).extract 0 20
  let some base := bases.foldl (fun b? c => match b? with
      | some (b : OracleCase) => some (if c.initStack.size > b.initStack.size then c else b)
      | none => some c) none | return #[]
  let mut rng := mkStdGen (seed + base.instr.name.hash.toNat % 100000)
  let mut out := #[]
  for i in [0:count] do
    let (xs, r) := (numbers base.initStack.size).run rng
    rng := r
    out := out.push { base with name := s!"oracle/digits{i}", initStack := xs.map fun x => .int (.num x), gasLimits := {} }
  return out

end Tests.Gen.Digits
