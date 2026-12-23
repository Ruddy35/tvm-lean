import TvmLean.Proofs.Check.Layout

/-!
# Flags of a contract: `AND`, `OR` of numbers that are `-1` or `0`, an integer read back

`AND`, `OR`, `XOR` leave `(BitVec.ofInt 257 x &&& BitVec.ofInt 257 y).toInt`. A contract uses them for conditions, one side
mostly known on a path: `flagAnd`, `flagOr`, `flagXor` (simp procedures of every step) give the other side for `-1 & y`, `0 | y`,
`0 ^ y`, `0` for `0 & y`, `-1` for `-1 | y`, `-y - 1` for `-1 ^ y`, and the number of two literals, so that the branches they decide are
decided. `signedField`: a field written as `x` in two's complement and read back is `x`, if the hypotheses say it fits;
`signedBits`, `signedValue`: literal bits read as a signed number.
-/

namespace TvmLean.Check

open Lean Meta Elab Tactic

set_option exponentiation.threshold 300

theorem ofInt257_toInt {y : Int} (h : -115792089237316195423570985008687907853269984665640564039457584007913129639936 ≤ y ∧
    y < 115792089237316195423570985008687907853269984665640564039457584007913129639936) : (BitVec.ofInt 257 y).toInt = y := by
  have e : (2 : Int) ^ (257 - 1) = 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by simp
  exact BitVec.toInt_ofInt_eq_self (by decide) (by rw [e]; exact h.1) (by rw [e]; exact h.2)

theorem ofInt257_neg_one : BitVec.ofInt 257 (-1) = BitVec.allOnes 257 := by decide

theorem and_neg_one_left (y : Int) : BitVec.ofInt 257 (-1) &&& BitVec.ofInt 257 y = BitVec.ofInt 257 y := by
  rw [ofInt257_neg_one, BitVec.allOnes_and]
theorem and_neg_one_right (y : Int) : BitVec.ofInt 257 y &&& BitVec.ofInt 257 (-1) = BitVec.ofInt 257 y := by
  rw [ofInt257_neg_one, BitVec.and_allOnes]
theorem and_zero_left (y : Int) : (BitVec.ofInt 257 0 &&& BitVec.ofInt 257 y).toInt = 0 := by simp
theorem and_zero_right (y : Int) : (BitVec.ofInt 257 y &&& BitVec.ofInt 257 0).toInt = 0 := by simp
theorem or_zero_left (y : Int) : BitVec.ofInt 257 0 ||| BitVec.ofInt 257 y = BitVec.ofInt 257 y := by simp
theorem or_zero_right (y : Int) : BitVec.ofInt 257 y ||| BitVec.ofInt 257 0 = BitVec.ofInt 257 y := by simp
theorem or_neg_one_left (y : Int) : (BitVec.ofInt 257 (-1) ||| BitVec.ofInt 257 y).toInt = -1 := by
  rw [ofInt257_neg_one, BitVec.allOnes_or]; decide
theorem or_neg_one_right (y : Int) : (BitVec.ofInt 257 y ||| BitVec.ofInt 257 (-1)).toInt = -1 := by
  rw [ofInt257_neg_one, BitVec.or_allOnes]; decide
theorem xor_zero_left (y : Int) : BitVec.ofInt 257 0 ^^^ BitVec.ofInt 257 y = BitVec.ofInt 257 y := by simp
theorem xor_zero_right (y : Int) : BitVec.ofInt 257 y ^^^ BitVec.ofInt 257 0 = BitVec.ofInt 257 y := by simp

/-- `(BitVec.ofInt 257 x op BitVec.ofInt 257 y)`: `x` and `y`. -/
def bitArgs? (e : Expr) : Option (Expr × Expr) := do
  guard (e.isAppOfArity ``BitVec.toInt 2)
  let r := e.appArg!
  guard (r.getAppNumArgs == 6)
  let a := r.getArg! 4
  let b := r.getArg! 5
  guard (a.isAppOfArity ``BitVec.ofInt 2 && b.isAppOfArity ``BitVec.ofInt 2 && (a.getArg! 0).nat? == some 257)
  return (a.appArg!, b.appArg!)

/-- The step for `e`, an operation on `x` and `y`: a literal for two literals; by `keep` (`op = BitVec.ofInt 257 z`: the
number `z`, within 257 bits) and `const` (a number) for the literals one side is. -/
def flagStep (e : Expr) (op : BitVec 257 → BitVec 257 → BitVec 257) (keep const : Int → Bool → Option Name) : SimpM Simp.Step := do
  let some (x, y) := bitArgs? e | return .continue
  let x? ← getIntValue? x
  let y? ← getIntValue? y
  if let (some a, some b) := (x?, y?) then
    let v := toExpr (op (BitVec.ofInt 257 a) (BitVec.ofInt 257 b)).toInt
    return .done { expr := v, proof? := some (← mkDecideProof (← mkEq e v)) }
  for (lit?, left, other) in [(x?, true, y), (y?, false, x)] do
    let some v := lit? | continue
    if let some n := const v left then
      let pf := mkApp (mkConst n) other
      let some (_, _, rhs) := (← inferType pf).eq? | return .continue
      return .done { expr := rhs, proof? := some pf }
    if let some n := keep v left then
      let lo := mkIntLit (-(2 : Int) ^ 256)
      let hi := mkIntLit ((2 : Int) ^ 256)
      let some h1 ← omegaLinked? (← mkAppM ``LE.le #[lo, other]) | return .continue
      let some h2 ← omegaLinked? (← mkAppM ``LT.lt #[other, hi]) | return .continue
      let f ← withLocalDeclD `x (← inferType e.appArg!) fun z => mkLambdaFVars #[z] (mkApp e.appFn! z)
      let pf ← mkEqTrans (← mkCongrArg f (mkApp (mkConst n) other)) (mkApp2 (mkConst ``ofInt257_toInt) other (← mkAppM ``And.intro #[h1, h2]))
      return .done { expr := other, proof? := some pf }
  return .continue

simproc [check_run_simp, check_close] flagAnd (BitVec.toInt (@HAnd.hAnd _ _ _ _ _ _)) := fun e => orLeave do
  flagStep e (· &&& ·) (fun v l => if v == -1 then some (if l then ``and_neg_one_left else ``and_neg_one_right) else none)
    (fun v l => if v == 0 then some (if l then ``and_zero_left else ``and_zero_right) else none)

simproc [check_run_simp, check_close] flagOr (BitVec.toInt (@HOr.hOr _ _ _ _ _ _)) := fun e => orLeave do
  flagStep e (· ||| ·) (fun v l => if v == 0 then some (if l then ``or_zero_left else ``or_zero_right) else none)
    (fun v l => if v == -1 then some (if l then ``or_neg_one_left else ``or_neg_one_right) else none)

simproc [check_run_simp, check_close] flagXor (BitVec.toInt (@HXor.hXor _ _ _ _ _ _)) := fun e => orLeave do
  flagStep e (· ^^^ ·) (fun v l => if v == 0 then some (if l then ``xor_zero_left else ``xor_zero_right) else none) (fun _ _ => none)

/-- An integer field read back: the integer, if the hypotheses say that it fits. -/
simproc [check_run_simp, check_close] signedField (bitsToIntSignedTwos (twosBits _ _)) := fun e => do
  let t := e.appArg!
  let x := t.getArg! 0
  let some n ← getNatValue? (t.getArg! 1) | return .continue
  if n == 0 then return .continue
  try
    let p1 ← mkAppM ``LE.le #[mkIntLit (-(2 : Int) ^ (n - 1)), x]
    let p2 ← mkAppM ``LT.lt #[x, mkIntLit ((2 : Int) ^ (n - 1))]
    let some h1 ← omegaLinked? p1 | return .continue
    let some h2 ← omegaLinked? p2 | return .continue
    let pf ← mkAppM ``Layout.bitsToIntSignedTwos_twosBits #[x, t.getArg! 1, ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, t.getArg! 1])]
    let .forallE _ q1 _ _ ← whnfR (← inferType pf) | return .continue
    let pf := mkApp pf (← mkExpectedTypeHint h1 q1)
    let .forallE _ q2 _ _ ← whnfR (← inferType pf) | return .continue
    return .done { expr := x, proof? := some (mkApp pf (← mkExpectedTypeHint h2 q2)) }
  catch _ => return .continue

/-- The signed number of literal bits. -/
def signedLit (e : Expr) : SimpM Simp.Step := do
  let some l := litArray? e.appArg! | return .continue
  unless l.length ≤ 257 && Exec.isClosed e do return .continue
  let v ← l.foldlM (init := ((0 : Int), true)) fun (v, first) b => do
    match (← whnfR b).constName? with
    | some ``Bool.true => return (if first then -1 else 2 * v + 1, false)
    | some ``Bool.false => return (if first then 0 else 2 * v, false)
    | _ => throwError "signedLit: no literal"
  let v := toExpr v.1
  return .done { expr := v, proof? := some (← mkDecideProof (← mkEq e v)) }

simproc [check_run_simp, check_close] signedBits (bitsToIntSignedTwos _) := fun e => orLeave (signedLit e)
simproc [check_run_simp, check_close] signedValue (Spec.loadIntValue false _) := fun e => orLeave (signedLit e)

section
example (y : Int) (h1 : -1 ≤ y) (h2 : y < 1) : (BitVec.ofInt 257 (-1) &&& BitVec.ofInt 257 (-y - 1)).toInt = 0 → y = -1 := by
  simp only [flagAnd]
  omega
example : (BitVec.ofInt 257 (-1) &&& BitVec.ofInt 257 0).toInt = 0 := by simp only [flagAnd]
example : (BitVec.ofInt 257 (-1) ||| BitVec.ofInt 257 0).toInt = -1 := by simp only [flagOr]
example : Spec.loadIntValue false #[false] = 0 := by simp only [signedValue]
example : bitsToIntSignedTwos #[true, false, true] = -3 := by simp only [signedBits]
example (x : Int) (h1 : -2 ^ 0 ≤ x) (h2 : x < 2 ^ 0) : bitsToIntSignedTwos (twosBits x 1) = x := by simp only [signedField]
end

end TvmLean.Check
