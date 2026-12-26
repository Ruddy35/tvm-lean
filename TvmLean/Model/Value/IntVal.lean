import TvmLean.Model.Error.Excno

namespace TvmLean

inductive IntVal : Type
  | nan
  | num (n : Int)
  deriving DecidableEq, Repr

def IntVal.isValid : IntVal → Bool
  | .nan => false
  | .num _ => true

def IntVal.signedFits257 : IntVal → Bool
  | .nan => false
  | .num n =>
      -- [-2^256, 2^256)
      let lo : Int := -((2 : Int) ^ (256 : Nat))
      let hi : Int := (2 : Int) ^ (256 : Nat)
      decide (lo ≤ n ∧ n < hi)

def IntVal.add (x y : IntVal) : IntVal :=
  match x, y with
  | .num a, .num b => .num (a + b)
  | _, _ => .nan

def IntVal.sub (x y : IntVal) : IntVal :=
  match x, y with
  | .num a, .num b => .num (a - b)
  | _, _ => .nan

def IntVal.mul (x y : IntVal) : IntVal :=
  match x, y with
  | .num a, .num b => .num (a * b)
  | _, _ => .nan

def IntVal.min (x y : IntVal) : IntVal :=
  match x, y with
  | .num a, .num b => .num (if a ≤ b then a else b)
  | _, _ => .nan

def IntVal.inc (x : IntVal) : IntVal :=
  x.add (.num 1)

def IntVal.dec (x : IntVal) : IntVal :=
  x.sub (.num 1)

def IntVal.equalResult (x y : IntVal) : IntVal :=
  match x, y with
  | .num a, .num b => if a = b then .num (-1) else .num 0
  | _, _ => .nan

def IntVal.toBool? (x : IntVal) : Except Excno Bool :=
  match x with
  | .nan => .error .intOv
  | .num n => .ok (n ≠ 0)

/-- C++ `RefInt256 << shift` (refint.cpp:152, `AnyIntView::lshift_any`, bigint.hpp:1611) applied to
NaN, which is a BigInt of no words. A shift of whole words (`shift / 52` of them, at most 5) adds
zero words and makes the value a valid 0; a shorter shift leaves no words (NaN), a longer one
does not fit (NaN). -/
def IntVal.nanLshiftCpp (shift : Nat) : IntVal :=
  if 52 ≤ shift ∧ shift ≤ 311 then .num 0 else .nan

/-- C++ `RefInt256 >> shift` (refint.cpp:157, `AnyIntView::rshift_any`, bigint.hpp:1544) applied to
NaN, and `rshift(shift, round_mode)` (bigint.hpp:453): rounding down (-1), to nearest (0) or up (1).
A shift by 0 keeps NaN; up to 12 bits (`word_bits - word_shift`) the result is built from no words:
0; a longer shift gives the result for the sign of the value, and the sign of NaN is `0x80000000`
(`sgn`, bigint.hpp:281), negative: -1 rounding down, 0 otherwise. -/
def IntVal.nanRshiftCpp (shift : Nat) (roundMode : Int := -1) : IntVal :=
  if shift = 0 then .nan else if shift ≤ 12 then .num 0 else if roundMode < 0 then .num (-1) else .num 0

/-- C++ `x & y` (`log_op_any` with `LogOpAnd`, bigint.hpp:845) when `x` or `y` is NaN: an operand 0
(one zero word) makes the result 0, any other gives NaN. -/
def IntVal.nanAndCpp (x y : IntVal) : IntVal :=
  if x = .num 0 ∨ y = .num 0 then .num 0 else .nan

/-- C++ `x | y` (`log_op_any` with `LogOpOr`) when `x` or `y` is NaN: an operand -1 makes the
result -1, any other gives NaN. -/
def IntVal.nanOrCpp (x y : IntVal) : IntVal :=
  if x = .num (-1) ∨ y = .num (-1) then .num (-1) else .nan

/-- Whether `n` is written in at most `k` digits of C++ `BigInt256`: base 2^52, each digit in
[-2^51, 2^51) (`BigIntInfo`, bigint.hpp:44-52; `normalize`, 706-734). -/
def bigIntFitsWords (n : Int) (k : Nat) : Bool :=
  let half : Int := 2 ^ 51 * ((2 ^ (52 * k) - 1) / (2 ^ 52 - 1))
  decide (-half ≤ n ∧ n + half < 2 ^ (52 * k))

/-- The digits of `n` in C++ `BigInt256` (`size()` of a normalized number), at most 5 for a 257-bit
integer. -/
def bigIntWords (n : Int) : Nat :=
  if bigIntFitsWords n 1 then 1 else if bigIntFitsWords n 2 then 2
  else if bigIntFitsWords n 3 then 3 else if bigIntFitsWords n 4 then 4 else 5

/-- Whether C++ loses the result `r` of `x & y`, `x | y` or `x ^ y` (`log_op_any`, bigint.hpp:845-946).
The result is built in `x`; if `x` has fewer digits than `y`, a result that needs more digits than `y`
is lost (`if (cz) return invalidate_bool()`, 938-941), e.g. that of `-2 ^ -(2^103 + 1)`. With at least as
many digits in `x` the digit is added (892-898). -/
def logOpLost (x y r : Int) : Bool :=
  decide (bigIntWords x < bigIntWords y ∧ bigIntWords y < bigIntWords r)

/-- C++ `x & y`, `x | y`, `x ^ y` of numbers `x` and `y`, `r` the exact result: NaN if C++ loses it, in
every version. -/
def IntVal.logOpCpp (x y r : Int) : IntVal :=
  if logOpLost x y r then .nan else .num r

end TvmLean
