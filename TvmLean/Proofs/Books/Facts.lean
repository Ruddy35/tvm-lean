import TvmLean.Proofs.Exec.Spec.ArithRound
import TvmLean.Proofs.Contracts.StorageData
import TvmLean.Proofs.Engine.RulesMsg

/-!
# What a path knows of its numbers, as facts `0 ≤ x` over the integers

Comparisons of integers and of natural numbers; a rounded division (`divModRound`, the three modes of the TVM) as the integer its product with the
divisor bounds; an amount that fits in `VarUInteger 16`.
-/

namespace TvmLean.Books

variable {a b x y : Int} {m n : Nat}

theorem fact_le (h : a ≤ b) : 0 ≤ b - a := by omega
theorem fact_lt (h : a < b) : 0 ≤ b - a - 1 := by omega
theorem fact_not_le (h : ¬a ≤ b) : 0 ≤ a - b - 1 := by omega
theorem fact_not_lt (h : ¬a < b) : 0 ≤ a - b := by omega
theorem fact_eq (h : a = b) : 0 ≤ b - a := by omega
theorem fact_eq' (h : a = b) : 0 ≤ a - b := by omega
/-- An inequality of two numbers whose order is known is strict. -/
theorem fact_ne (h : ¬a = b) (h1 : 0 ≤ a - b) : 0 ≤ a - b - 1 := by omega
theorem fact_ne' (h : ¬a = b) (h1 : 0 ≤ b - a) : 0 ≤ b - a - 1 := by omega

theorem nat_le (h : m ≤ n) : (Int.ofNat m) ≤ Int.ofNat n := Int.ofNat_le.2 h
theorem nat_lt (h : m < n) : (Int.ofNat m) < Int.ofNat n := Int.ofNat_lt.2 h
theorem nat_not_le (h : ¬m ≤ n) : ¬(Int.ofNat m) ≤ Int.ofNat n := fun h' => h (Int.ofNat_le.1 h')
theorem nat_not_lt (h : ¬m < n) : ¬(Int.ofNat m) < Int.ofNat n := fun h' => h (Int.ofNat_lt.1 h')
theorem nat_eq (h : m = n) : (Int.ofNat m) = Int.ofNat n := congrArg _ h
theorem nat_ne (h : ¬m = n) : ¬(Int.ofNat m) = Int.ofNat n := fun h' => h (Int.ofNat.inj h')
theorem nat_nonneg (n : Nat) : 0 ≤ Int.ofNat n := Int.natCast_nonneg n
theorem toNat_of (h : 0 ≤ x) : Int.ofNat x.toNat = x := Int.toNat_of_nonneg h

theorem of_not_not {p : Prop} (h : ¬¬p) : p := Classical.byContradiction h

/-! ## Division -/

/-- Rounding down: `q * y ≤ x < (q + 1) * y`. -/
theorem div_floor (hy : 0 < y) : (divModRound x y (-1)).1 * y ≤ x ∧ x < (divModRound x y (-1)).1 * y + y := by
  rw [Spec.divModRound_floor x y hy]
  have h1 := Int.emod_add_mul_ediv x y
  have h2 := Int.emod_nonneg x (Int.ne_of_gt hy)
  have h3 := Int.emod_lt_of_pos x hy
  rw [Int.mul_comm] at h1
  dsimp only
  omega

/-- Rounding up: `(q - 1) * y < x ≤ q * y`. -/
theorem div_ceil (hy : 0 < y) : x ≤ (divModRound x y 1).1 * y ∧ (divModRound x y 1).1 * y < x + y := by
  rw [Spec.divModRound_ceil x y hy]
  have h1 := Int.emod_add_mul_ediv (-x) y
  have h2 := Int.emod_nonneg (-x) (Int.ne_of_gt hy)
  have h3 := Int.emod_lt_of_pos (-x) hy
  rw [Int.mul_comm] at h1
  simp only [Int.neg_mul]
  omega

/-- Rounding to the nearest, a half up: `(2 q - 1) * y ≤ 2 x < (2 q + 1) * y`. -/
theorem div_near (hy : 0 < y) : 2 * ((divModRound x y 0).1 * y) ≤ 2 * x + y ∧ 2 * x < 2 * ((divModRound x y 0).1 * y) + y := by
  rw [Spec.divModRound_nearest x y hy]
  have h0 : (0 : Int) < 2 * y := by omega
  have h1 := Int.emod_add_mul_ediv (2 * x + y) (2 * y)
  have h2 := Int.emod_nonneg (2 * x + y) (Int.ne_of_gt h0)
  have h3 := Int.emod_lt_of_pos (2 * x + y) h0
  rw [Int.mul_assoc, Int.mul_comm y] at h1
  dsimp only
  omega

theorem quot_nonneg {q : Int} (hx : 0 ≤ x) (hy : 0 < y) (h : 2 * x < 2 * (q * y) + 2 * y) : 0 ≤ q := by
  rcases (by omega : q < 0 ∨ 0 ≤ q) with hq | hq
  · have h1 : (q + 1) * y ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    rw [Int.add_mul] at h1
    omega
  · exact hq

theorem floor_nonneg (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ (divModRound x y (-1)).1 := quot_nonneg hx hy (by have := div_floor (x := x) hy; omega)
theorem ceil_nonneg (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ (divModRound x y 1).1 := quot_nonneg hx hy (by have := div_ceil (x := x) hy; omega)
theorem near_nonneg (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ (divModRound x y 0).1 := quot_nonneg hx hy (by have := div_near (x := x) hy; omega)

/-- What a division leaves. -/
theorem div_rest (hy : 0 < y) (r : Int) : (divModRound x y r).2 = x - (divModRound x y r).1 * y := by
  have h : ¬y = 0 := by omega
  unfold divModRound
  simp only [h, if_false]
  split
  · rfl
  · split <;> rfl

/-! ## Amounts -/

/-- An amount fits: its length in bytes is below 16. -/
theorem short_iff : (natLenBits n + 7) / 8 < 16 ↔ n < 2 ^ 120 := by
  constructor
  · intro h
    exact Nat.lt_of_lt_of_le (Contracts.Storage.lt_two_pow_natLenBits n) (Nat.pow_le_pow_right (by decide) (by omega))
  · intro h
    have h1 : natLenBits n ≤ 120 := by
      unfold natLenBits
      split
      · omega
      · rename_i h0
        have := (Nat.log2_lt (by simpa using h0)).2 h
        omega
    omega

theorem short_lt (h : (natLenBits n + 7) / 8 < 16) : n < 1329227995784915872903807060280344576 := short_iff.1 h
theorem short_not (h : ¬(natLenBits n + 7) / 8 < 16) : ¬n < 1329227995784915872903807060280344576 := fun h' => h (short_iff.2 h')
theorem bytes_lt (h : Engine.bytesLen n < 16) : n < 1329227995784915872903807060280344576 := short_iff.1 h
theorem bytes_not (h : ¬Engine.bytesLen n < 16) : ¬n < 1329227995784915872903807060280344576 := fun h' => h (short_iff.2 h')

theorem flag_ne {p : Prop} [Decidable p] (h : ¬(if p then (-1 : Int) else 0) = 0) : p := by
  by_cases hp : p
  · exact hp
  · simp [hp] at h
theorem flag_eq {p : Prop} [Decidable p] (h : (if p then (-1 : Int) else 0) = 0) : ¬p := by
  intro hp; simp [hp] at h

/-- A number of `n` bits (`m` is `2 ^ n - 1`). -/
theorem read_le (s : Slice) (n : Nat) {m : Nat} (h : 2 ^ n = m + 1) : 0 ≤ Int.ofNat m - Int.ofNat (bitsToNat (s.readBits n)) := by
  have h1 := bitsToNat_lt (s.readBits n)
  have h2 : (s.readBits n).size ≤ n := by simp only [Slice.readBits, Array.size_extract]; omega
  have h3 := Nat.pow_le_pow_right (show 0 < 2 by decide) h2
  have : bitsToNat (s.readBits n) ≤ m := by omega
  simp only [Int.ofNat_eq_natCast]
  omega

/-- One bit read with a sign. -/
theorem signed_bit (s : Slice) : bitsToIntSignedTwos (s.readBits 1) = -Int.ofNat (bitsToNat (s.readBits 1)) := by
  have h : (s.readBits 1).size ≤ 1 := by simp only [Slice.readBits, Array.size_extract]; omega
  generalize s.readBits 1 = b at h
  obtain ⟨l⟩ := b
  match l, h with
  | [], _ => rfl
  | [true], _ => rfl
  | [false], _ => rfl

end TvmLean.Books
