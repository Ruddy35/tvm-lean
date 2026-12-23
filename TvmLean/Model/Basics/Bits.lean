import TvmLean.Model.Basics.Bytes

/-!
# `bitsToNat` and `natToBits` for compiled code

`bitsToNat` shifts its accumulator by one bit for every bit: from 64 bits on, and in every `<<<` on `Nat`, an operation
on big integers with an allocation. `natToBits` shifts the whole number once for every bit. The compiled forms work on
chunks of 60 bits, which are small numbers, and join them with one big operation each.

The `csimp` lemmas (`bitsToNat_eq_compiled`, `natToBits_eq_compiled`) make the compiler use them in the modules that import
this one; the kernel and the proofs do not see them.
-/

namespace TvmLean.Compiled

/-! ## Bits to a number -/

/-- `acc` followed by the `n` bits of `bs` from `i` on. -/
def bitsChunk (bs : BitString) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, i, acc => bitsChunk bs n (i + 1) (if bs[i]! then acc + acc + 1 else acc + acc)

/-- `acc` followed by `k` chunks of 60 bits from `i` on. -/
def bitsChunks (bs : BitString) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, i, acc => bitsChunks bs k (i + 60) (acc <<< 60 + bitsChunk bs 60 i 0)

def bitsToNat (bs : BitString) : Nat :=
  let n := bs.size
  if n ≤ 60 then bitsChunk bs n 0 0 else bitsChunks bs (n / 60) (n % 60) (bitsChunk bs (n % 60) 0 0)

theorem bitsChunk_acc (bs : BitString) (n i acc : Nat) : bitsChunk bs n i acc = acc * 2 ^ n + bitsChunk bs n i 0 := by
  induction n generalizing i acc with
  | zero => simp [bitsChunk]
  | succ n ih =>
    rw [bitsChunk, bitsChunk, ih, ih _ (if bs[i]! then 0 + 0 + 1 else 0 + 0), Nat.pow_succ]
    split
    · rw [← Nat.add_assoc, show (acc + acc + 1) = acc * 2 + 1 by omega, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 2]
    · rw [show (acc + acc) = acc * 2 by omega, Nat.mul_assoc, Nat.mul_comm 2]
      simp

theorem bitsChunk_add (bs : BitString) (m n i acc : Nat) :
    bitsChunk bs (m + n) i acc = bitsChunk bs n (i + m) (bitsChunk bs m i acc) := by
  induction m generalizing i acc with
  | zero => simp [bitsChunk]
  | succ m ih => rw [Nat.succ_add, bitsChunk, ih, bitsChunk, Nat.add_right_comm, Nat.add_assoc]

theorem bitsChunks_eq (bs : BitString) (k i acc : Nat) : bitsChunks bs k i acc = bitsChunk bs (60 * k) i acc := by
  induction k generalizing i acc with
  | zero => rfl
  | succ k ih =>
    rw [bitsChunks, ih, Nat.mul_succ, Nat.add_comm (60 * k), bitsChunk_add, Nat.shiftLeft_eq, ← bitsChunk_acc]

theorem foldl_drop_eq_bitsChunk (bs : BitString) (n i acc : Nat) (h : i + n = bs.size) :
    (bs.toList.drop i).foldl (fun acc b => (acc <<< 1) + (if b then 1 else 0)) acc = bitsChunk bs n i acc := by
  induction n generalizing i acc with
  | zero => rw [List.drop_eq_nil_of_le (by simp; omega)]; rfl
  | succ n ih =>
    have hi : i < bs.toList.length := by simp; omega
    rw [List.drop_eq_getElem_cons hi, List.foldl_cons, ih _ _ (by omega), bitsChunk,
      show bs[i]! = bs.toList[i] by simp [getElem!_pos bs i (by omega)], Nat.shiftLeft_eq]
    congr 1
    split <;> omega

@[csimp] theorem bitsToNat_eq_compiled : @TvmLean.bitsToNat = @bitsToNat := by
  funext bs
  have h : TvmLean.bitsToNat bs = bitsChunk bs bs.size 0 0 := by
    rw [TvmLean.bitsToNat, ← Array.foldl_toList, ← foldl_drop_eq_bitsChunk bs bs.size 0 0 (by omega), List.drop_zero]
  rw [h, bitsToNat]
  split
  · rfl
  · rw [bitsChunks_eq]
    conv => lhs; rw [← Nat.mod_add_div bs.size 60, bitsChunk_add, Nat.zero_add]

/-! ## A number to bits -/

/-- 2^60, the base of the chunks: a constant of the module, for the compiler makes a literal above 2^32 from its text at
every use. -/
@[noinline] def chunkBase : Nat := 1152921504606846976

/-- `a` followed by the lowest `m` bits of `w`, the highest first (`Nat.testBit`, in a line). -/
def pushBits (w : Nat) : Nat → Array Bool → Array Bool
  | 0, a => a
  | m + 1, a => pushBits w m (a.push (1 &&& (w >>> m) != 0))

/-- `a` followed by the lowest `60 * k` bits of `n`, the highest first. -/
def pushChunks (n : Nat) : Nat → Array Bool → Array Bool
  | 0, a => a
  | k + 1, a => pushChunks n k (pushBits ((n >>> (60 * k)) % chunkBase) 60 a)

def natToBits (n bits : Nat) : BitString :=
  let a := Array.mkEmpty bits
  if n < chunkBase then pushBits n bits a
  else pushChunks n (bits / 60) (pushBits ((n >>> (60 * (bits / 60))) % chunkBase) (bits % 60) a)

theorem pushBits_succ (w m : Nat) (a : Array Bool) : pushBits w (m + 1) a = pushBits w m (a.push (w.testBit m)) := rfl

theorem pushBits_add (w m k : Nat) (a : Array Bool) :
    pushBits w (m + k) a = pushBits w k (pushBits (w >>> k) m a) := by
  induction m generalizing a with
  | zero => simp [pushBits]
  | succ m ih => rw [Nat.succ_add, pushBits_succ, ih, pushBits_succ, Nat.testBit_shiftRight, Nat.add_comm k m]

theorem pushBits_congr (w w' m : Nat) (a : Array Bool) (h : ∀ i < m, w.testBit i = w'.testBit i) :
    pushBits w m a = pushBits w' m a := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => rw [pushBits_succ, pushBits_succ, ih _ fun i hi => h i (by omega), h m (by omega)]

theorem pushBits_mod (w m : Nat) (a : Array Bool) (h : m ≤ 60) :
    pushBits (w % chunkBase) m a = pushBits w m a :=
  pushBits_congr _ _ _ _ fun i hi => by
    rw [show chunkBase = 2 ^ 60 from rfl, Nat.testBit_mod_two_pow]
    simp; omega

theorem pushChunks_eq (n k : Nat) (a : Array Bool) : pushChunks n k a = pushBits n (60 * k) a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [pushChunks, ih, pushBits_mod _ _ _ (Nat.le_refl _), Nat.mul_succ, Nat.add_comm (60 * k), pushBits_add]

theorem pushBits_toList (w m : Nat) (a : Array Bool) :
    (pushBits w m a).toList = a.toList ++ (List.range m).map fun i => w.testBit (m - 1 - i) := by
  induction m generalizing a with
  | zero => simp [pushBits]
  | succ m ih =>
    rw [pushBits_succ, ih, List.range_succ_eq_map]
    simp only [Array.toList_push, List.append_assoc, List.map_cons, List.map_map, List.singleton_append]
    congr 2
    apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    congr 1; omega

@[csimp] theorem natToBits_eq_compiled : @TvmLean.natToBits = @natToBits := by
  funext n bits
  have h : TvmLean.natToBits n bits = pushBits n bits #[] := by
    apply Array.ext'
    rw [pushBits_toList]
    apply List.ext_getElem <;> simp [TvmLean.natToBits]
  rw [h, natToBits]
  simp only [Array.mkEmpty_eq]
  split
  · rfl
  · rw [pushChunks_eq, pushBits_mod _ _ _ (by omega)]
    conv => lhs; rw [← Nat.mod_add_div bits 60, pushBits_add]

end TvmLean.Compiled
