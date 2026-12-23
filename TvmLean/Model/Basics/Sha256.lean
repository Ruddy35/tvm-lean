import TvmLean.Model.Basics.Bytes

/-!
# SHA-256 for compiled code

The model's `sha256Digest` (`Bytes.lean`) is written for reading: words in arrays (`w`, `h`), loops over lists of indices.
Compiled, it takes about a hundred times what the arithmetic takes, and it is nine tenths of the time of the model on a real
transaction (the hash of every cell loaded). `digest` computes the same function with the words in the fields of structures
(`St`, `W16`: unboxed), sixteen rounds in a line and the schedule sixteen words at a time.

`sha256Digest_eq_digest` proves the two equal; as a `csimp` lemma it makes the compiler use `digest` wherever `sha256Digest`
is called in a module that imports this one. Nothing changes for the kernel and the proofs.

The proof: the loops of the model as left folds (`digest_loops`); the array `w` of a block satisfies the recurrence of the
schedule (`mExt_spec`), so `W16.next` gives its next sixteen words (`W16.At`); the fold of the rounds is `rounds16` four times.
-/

namespace TvmLean.Sha256C

/-! ## The function -/

/-- The working variables of the rounds; also the hash state. -/
structure St where
  (a b c d e f g h : UInt32)

/-- Sixteen words: a block, or sixteen successive words of its schedule, or sixteen round constants. -/
structure W16 where
  (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32)

@[inline] def bsig0 (x : UInt32) : UInt32 :=
  ((x >>> 2) ||| (x <<< 30)) ^^^ ((x >>> 13) ||| (x <<< 19)) ^^^ ((x >>> 22) ||| (x <<< 10))
@[inline] def bsig1 (x : UInt32) : UInt32 :=
  ((x >>> 6) ||| (x <<< 26)) ^^^ ((x >>> 11) ||| (x <<< 21)) ^^^ ((x >>> 25) ||| (x <<< 7))
@[inline] def ssig0 (x : UInt32) : UInt32 := ((x >>> 7) ||| (x <<< 25)) ^^^ ((x >>> 18) ||| (x <<< 14)) ^^^ (x >>> 3)
@[inline] def ssig1 (x : UInt32) : UInt32 := ((x >>> 17) ||| (x <<< 15)) ^^^ ((x >>> 19) ||| (x <<< 13)) ^^^ (x >>> 10)

/-- A round with constant `k` and schedule word `w`. -/
@[inline] def round (s : St) (k w : UInt32) : St :=
  let t1 := s.h + bsig1 s.e + ((s.e &&& s.f) ^^^ ((~~~s.e) &&& s.g)) + k + w
  let t2 := bsig0 s.a + ((s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c))
  ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

/-- Sixteen rounds. -/
def rounds16 (s : St) (k w : W16) : St :=
  let s := round s k.w0 w.w0
  let s := round s k.w1 w.w1
  let s := round s k.w2 w.w2
  let s := round s k.w3 w.w3
  let s := round s k.w4 w.w4
  let s := round s k.w5 w.w5
  let s := round s k.w6 w.w6
  let s := round s k.w7 w.w7
  let s := round s k.w8 w.w8
  let s := round s k.w9 w.w9
  let s := round s k.w10 w.w10
  let s := round s k.w11 w.w11
  let s := round s k.w12 w.w12
  let s := round s k.w13 w.w13
  let s := round s k.w14 w.w14
  let s := round s k.w15 w.w15
  s

/-- A word of the schedule from the words 16, 15, 7 and 2 before it. -/
@[inline] def ext (w16 w15 w7 w2 : UInt32) : UInt32 := w16 + ssig0 w15 + w7 + ssig1 w2

/-- The sixteen words of the schedule after `w`. -/
def W16.next (w : W16) : W16 :=
  let x0 := ext w.w0 w.w1 w.w9 w.w14
  let x1 := ext w.w1 w.w2 w.w10 w.w15
  let x2 := ext w.w2 w.w3 w.w11 x0
  let x3 := ext w.w3 w.w4 w.w12 x1
  let x4 := ext w.w4 w.w5 w.w13 x2
  let x5 := ext w.w5 w.w6 w.w14 x3
  let x6 := ext w.w6 w.w7 w.w15 x4
  let x7 := ext w.w7 w.w8 x0 x5
  let x8 := ext w.w8 w.w9 x1 x6
  let x9 := ext w.w9 w.w10 x2 x7
  let x10 := ext w.w10 w.w11 x3 x8
  let x11 := ext w.w11 w.w12 x4 x9
  let x12 := ext w.w12 w.w13 x5 x10
  let x13 := ext w.w13 w.w14 x6 x11
  let x14 := ext w.w14 w.w15 x7 x12
  let x15 := ext w.w15 x0 x8 x13
  ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩

def K0 : W16 :=
  ⟨0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
   0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174⟩
def K1 : W16 :=
  ⟨0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967⟩
def K2 : W16 :=
  ⟨0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
   0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070⟩
def K3 : W16 :=
  ⟨0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
   0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2⟩

/-- The hash state after the block `w`. -/
def compress (s : St) (w : W16) : St :=
  let r := rounds16 s K0 w
  let w := w.next
  let r := rounds16 r K1 w
  let w := w.next
  let r := rounds16 r K2 w
  let w := w.next
  let r := rounds16 r K3 w
  ⟨s.a + r.a, s.b + r.b, s.c + r.c, s.d + r.d, s.e + r.e, s.f + r.f, s.g + r.g, s.h + r.h⟩

/-- The big-endian word of `p` at `j`. -/
@[inline] def word (p : ByteArray) (j : Nat) : UInt32 :=
  ((p.get! j).toUInt32 <<< 24) ||| ((p.get! (j + 1)).toUInt32 <<< 16) ||| ((p.get! (j + 2)).toUInt32 <<< 8) |||
    (p.get! (j + 3)).toUInt32

/-- The block of `p` at `j`. -/
def load (p : ByteArray) (j : Nat) : W16 :=
  ⟨word p j, word p (j + 4), word p (j + 8), word p (j + 12), word p (j + 16), word p (j + 20), word p (j + 24), word p (j + 28),
   word p (j + 32), word p (j + 36), word p (j + 40), word p (j + 44), word p (j + 48), word p (j + 52), word p (j + 56), word p (j + 60)⟩

/-- `n` steps `f` at `j`, `j + 64`, ... -/
@[specialize] def loop64 (f : Nat → St → St) : Nat → Nat → St → St
  | 0, _, s => s
  | n + 1, j, s => loop64 f n (j + 64) (f j s)

/-- The hash state after `n` blocks of `p` from `j` on. -/
def blocks (p : ByteArray) (n j : Nat) (s : St) : St := loop64 (fun j s => compress s (load p j)) n j s

def pushZeros : Nat → ByteArray → ByteArray
  | 0, a => a
  | n + 1, a => pushZeros n (a.push 0)

/-- `sha256Pad`. -/
def pad (msg : ByteArray) : ByteArray :=
  let n := msg.size
  let a := pushZeros ((119 - n % 64) % 64) (msg.push 0x80)
  let l := n * 8
  let a := a.push (UInt8.ofNat ((l >>> 56) &&& 0xff))
  let a := a.push (UInt8.ofNat ((l >>> 48) &&& 0xff))
  let a := a.push (UInt8.ofNat ((l >>> 40) &&& 0xff))
  let a := a.push (UInt8.ofNat ((l >>> 32) &&& 0xff))
  let a := a.push (UInt8.ofNat ((l >>> 24) &&& 0xff))
  let a := a.push (UInt8.ofNat ((l >>> 16) &&& 0xff))
  let a := a.push (UInt8.ofNat ((l >>> 8) &&& 0xff))
  let a := a.push (UInt8.ofNat ((l >>> 0) &&& 0xff))
  a

@[inline] def pushWord (a : Array UInt8) (x : UInt32) : Array UInt8 :=
  (((a.push (x >>> 24).toUInt8).push (x >>> 16).toUInt8).push (x >>> 8).toUInt8).push x.toUInt8

def St.bytes (s : St) : Array UInt8 :=
  let a := pushWord (Array.mkEmpty 32) s.a
  let a := pushWord a s.b
  let a := pushWord a s.c
  let a := pushWord a s.d
  let a := pushWord a s.e
  let a := pushWord a s.f
  let a := pushWord a s.g
  pushWord a s.h

def init : St :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

/-- SHA-256 of `msg`. -/
def digestBytes (msg : ByteArray) : Array UInt8 :=
  let p := pad msg
  (blocks p (p.size / 64) 0 init).bytes

/-- SHA-256 of `msg`. -/
def digest (msg : Array UInt8) : Array UInt8 := digestBytes (ByteArray.mk msg)

/-! ## The model's loops as folds -/

/-- The round state of the model's loop. -/
abbrev RS := MProd UInt32 (MProd UInt32 (MProd UInt32 (MProd UInt32 (MProd UInt32 (MProd UInt32 (MProd UInt32 UInt32))))))

/-- The model's first schedule loop: the 16 words of the block at `base`. -/
def mInit (padded : Array UInt8) (base : Nat) : Array UInt32 :=
  List.foldl (fun w i => w.set! i (u32FromBytesBE padded[base + i * 4]! padded[base + i * 4 + 1]!
    padded[base + i * 4 + 2]! padded[base + i * 4 + 3]!)) (Array.replicate 64 0) (List.range' 0 16)

/-- The model's second schedule loop. -/
def mExt (w : Array UInt32) : Array UInt32 :=
  List.foldl (fun w i => w.set! i (w[i - 16]! + shaSmallSigma0 w[i - 15]! + w[i - 7]! + shaSmallSigma1 w[i - 2]!))
    w (List.range' 16 48)

/-- A round of the model's loop. -/
def mRound (w : Array UInt32) (r : RS) (i : Nat) : RS :=
  let t1 := r.2.2.2.2.2.2.2 + shaBigSigma1 r.2.2.2.2.1 + shaCh r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1 +
    sha256K[i]! + w[i]!
  let t2 := shaBigSigma0 r.1 + shaMaj r.1 r.2.1 r.2.2.1
  ⟨t1 + t2, r.1, r.2.1, r.2.2.1, r.2.2.2.1 + t1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1⟩

/-- A block of the model's loop. -/
def mBlock (padded : Array UInt8) (h : Array UInt32) (bi : Nat) : Array UInt32 :=
  let w := mExt (mInit padded (bi * 64))
  let r := List.foldl (fun r i => mRound w r i) ⟨h[0]!, h[1]!, h[2]!, h[3]!, h[4]!, h[5]!, h[6]!, h[7]!⟩
    (List.range' 0 64)
  let h := h.set! 0 (h[0]! + r.1)
  let h := h.set! 1 (h[1]! + r.2.1)
  let h := h.set! 2 (h[2]! + r.2.2.1)
  let h := h.set! 3 (h[3]! + r.2.2.2.1)
  let h := h.set! 4 (h[4]! + r.2.2.2.2.1)
  let h := h.set! 5 (h[5]! + r.2.2.2.2.2.1)
  let h := h.set! 6 (h[6]! + r.2.2.2.2.2.2.1)
  h.set! 7 (h[7]! + r.2.2.2.2.2.2.2)

/-- The model's output loop. -/
def mOut (h : Array UInt32) : Array UInt8 :=
  List.foldl (fun out i =>
    let x : UInt32 := h[i]!
    (((out.push (UInt8.ofNat ((x >>> 24).toNat &&& 255))).push (UInt8.ofNat ((x >>> 16).toNat &&& 255))).push
      (UInt8.ofNat ((x >>> 8).toNat &&& 255))).push (UInt8.ofNat (x.toNat &&& 255))) #[] (List.range' 0 8)

/-- `sha256Digest` with its loops as left folds. -/
theorem digest_loops (msg : Array UInt8) :
    sha256Digest msg = mOut (List.foldl (fun h bi => mBlock (sha256Pad msg) h bi) sha256Init
      (List.range' 0 ((sha256Pad msg).size / 64))) := by
  simp only [sha256Digest, Id.run, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, pure_bind,
    Nat.sub_zero, Nat.reduceSub, mOut, mBlock, mExt, mInit, mRound]

/-! ## The schedule -/

theorem getElem!_set! {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α) (hi : i < a.size) :
    (a.set! i v)[j]! = if j = i then v else a[j]! := by
  simp only [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  by_cases h : j = i
  · subst h; simp [hi]
  · simp [h, Ne.symm h]

/-- After the second loop the first 16 words are as before, and each other one is `ext` of those before it. -/
theorem mExt_spec (w : Array UInt32) (hw : w.size = 64) :
    (∀ j < 16, (mExt w)[j]! = w[j]!) ∧ ∀ j, 16 ≤ j → j < 64 →
      (mExt w)[j]! = ext (mExt w)[j - 16]! (mExt w)[j - 15]! (mExt w)[j - 7]! (mExt w)[j - 2]! := by
  have key : ∀ k ≤ 48, ∀ W, W = List.foldl (fun (w : Array UInt32) i => w.set! i (w[i - 16]! + shaSmallSigma0 w[i - 15]! +
        w[i - 7]! + shaSmallSigma1 w[i - 2]!)) w (List.range' 16 k) →
      W.size = 64 ∧ (∀ j < 16, W[j]! = w[j]!) ∧
      ∀ j, 16 ≤ j → j < 16 + k → W[j]! = ext W[j - 16]! W[j - 15]! W[j - 7]! W[j - 2]! := by
    intro k hk
    induction k with
    | zero => rintro W rfl; exact ⟨hw, fun j _ => rfl, fun j h1 h2 => by omega⟩
    | succ k ih =>
      rintro W hW
      rw [List.range'_concat, List.foldl_append] at hW
      obtain ⟨hs, h0, hv⟩ := ih (by omega) _ rfl
      revert hW
      generalize List.foldl _ w (List.range' 16 k) = V at hs h0 hv ⊢
      simp only [List.foldl_cons, List.foldl_nil, Nat.one_mul]
      rintro rfl
      refine ⟨by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hs], fun j hj => ?_, fun j h1 h2 => ?_⟩
      · rw [getElem!_set! _ _ _ _ (by omega), if_neg (by omega), h0 j hj]
      · rw [getElem!_set! _ _ _ _ (by omega), getElem!_set! _ _ _ _ (by omega), getElem!_set! _ _ _ _ (by omega),
          getElem!_set! _ _ _ _ (by omega), getElem!_set! _ _ _ _ (by omega), if_neg (by omega : ¬ j - 16 = 16 + k),
          if_neg (by omega : ¬ j - 15 = 16 + k), if_neg (by omega : ¬ j - 7 = 16 + k), if_neg (by omega : ¬ j - 2 = 16 + k)]
        split
        · subst j; rfl
        · exact hv j h1 (by omega)
  obtain ⟨_, h1, h2⟩ := key 48 (Nat.le_refl _) _ rfl
  exact ⟨h1, h2⟩

theorem mInit_spec (padded : Array UInt8) (base : Nat) :
    (mInit padded base).size = 64 ∧
      ∀ j < 16, (mInit padded base)[j]! = u32FromBytesBE padded[base + j * 4]! padded[base + j * 4 + 1]!
        padded[base + j * 4 + 2]! padded[base + j * 4 + 3]! := by
  have key : ∀ k ≤ 16, ∀ W, W = List.foldl (fun (w : Array UInt32) i => w.set! i (u32FromBytesBE padded[base + i * 4]!
        padded[base + i * 4 + 1]! padded[base + i * 4 + 2]! padded[base + i * 4 + 3]!)) (Array.replicate 64 0)
        (List.range' 0 k) →
      W.size = 64 ∧ ∀ j < k, W[j]! = u32FromBytesBE padded[base + j * 4]! padded[base + j * 4 + 1]!
        padded[base + j * 4 + 2]! padded[base + j * 4 + 3]! := by
    intro k hk
    induction k with
    | zero => rintro W rfl; exact ⟨by simp, fun j hj => by omega⟩
    | succ k ih =>
      rintro W hW
      rw [List.range'_concat, List.foldl_append] at hW
      obtain ⟨hs, hv⟩ := ih (by omega) _ rfl
      revert hW
      generalize List.foldl _ _ (List.range' 0 k) = V at hs hv ⊢
      simp only [List.foldl_cons, List.foldl_nil, Nat.one_mul, Nat.zero_add]
      rintro rfl
      refine ⟨by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hs], fun j hj => ?_⟩
      rw [getElem!_set! _ _ _ _ (by omega)]
      split
      · subst j; rfl
      · exact hv j (by omega)
  exact key 16 (Nat.le_refl _) _ rfl

/-- `w` holds the words `i`, ..., `i + 15` of the array `W`. -/
def W16.At (w : W16) (W : Array UInt32) (i : Nat) : Prop :=
  W[i]! = w.w0 ∧ W[i + 1]! = w.w1 ∧ W[i + 2]! = w.w2 ∧ W[i + 3]! = w.w3 ∧ W[i + 4]! = w.w4 ∧ W[i + 5]! = w.w5 ∧ W[i + 6]! = w.w6 ∧ W[i + 7]! = w.w7 ∧ W[i + 8]! = w.w8 ∧ W[i + 9]! = w.w9 ∧ W[i + 10]! = w.w10 ∧ W[i + 11]! = w.w11 ∧ W[i + 12]! = w.w12 ∧ W[i + 13]! = w.w13 ∧ W[i + 14]! = w.w14 ∧ W[i + 15]! = w.w15

theorem W16.at_next (w : W16) (W : Array UInt32) (i : Nat) (h : w.At W i)
    (hW : ∀ j < 16, W[i + 16 + j]! = ext W[i + j]! W[i + j + 1]! W[i + j + 9]! W[i + j + 14]!) :
    w.next.At W (i + 16) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  have e0 := hW 0 (by decide)
  have e1 := hW 1 (by decide)
  have e2 := hW 2 (by decide)
  have e3 := hW 3 (by decide)
  have e4 := hW 4 (by decide)
  have e5 := hW 5 (by decide)
  have e6 := hW 6 (by decide)
  have e7 := hW 7 (by decide)
  have e8 := hW 8 (by decide)
  have e9 := hW 9 (by decide)
  have e10 := hW 10 (by decide)
  have e11 := hW 11 (by decide)
  have e12 := hW 12 (by decide)
  have e13 := hW 13 (by decide)
  have e14 := hW 14 (by decide)
  have e15 := hW 15 (by decide)
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  rw [e0] at e2
  rw [e1] at e3
  rw [e2] at e4
  rw [e3] at e5
  rw [e4] at e6
  rw [e0, e5] at e7
  rw [e1, e6] at e8
  rw [e2, e7] at e9
  rw [e3, e8] at e10
  rw [e4, e9] at e11
  rw [e5, e10] at e12
  rw [e6, e11] at e13
  rw [e7, e12] at e14
  rw [e0, e8, e13] at e15
  simp only [W16.At, W16.next, Nat.add_assoc, Nat.reduceAdd]
  exact ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩

/-! ## The rounds -/

def St.toRS (s : St) : RS := ⟨s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h⟩

theorem toRS_round (W : Array UInt32) (s : St) (i : Nat) (k w : UInt32) (hk : sha256K[i]! = k) (hw : W[i]! = w) :
    mRound W s.toRS i = (round s k w).toRS := by
  subst hk hw; rfl

theorem toRS_rounds16 (W : Array UInt32) (s : St) (k w : W16) (i : Nat) (hk : k.At sha256K i) (hw : w.At W i) :
    List.foldl (fun r i => mRound W r i) s.toRS (List.range' i 16) = (rounds16 s k w).toRS := by
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15⟩ := hk
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩ := hw
  simp only [List.range', List.foldl_cons, List.foldl_nil, Nat.add_assoc, Nat.reduceAdd]
  rw [toRS_round _ _ _ _ _ k0 w0, toRS_round _ _ _ _ _ k1 w1, toRS_round _ _ _ _ _ k2 w2, toRS_round _ _ _ _ _ k3 w3, toRS_round _ _ _ _ _ k4 w4, toRS_round _ _ _ _ _ k5 w5, toRS_round _ _ _ _ _ k6 w6, toRS_round _ _ _ _ _ k7 w7, toRS_round _ _ _ _ _ k8 w8, toRS_round _ _ _ _ _ k9 w9, toRS_round _ _ _ _ _ k10 w10, toRS_round _ _ _ _ _ k11 w11, toRS_round _ _ _ _ _ k12 w12, toRS_round _ _ _ _ _ k13 w13, toRS_round _ _ _ _ _ k14 w14, toRS_round _ _ _ _ _ k15 w15]
  rfl

theorem K0_at : K0.At sha256K 0 := by unfold W16.At; decide +kernel
theorem K1_at : K1.At sha256K 16 := by unfold W16.At; decide +kernel
theorem K2_at : K2.At sha256K 32 := by unfold W16.At; decide +kernel
theorem K3_at : K3.At sha256K 48 := by unfold W16.At; decide +kernel

/-! ## The blocks -/

def St.words (s : St) : Array UInt32 := #[s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h]

theorem word_eq (p : ByteArray) (j : Nat) :
    u32FromBytesBE p.data[j]! p.data[j + 1]! p.data[j + 2]! p.data[j + 3]! = word p j := by
  simp only [u32FromBytesBE, word, ByteArray.get!, UInt32.ofNat_uInt8ToNat]

theorem load_at (p : ByteArray) (base : Nat) : (load p base).At (mExt (mInit p.data base)) 0 := by
  obtain ⟨hs, hv⟩ := mInit_spec p.data base
  obtain ⟨he, _⟩ := mExt_spec _ hs
  have h : ∀ j < 16, (mExt (mInit p.data base))[j]! = word p (base + j * 4) := fun j hj => by
    rw [he j hj, hv j hj, ← word_eq]
  exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide), h 10 (by decide), h 11 (by decide), h 12 (by decide), h 13 (by decide), h 14 (by decide), h 15 (by decide)⟩

theorem mBlock_eq (p : ByteArray) (s : St) (bi : Nat) :
    mBlock p.data s.words bi = (compress s (load p (bi * 64))).words := by
  have h0 := load_at p (bi * 64)
  obtain ⟨_, hr⟩ := mExt_spec _ (mInit_spec p.data (bi * 64)).1
  have hm : mBlock p.data s.words bi =
      let r := List.foldl (fun r i => mRound (mExt (mInit p.data (bi * 64))) r i) s.toRS (List.range' 0 64)
      #[s.a + r.1, s.b + r.2.1, s.c + r.2.2.1, s.d + r.2.2.2.1, s.e + r.2.2.2.2.1, s.f + r.2.2.2.2.2.1,
        s.g + r.2.2.2.2.2.2.1, s.h + r.2.2.2.2.2.2.2] := by
    apply Array.ext'
    simp [mBlock, St.words, St.toRS]
  rw [hm]
  generalize mExt (mInit p.data (bi * 64)) = W at h0 hr
  have hn : ∀ i, i + 32 ≤ 64 → ∀ j < 16, W[i + 16 + j]! = ext W[i + j]! W[i + j + 1]! W[i + j + 9]! W[i + j + 14]! := by
    intro i hi j hj
    rw [hr (i + 16 + j) (by omega) (by omega), show i + 16 + j - 16 = i + j by omega,
      show i + 16 + j - 15 = i + j + 1 by omega, show i + 16 + j - 7 = i + j + 9 by omega,
      show i + 16 + j - 2 = i + j + 14 by omega]
  have h1 := W16.at_next _ W 0 h0 (hn 0 (by decide))
  have h2 := W16.at_next _ W 16 h1 (hn 16 (by decide))
  have h3 := W16.at_next _ W 32 h2 (hn 32 (by decide))
  have hsp : List.range' 0 64 = List.range' 0 16 ++ (List.range' 16 16 ++ (List.range' 32 16 ++ List.range' 48 16)) := by
    decide
  rw [hsp, List.foldl_append, List.foldl_append, List.foldl_append, toRS_rounds16 W _ _ _ 0 K0_at h0,
    toRS_rounds16 W _ _ _ 16 K1_at h1, toRS_rounds16 W _ _ _ 32 K2_at h2, toRS_rounds16 W _ _ _ 48 K3_at h3]
  rfl

theorem blocks_eq (p : ByteArray) (n i : Nat) (s : St) :
    List.foldl (fun h bi => mBlock p.data h bi) s.words (List.range' i n) = (blocks p n (i * 64) s).words := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.foldl_cons, mBlock_eq, ih, blocks, blocks, loop64, Nat.add_mul]

/-! ## Padding and output -/

theorem pushZeros_data (n : Nat) (a : ByteArray) : (pushZeros n a).data = a.data ++ Array.replicate n 0 := by
  induction n generalizing a with
  | zero => simp [pushZeros]
  | succ n ih =>
    rw [pushZeros, ih, Array.replicate_succ']
    apply Array.ext'
    simp [ByteArray.push]

theorem pushZerosUntilMod_eq (out : Array UInt8) (fuel : Nat) (h : (120 - out.size % 64) % 64 ≤ fuel) :
    pushZerosUntilMod out 64 56 fuel = out ++ Array.replicate ((120 - out.size % 64) % 64) 0 := by
  induction fuel generalizing out with
  | zero =>
    have : (120 - out.size % 64) % 64 = 0 := by omega
    rw [this]; simp [pushZerosUntilMod]
  | succ fuel ih =>
    rw [pushZerosUntilMod]
    by_cases hm : out.size % 64 = 56
    · simp [hm]
    · simp only [ne_eq, hm, not_false_eq_true, if_true]
      rw [ih _ (by simp; omega)]
      have : (120 - out.size % 64) % 64 = (120 - (out.size + 1) % 64) % 64 + 1 := by omega
      rw [this, Array.size_push]
      apply Array.ext'
      simp [List.replicate_succ]

theorem pad_data (msg : ByteArray) : (pad msg).data = sha256Pad msg.data := by
  have hz : (119 - msg.data.size % 64) % 64 = (120 - (msg.data.size + 1) % 64) % 64 := by omega
  simp only [sha256Pad, Id.run, Nat.sub_zero, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, pure_bind,
    List.range', List.foldl_cons, List.foldl_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
  rw [pushZerosUntilMod_eq _ _ (by omega), Array.size_push, ← hz]
  simp only [pad, ByteArray.push, pushZeros_data]
  rfl

theorem bytes_eq (s : St) : s.bytes = mOut s.words := by
  have h : ∀ x : UInt32, UInt8.ofNat (x.toNat &&& 255) = x.toUInt8 := fun x => by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat', UInt32.toNat_toUInt8, show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [mOut, h]
  rfl

theorem init_words : init.words = sha256Init := by decide +kernel

theorem digestBytes_eq (msg : ByteArray) : digestBytes msg = sha256Digest msg.data := by
  rw [digest_loops, ← init_words, ← pad_data, blocks_eq, digestBytes, bytes_eq]
  rfl

@[csimp] theorem sha256Digest_eq_digest : @sha256Digest = @digest := by
  funext msg
  exact (digestBytes_eq ⟨msg⟩).symm

end TvmLean.Sha256C
