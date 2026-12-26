import TvmLean.Proofs.Check.Attr
import TvmLean.Proofs.Contracts.StorageData
import TvmLean.Proofs.Exec.Spec.ArithExt
import TvmLean.Proofs.Exec.Spec.CellExt
import TvmLean.Proofs.Exec.Spec.StdAddr

/-!
# The layout of a cell: its fields, and how reads refine it

A contract keeps its data in a cell whose layout nobody states: the bytecode reads it field by field
(`LDSTDADDR`, `LDU 64`, `LDGRAMS`, `LDREF`, `LDDICT`, ...). This module has

* the vocabulary an invariant speaks of the data with: `Field` (one field, by the way an instruction
  reads and writes it, with its value), `Starts data [f₁, f₂, ...]` (the data is an ordinary cell that
  starts with these fields, anything after them) and `Is data [f₁, f₂, ...]` (these fields and nothing
  after them). E.g. "the owner never changes" is
  `fun data => Layout.Starts data [.stdAddr owner]`;
* the facts by which a symbolic run finds the layout itself (TvmLean/Proofs/Check/Layout.lean): the
  bits of an unknown cell are `known ++ rest` with `rest` a variable; a read at the start of `rest`
  that succeeds splits it (`split_uint`, `split_int`, `split_raw`, `split_bit`, `split_ref`,
  `skipStd_cases`) into the field read, a new variable within its width, and a new rest. Nothing is
  assumed of the cell: each is a theorem about every bit string.

The bits of a field are what the instruction that stores it writes, so a field read and stored again
is the same term.
-/

namespace TvmLean.Layout

open TvmLean.Contracts.Storage (MsgAddr.Valid)
open TvmLean.Spec (foldl_natToBits getElem!_natToBits testBit_top)

/-! ## The vocabulary -/

/-- A standard address: `workchain_id:int8 address:bits256`. -/
structure Addr where
  workchain : Int
  hash : Nat

/-- `addr_std$10 anycast:nothing$0 workchain_id:int8 address:bits256`, what `LDSTDADDR` reads. -/
def Addr.bits (a : Addr) : BitString :=
  #[true, false, false] ++ (twosBits a.workchain 8 ++ natToBits a.hash 256)

/-- The workchain and the hash within their widths. -/
def Addr.Ok (a : Addr) : Prop := (-128 ≤ a.workchain ∧ a.workchain < 128) ∧ a.hash < 2 ^ 256

/-- One field of a cell, by the instruction that reads it, with its value. -/
inductive Field where
  /-- An unsigned `n`-bit integer (`LDU n`, `STU n`). -/
  | uint (n x : Nat)
  /-- A signed `n`-bit integer (`LDI n`, `STI n`; a flag is `int 1 (-1)` or `int 1 0`). -/
  | int (n : Nat) (x : Int)
  /-- A standard address without anycast (`LDSTDADDR`, `STSTDADDR`). -/
  | stdAddr (a : Addr)
  /-- A standard address or `addr_none$00` (`LDOPTSTDADDR`, `STOPTSTDADDR`). -/
  | optStdAddr (a : Option Addr)
  /-- Any `MsgAddress`, by its bits (`LDMSGADDR`): one that every global version reads. -/
  | msgAddr (b : BitString)
  /-- An amount as `STGRAMS` stores it: the bytes of `x` counted in 4 bits, then `x`. -/
  | coins (x : Nat)
  /-- Bits of any meaning (`LDSLICE n`). -/
  | raw (b : BitString)
  /-- A reference (`LDREF`, `STREF`). -/
  | ref (c : Cell)
  /-- A dictionary or an optional reference (`LDDICT`, `LDOPTREF`): a bit and, if it is set, a
  reference. -/
  | dict (r : Option Cell)

/-- The bits of a field. -/
def Field.enc : Field → BitString
  | .uint n x => natToBits x n
  | .int n x => twosBits x n
  | .stdAddr a => a.bits
  | .optStdAddr (some a) => a.bits
  | .optStdAddr none => #[false, false]
  | .msgAddr b => b
  | .coins x => natToBits ((natLenBits x + 7) / 8) 4 ++ natToBits x ((natLenBits x + 7) / 8 * 8)
  | .raw b => b
  | .ref _ => #[]
  | .dict (some _) => #[true]
  | .dict none => #[false]

/-- The references of a field. -/
def Field.refs : Field → Array Cell
  | .ref c => #[c]
  | .dict (some c) => #[c]
  | _ => #[]

/-- The value of a field fits its width. -/
def Field.Ok : Field → Prop
  | .uint n x => x < 2 ^ n
  | .int n x => -2 ^ (n - 1) ≤ x ∧ x < 2 ^ (n - 1)
  | .stdAddr a => a.Ok
  | .optStdAddr (some a) => a.Ok
  | .msgAddr b => MsgAddr.Valid b
  | .coins x => (natLenBits x + 7) / 8 < 16
  | _ => True

/-! The three case by case, for `simp` (`layout_fields`): an optional field whose case is not known stays
as it is. -/

@[layout_fields] theorem enc_uint (n x : Nat) : (Field.uint n x).enc = natToBits x n := id rfl
@[layout_fields] theorem enc_int (n : Nat) (x : Int) : (Field.int n x).enc = twosBits x n := id rfl
@[layout_fields] theorem enc_stdAddr (a : Addr) : (Field.stdAddr a).enc = a.bits := id rfl
@[layout_fields] theorem enc_optStdAddr_some (a : Addr) : (Field.optStdAddr (some a)).enc = a.bits := id rfl
@[layout_fields] theorem enc_optStdAddr_none : (Field.optStdAddr none).enc = #[false, false] := id rfl
@[layout_fields] theorem enc_msgAddr (b : BitString) : (Field.msgAddr b).enc = b := id rfl
@[layout_fields] theorem enc_coins (x : Nat) : (Field.coins x).enc =
    natToBits ((natLenBits x + 7) / 8) 4 ++ natToBits x ((natLenBits x + 7) / 8 * 8) := id rfl
@[layout_fields] theorem enc_raw (b : BitString) : (Field.raw b).enc = b := id rfl
@[layout_fields] theorem enc_ref (c : Cell) : (Field.ref c).enc = #[] := id rfl
@[layout_fields] theorem enc_dict_some (c : Cell) : (Field.dict (some c)).enc = #[true] := id rfl
@[layout_fields] theorem enc_dict_none : (Field.dict none).enc = #[false] := id rfl

@[layout_fields] theorem refs_uint (n x : Nat) : (Field.uint n x).refs = #[] := id rfl
@[layout_fields] theorem refs_int (n : Nat) (x : Int) : (Field.int n x).refs = #[] := id rfl
@[layout_fields] theorem refs_stdAddr (a : Addr) : (Field.stdAddr a).refs = #[] := id rfl
@[layout_fields] theorem refs_optStdAddr (a : Option Addr) : (Field.optStdAddr a).refs = #[] := id rfl
@[layout_fields] theorem refs_msgAddr (b : BitString) : (Field.msgAddr b).refs = #[] := id rfl
@[layout_fields] theorem refs_coins (x : Nat) : (Field.coins x).refs = #[] := id rfl
@[layout_fields] theorem refs_raw (b : BitString) : (Field.raw b).refs = #[] := id rfl
@[layout_fields] theorem refs_ref (c : Cell) : (Field.ref c).refs = #[c] := id rfl
@[layout_fields] theorem refs_dict_some (c : Cell) : (Field.dict (some c)).refs = #[c] := id rfl
@[layout_fields] theorem refs_dict_none : (Field.dict none).refs = #[] := id rfl

@[layout_fields] theorem ok_uint (n x : Nat) : (Field.uint n x).Ok = (x < 2 ^ n) := id rfl
@[layout_fields] theorem ok_int (n : Nat) (x : Int) :
    (Field.int n x).Ok = (-2 ^ (n - 1) ≤ x ∧ x < 2 ^ (n - 1)) := id rfl
@[layout_fields] theorem ok_stdAddr (a : Addr) : (Field.stdAddr a).Ok = a.Ok := id rfl
@[layout_fields] theorem ok_optStdAddr_some (a : Addr) : (Field.optStdAddr (some a)).Ok = a.Ok := id rfl
@[layout_fields] theorem ok_optStdAddr_none : (Field.optStdAddr none).Ok = True := id rfl
@[layout_fields] theorem ok_msgAddr (b : BitString) : (Field.msgAddr b).Ok = MsgAddr.Valid b := id rfl
@[layout_fields] theorem ok_coins (x : Nat) : (Field.coins x).Ok = ((natLenBits x + 7) / 8 < 16) := id rfl
@[layout_fields] theorem ok_raw (b : BitString) : (Field.raw b).Ok = True := id rfl
@[layout_fields] theorem ok_ref (c : Cell) : (Field.ref c).Ok = True := id rfl
@[layout_fields] theorem ok_dict (r : Option Cell) : (Field.dict r).Ok = True := id rfl

/-- The bits of a list of fields, one after another. -/
def bitsOf : List Field → BitString
  | [] => #[]
  | f :: fs => f.enc ++ bitsOf fs

/-- The references of a list of fields. -/
def refsOf : List Field → Array Cell
  | [] => #[]
  | f :: fs => f.refs ++ refsOf fs

/-- Every field within its width. -/
def OkAll : List Field → Prop
  | [] => True
  | f :: fs => f.Ok ∧ OkAll fs

/-- The cell `c` is ordinary and starts with the fields `fs`; whatever follows them. -/
def At (c : Cell) (fs : List Field) : Prop :=
  c.special = false ∧ OkAll fs ∧
    ∃ (rest : BitString) (restRefs : Array Cell), c.bits = bitsOf fs ++ rest ∧ c.refs = refsOf fs ++ restRefs

/-- The cell `c` is ordinary and holds the fields `fs` and nothing else. -/
def Exactly (c : Cell) (fs : List Field) : Prop :=
  c.special = false ∧ OkAll fs ∧ c.bits = bitsOf fs ∧ c.refs = refsOf fs

/-- **The data starts with the fields `fs`**: the data cell of an account (the empty cell if it has
none, as the compute phase takes it) is ordinary, its bits and references are those of the fields, in
order, then anything. -/
def Starts (data : Option Cell) (fs : List Field) : Prop := At (data.getD Cell.empty) fs

/-- **The data is the fields `fs`** and nothing after them. -/
def Is (data : Option Cell) (fs : List Field) : Prop := Exactly (data.getD Cell.empty) fs

/-! ## Sizes -/

theorem Addr.bits_size (a : Addr) : a.bits.size = 267 := by
  simp [Addr.bits, twosBits_size]

/-- The bit of a dictionary or an optional reference, there or not. -/
theorem dict_enc_size (r : Option Cell) : (Field.dict r).enc.size = 1 := by cases r <;> rfl

theorem size_append_eq {α : Type} {A B : Array α} {a b : Nat} (ha : A.size = a) (hb : B.size = b) :
    (A ++ B).size = a + b := by
  rw [Array.size_append, ha, hb]

/-- The length of a cut inside the bits. -/
theorem size_extract_eq {α : Type} {b : Array α} {i j n m : Nat} (hb : b.size = n) (hj : j ≤ n) (hm : m + i = j) :
    (b.extract i j).size = m := by
  rw [Array.size_extract, hb]; omega

/-- The length of any cut. -/
theorem size_extract_min {α : Type} {b : Array α} {i j n : Nat} (hb : b.size = n) :
    (b.extract i j).size = min j n - i := by
  rw [Array.size_extract, hb]

/-! ## Bits cut out of a concatenation -/

/-- The cut starts after the first part. -/
theorem cut_drop {α : Type} {A B R : Array α} {a i j i' j' : Nat} (ha : A.size = a) (hi : i = a + i') (hj : j = a + j')
    (h : B.extract i' j' = R) : (A ++ B).extract i j = R := by
  subst ha hi hj h
  rw [Array.extract_append, Array.extract_eq_empty_of_le (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_add_right _ _)),
    Array.empty_append, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]

/-- The cut ends within the first part. -/
theorem cut_take {α : Type} {A B R : Array α} {a i j : Nat} (ha : A.size = a) (hj : j ≤ a) (h : A.extract i j = R) :
    (A ++ B).extract i j = R := by
  subst ha h
  rw [Array.extract_append, Nat.sub_eq_zero_of_le hj, Array.extract_eq_empty_of_le (as := B) (by omega),
    Array.append_empty]

/-- The cut goes over both parts. -/
theorem cut_both {α : Type} {A B R S : Array α} {a i j j' : Nat} (ha : A.size = a) (hi : i ≤ a) (hj : j = a + j')
    (h1 : A.extract i a = R) (h2 : B.extract 0 j' = S) : (A ++ B).extract i j = R ++ S := by
  subst ha hj h1 h2
  rw [Array.extract_append, Nat.sub_eq_zero_of_le hi, Nat.add_sub_cancel_left]
  congr 1
  apply Array.ext
  · simp only [Array.size_extract]; omega
  · intro k h1 h2
    simp

/-- The whole of the bits. -/
theorem cut_all {α : Type} {A : Array α} {a j : Nat} (ha : A.size = a) (hj : a ≤ j) : A.extract 0 j = A :=
  Array.extract_eq_self_of_le (by omega)

/-- Nothing. -/
theorem cut_none {α : Type} (A : Array α) {i j : Nat} (h : j ≤ i) : A.extract i j = #[] :=
  Array.extract_eq_empty_of_le (Nat.le_trans (Nat.min_le_left _ _) h)

/-- A cut of a cut from its start. -/
theorem cut_eq {α : Type} {A B R : Array α} {i j : Nat} (hA : A = B) (h : B.extract i j = R) :
    A.extract i j = R := by
  subst hA; exact h

/-- The bounds of a cut written otherwise. -/
theorem cut_bounds {α : Type} (A : Array α) {i j i' j' : Nat} (hi : i = i') (hj : j = j') :
    A.extract i j = A.extract i' j' := by
  subst hi hj; rfl

/-- The part before the last: `S ++ B` with `B` cut before `b`. -/
theorem tail_cons {α : Type} {S B A b : Array α} (h : B = A ++ b) : S ++ B = (S ++ A) ++ b := by
  rw [h, Array.append_assoc]

theorem tail_self {α : Type} (b : Array α) : b = #[] ++ b := Array.empty_append.symm

/-- An entry past the first part. -/
theorem get_drop {α : Type} [Inhabited α] {A B : Array α} {a k k' : Nat} {x : α} (ha : A.size = a) (hk : k = a + k')
    (h : B[k']! = x) : (A ++ B)[k]! = x := by
  subst ha hk h
  by_cases hb : k' < B.size
  · rw [getElem!_pos (A ++ B) _ (by simp; omega), getElem!_pos B _ hb, Array.getElem_append_right (by omega)]
    congr 1; omega
  · rw [getElem!_neg (A ++ B) _ (by simp; omega), getElem!_neg B _ hb]

/-- An entry of the first part. -/
theorem get_take {α : Type} [Inhabited α] {A B : Array α} {a k : Nat} {x : α} (ha : A.size = a) (hk : k < a)
    (h : A[k]! = x) : (A ++ B)[k]! = x := by
  subst ha h
  rw [getElem!_pos (A ++ B) _ (by simp; omega), getElem!_pos A _ hk, Array.getElem_append_left hk]

/-- Bits `i` to `j` of an `n`-bit number: the number's digits there. -/
theorem cut_natToBits (x n : Nat) {i j : Nat} (hij : i ≤ j) (hj : j ≤ n) :
    (natToBits x n).extract i j = natToBits (x / 2 ^ (n - j)) (j - i) := by
  apply Array.ext
  · simp only [Array.size_extract, natToBits_size]; omega
  · intro k h1 h2
    simp only [natToBits_size] at h2
    simp only [Array.getElem_extract, natToBits, Array.getElem_ofFn, Nat.testBit_div_two_pow]
    congr 1
    omega

theorem two_pow_pos' (n : Nat) : 0 < 2 ^ n := Nat.two_pow_pos n

/-- The number two parts of the bits make. -/
theorem bitsToNat_append (a b : BitString) : bitsToNat (a ++ b) = bitsToNat a * 2 ^ b.size + bitsToNat b := by
  rw [← natToBits_bitsToNat b]
  generalize bitsToNat b = u
  generalize b.size = w
  rw [bitsToNat_natToBits, natToBits_size]
  unfold bitsToNat
  rw [Array.foldl_append]
  exact foldl_natToBits u w _

/-! ## An unknown rest, split by a read that succeeds -/

/-- **`LDU n`**: `n` bits of the rest are a number below `2 ^ n`. -/
theorem split_uint (b : BitString) (n : Nat) (h : n ≤ b.size) :
    ∃ (x : Nat) (b' : BitString), b = natToBits x n ++ b' ∧ x < 2 ^ n := by
  refine ⟨bitsToNat (b.extract 0 n), b.extract n b.size, ?_, ?_⟩
  · have hs : (b.extract 0 n).size = n := by simp; omega
    rw [natToBits_bitsToNat_of_size hs]
    rw [Array.extract_append_extract]
    simp [Nat.max_eq_right h]
  · exact bitsToNat_lt_of_size (by simp; omega)

/-- **`LDSLICE n`**: the first `n` bits of the rest. -/
theorem split_raw (b : BitString) (n : Nat) (h : n ≤ b.size) :
    ∃ (a b' : BitString), b = a ++ b' ∧ a.size = n := by
  obtain ⟨x, b', hb, -⟩ := split_uint b n h
  exact ⟨_, b', hb, natToBits_size x n⟩

/-- **The tag `LDOPTSTDADDR` tests**: the rest starts with `addr_none$00`, or its two bits are not 0. -/
theorem split_none (b : BitString) (h : 2 ≤ b.size) :
    (∃ b' : BitString, b = #[false, false] ++ b') ∨ ¬ bitsToNat (b.extract 0 2) = 0 := by
  obtain ⟨x, b', rfl, hx⟩ := split_uint b 2 h
  have e : (natToBits x 2 ++ b').extract 0 2 = natToBits x 2 :=
    cut_take (natToBits_size x 2) (Nat.le_refl _) (cut_all (natToBits_size x 2) (Nat.le_refl _))
  rw [e, bitsToNat_natToBits_of_lt hx]
  by_cases h0 : x = 0
  · subst h0; exact Or.inl ⟨b', rfl⟩
  · exact Or.inr h0

/-- **A flag** (the bit `LDDICT` reads). -/
theorem split_bit (b : BitString) (h : 1 ≤ b.size) : ∃ (f : Bool) (b' : BitString), b = #[f] ++ b' := by
  obtain ⟨a, b', hb, ha⟩ := split_raw b 1 h
  refine ⟨a[0]!, b', ?_⟩
  rw [hb]
  congr 1
  apply Array.ext
  · simp [ha]
  · intro i h1 h2
    have : i = 0 := by simp at h2; omega
    subst this
    simp [getElem!_pos a 0 (by omega)]

/-- **`LDREF`**: the first reference of the rest. -/
theorem split_ref (r : Array Cell) (h : 1 ≤ r.size) : ∃ (c : Cell) (r' : Array Cell), r = #[c] ++ r' := by
  refine ⟨r[0]!, r.extract 1 r.size, ?_⟩
  apply Array.ext
  · simp; omega
  · intro i h1 h2
    by_cases hi : i = 0
    · subst hi
      simp [getElem!_pos r 0 (by omega)]
    · rw [Array.getElem_append_right (by simp; omega)]
      simp only [Array.getElem_extract, List.size_toArray, List.length_singleton]
      congr 1
      omega

/-- The signed reading of the two's complement of an integer that fits. -/
theorem bitsToIntSignedTwos_twosBits (x : Int) (n : Nat) (hn : 0 < n) (h1 : -2 ^ (n - 1) ≤ x) (h2 : x < 2 ^ (n - 1)) :
    bitsToIntSignedTwos (twosBits x n) = x := by
  obtain ⟨w, rfl⟩ : ∃ w, n = w + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1 h2
  have hp : (2 : Nat) ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]
  have hc : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
  rw [← hc] at h1 h2
  unfold bitsToIntSignedTwos
  rw [show (twosBits x (w + 1)).size = w + 1 from twosBits_size x _]
  simp only [twosBits, Nat.shiftLeft_eq, Nat.one_mul]
  have hw : (if x ≥ 0 then x.toNat else 2 ^ (w + 1) - (-x).toNat) < 2 ^ (w + 1) := by
    have := Nat.two_pow_pos w
    split <;> omega
  rw [bitsToNat_natToBits, Nat.mod_eq_of_lt hw, getElem!_natToBits _ _ _ (by omega)]
  rw [show w + 1 - 1 - 0 = w by omega, testBit_top _ _ hw]
  have := Nat.two_pow_pos w
  generalize (2 : Nat) ^ (w + 1) = M at *
  generalize (2 : Nat) ^ w = N at *
  by_cases hx : x ≥ 0
  · simp only [hx, if_true] at hw ⊢
    have : ¬ N ≤ x.toNat := by omega
    simp only [this, decide_false, Bool.false_eq_true, if_false, Int.ofNat_eq_coe]
    omega
  · simp only [hx, if_false] at hw ⊢
    have : N ≤ M - (-x).toNat := by omega
    simp only [this, decide_true, if_true, Int.ofNat_eq_coe]
    omega

/-- Every bit string of `n > 0` bits is the two's complement of an integer that fits them. -/
theorem exists_twosBits (b : BitString) (n : Nat) (hn : 0 < n) (h : b.size = n) :
    ∃ x : Int, b = twosBits x n ∧ -2 ^ (n - 1) ≤ x ∧ x < 2 ^ (n - 1) := by
  obtain ⟨w, rfl⟩ : ∃ w, n = w + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hp : (2 : Nat) ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]
  have hc : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
  have hu := bitsToNat_lt_of_size h
  have hb := natToBits_bitsToNat_of_size h
  have := Nat.two_pow_pos w
  by_cases hx : bitsToNat b < 2 ^ w
  · refine ⟨bitsToNat b, ?_, ?_, ?_⟩
    · rw [twosBits, if_pos (by omega), Int.toNat_natCast, hb]
    · rw [← hc]; omega
    · rw [← hc]; omega
  · refine ⟨(bitsToNat b : Int) - (2 ^ (w + 1) : Nat), ?_, ?_, ?_⟩
    · rw [twosBits, if_neg (by omega), Nat.shiftLeft_eq, Nat.one_mul,
        show 2 ^ (w + 1) - (-((bitsToNat b : Int) - (2 ^ (w + 1) : Nat))).toNat = bitsToNat b by omega, hb]
    · rw [← hc]; omega
    · rw [← hc]; omega

/-- **`LDI n`**: `n` bits of the rest are a signed number of `n` bits. -/
theorem split_int (b : BitString) (n : Nat) (hn : 0 < n) (h : n ≤ b.size) :
    ∃ (x : Int) (b' : BitString), b = twosBits x n ++ b' ∧ -2 ^ (n - 1) ≤ x ∧ x < 2 ^ (n - 1) := by
  obtain ⟨a, b', hb, ha⟩ := split_raw b n h
  obtain ⟨x, hx, h1, h2⟩ := exists_twosBits a n hn ha
  exact ⟨x, b', by rw [hb, hx], h1, h2⟩

/-! ## Standard addresses -/

theorem Addr.bits_tag (a : Addr) : a.bits.extract 0 3 = #[true, false, false] :=
  cut_take (a := 3) rfl (Nat.le_refl _) rfl

/-- **`LDSTDADDR` where the bits are an `addr_std` without anycast**: the 267 bits read. -/
theorem skipStd_ok {c : Cell} {p r : Nat} (h : c.bits.extract p (p + 3) = #[true, false, false])
    (hn : p + 267 ≤ c.bits.size) : Slice.skipStdMessageAddr ⟨c, p, r⟩ = .ok ⟨c, p + 267, r⟩ := by
  have e2 : c.bits.extract p (p + 2) = #[true, false] := by
    have := congrArg (fun b : BitString => b.extract 0 2) h
    simp only [Array.extract_extract] at this
    rw [show p + 2 = min (p + 2) (p + 3) by omega]
    simpa using this
  have e3 : c.bits.extract (p + 2) (p + 2 + 1) = #[false] := by
    have := congrArg (fun b : BitString => b.extract 2 3) h
    simp only [Array.extract_extract] at this
    rw [show p + 2 + 1 = min (p + 3) (p + 3) by omega]
    simpa using this
  have b1 : (⟨c, p, r⟩ : Slice).haveBits 2 = true := by simp [Slice.haveBits]; omega
  have b2 : (⟨c, p + 2, r⟩ : Slice).haveBits 1 = true := by simp [Slice.haveBits]; omega
  have b3 : (⟨c, p + 3, r⟩ : Slice).haveBits (8 + 256) = true := by simp [Slice.haveBits]; omega
  have k1 : (⟨c, p, r⟩ : Slice).takeBitsAsNatCellUnd 2 = .ok (2, ⟨c, p + 2, r⟩) := by
    unfold Slice.takeBitsAsNatCellUnd
    rw [if_pos b1]; simp only [Slice.readBits, e2]; rfl
  have k2 : (⟨c, p + 2, r⟩ : Slice).takeBitsAsNatCellUnd 1 = .ok (0, ⟨c, p + 3, r⟩) := by
    unfold Slice.takeBitsAsNatCellUnd
    rw [if_pos b2]; simp only [Slice.readBits, e3]; rfl
  simp [Slice.skipStdMessageAddr, k1, k2, bind, Except.bind, pure, Except.pure, b3, Slice.advanceBits]

set_option linter.unusedSimpArgs false in
/-- What `LDSTDADDR` needs: 267 bits that start with `100`. -/
theorem skipStd_inv {c t : Slice} (h : Slice.skipStdMessageAddr c = .ok t) :
    c.cell.bits.extract c.bitPos (c.bitPos + 3) = #[true, false, false] ∧ c.bitPos + 267 ≤ c.cell.bits.size ∧
      t = ⟨c.cell, c.bitPos + 267, c.refPos⟩ := by
  obtain ⟨c, p, r⟩ := c
  unfold Slice.skipStdMessageAddr Slice.takeBitsAsNatCellUnd at h
  by_cases b1 : p + 2 ≤ c.bits.size
  · by_cases t1 : bitsToNat (c.bits.extract p (p + 2)) = 2
    · by_cases b2 : p + 2 + 1 ≤ c.bits.size
      · by_cases t2 : bitsToNat (c.bits.extract (p + 2) (p + 2 + 1)) = 0
        · by_cases b3 : p + 2 + 1 + 264 ≤ c.bits.size
          · simp [Slice.haveBits, Slice.readBits, Slice.advanceBits, b1, t1, b2, t2, b3, bind, Except.bind, pure,
              Except.pure] at h
            have s1 : (c.bits.extract p (p + 2)).size = 2 := by simp; omega
            have s2 : (c.bits.extract (p + 2) (p + 2 + 1)).size = 1 := by simp; omega
            have e1 := natToBits_bitsToNat_of_size s1
            have e2 := natToBits_bitsToNat_of_size s2
            rw [t1] at e1
            rw [t2] at e2
            refine ⟨?_, by omega, ?_⟩
            · have : c.bits.extract p (p + 3) = c.bits.extract p (p + 2) ++ c.bits.extract (p + 2) (p + 2 + 1) := by
                rw [Array.extract_append_extract]; congr 1 <;> omega
              show c.bits.extract p (p + 3) = _
              rw [this, ← e1, ← e2]
              rfl
            · rw [← h]
          · simp [Slice.haveBits, Slice.readBits, Slice.advanceBits, b1, t1, b2, t2, b3, bind, Except.bind, pure,
              Except.pure, throw, throwThe, MonadExceptOf.throw] at h
        · simp [Slice.haveBits, Slice.readBits, Slice.advanceBits, b1, t1, b2, t2, bind, Except.bind, pure,
            Except.pure, throw, throwThe, MonadExceptOf.throw] at h
      · simp [Slice.haveBits, Slice.readBits, Slice.advanceBits, b1, t1, b2, bind, Except.bind, pure,
          Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    · simp [Slice.haveBits, Slice.readBits, Slice.advanceBits, b1, t1, bind, Except.bind, pure,
        Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  · simp [Slice.haveBits, b1, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-- Bits that start with an `addr_std` without anycast. -/
theorem split_addr (b : BitString) (h : b.extract 0 3 = #[true, false, false]) (hn : 267 ≤ b.size) :
    ∃ (a : Addr) (b' : BitString), b = a.bits ++ b' ∧ a.Ok := by
  obtain ⟨t, b1, rfl, ht⟩ := split_raw b 3 (by omega)
  have e : t = #[true, false, false] := by
    rw [← h]; exact (cut_take ht (Nat.le_refl _) (cut_all ht (Nat.le_refl _))).symm
  rw [Array.size_append, ht] at hn
  obtain ⟨wc, b2, rfl, h1, h2⟩ := split_int b1 8 (by omega) (by omega)
  rw [Array.size_append, twosBits_size] at hn
  obtain ⟨x, b3, rfl, h3⟩ := split_uint b2 256 (by omega)
  refine ⟨⟨wc, x⟩, b3, ?_, ⟨h1, h2⟩, h3⟩
  rw [e]
  simp [Addr.bits, Array.append_assoc]

/-- **`LDSTDADDR` at the start of an unknown rest `b`**: an exception, or the rest starts with an
address, which is what is read. -/
theorem skipStd_cases {c : Cell} {b A : BitString} {p a r : Nat} (hc : c.bits = A ++ b) (ha : A.size = a)
    (hp : p = a) :
    (∃ e, Slice.skipStdMessageAddr ⟨c, p, r⟩ = .error e) ∨
      ∃ (x : Addr) (b' : BitString), b = x.bits ++ b' ∧ x.Ok ∧
        Slice.skipStdMessageAddr ⟨c, p, r⟩ = .ok ⟨c, p + 267, r⟩ := by
  cases h : Slice.skipStdMessageAddr ⟨c, p, r⟩ with
  | error e => exact Or.inl ⟨e, rfl⟩
  | ok t =>
    obtain ⟨h1, h2, h3⟩ := skipStd_inv h
    simp only at h1 h2 h3
    subst hp ha
    rw [hc, cut_drop rfl (by omega : A.size = A.size + 0) rfl rfl] at h1
    rw [hc, Array.size_append] at h2
    obtain ⟨x, b', hb, hx⟩ := split_addr b h1 (by omega)
    exact Or.inr ⟨x, b', hb, hx, by rw [h3]⟩

/-- **`LDSTDADDR` of any slice** (of a message): an exception, or an address `x`, the 267 bits read, which
is what is pushed. -/
theorem skipStd_any (s : Slice) :
    (∃ e, s.skipStdMessageAddr = .error e) ∨
      ∃ x : Addr, x.Ok ∧ s.cell.bits.extract s.bitPos (s.bitPos + 267) = x.bits ∧
        Slice.prefixCell s ⟨s.cell, s.bitPos + 267, s.refPos⟩ = Cell.mkOrdinary x.bits #[] ∧
        s.skipStdMessageAddr = .ok ⟨s.cell, s.bitPos + 267, s.refPos⟩ := by
  cases h : s.skipStdMessageAddr with
  | error e => exact Or.inl ⟨e, rfl⟩
  | ok t =>
    obtain ⟨h1, h2, h3⟩ := skipStd_inv h
    have hs : (s.cell.bits.extract s.bitPos (s.bitPos + 267)).size = 267 := by simp; omega
    obtain ⟨x, b', hb, hx⟩ := split_addr (s.cell.bits.extract s.bitPos (s.bitPos + 267))
      (by rw [Array.extract_extract, ← h1]; congr 1; omega) (by omega)
    have hb' : b' = #[] := by
      apply Array.eq_empty_of_size_eq_zero
      have := congrArg Array.size hb
      rw [Array.size_append, Addr.bits_size, hs] at this
      omega
    rw [hb', Array.append_empty] at hb
    refine Or.inr ⟨x, hx, hb, ?_, by rw [h3]⟩
    unfold Slice.prefixCell
    rw [hb, Array.extract_eq_empty_of_le (Nat.min_le_left _ _)]

/-- **`STSTDADDR` of 267 bits that start with `100`** and no reference: a valid address. -/
theorem isValidStd {c : Cell} {p r : Nat} (h : c.bits.extract p (p + 3) = #[true, false, false])
    (hn : c.bits.size = p + 267) (hr : c.refs.size ≤ r) : isValidStdMsgAddr ⟨c, p, r⟩ = true := by
  have e : (⟨c, p, r⟩ : Slice).readBits 3 = #[true, false, false] := h
  have t : bitsToNat #[true, false, false] = 4 := by decide
  simp only [isValidStdMsgAddr, e, t]
  simp [Slice.refsRemaining, Slice.bitsRemaining, hn, hr]

/-- **The 267 bits `LDSTDADDR` reads of any slice**, a standard address by its first three bits. -/
theorem readBits_addr (s : Slice) (h : s.readBits 3 = #[true, false, false]) (hn : s.bitPos + 267 ≤ s.cell.bits.size) :
    ∃ x : Addr, s.readBits 267 = x.bits ∧ x.Ok := by
  have hs : (s.readBits 267).size = 267 := by simp [Slice.readBits]; omega
  have h3 : (s.readBits 267).extract 0 3 = #[true, false, false] := by
    rw [← h]
    simp only [Slice.readBits, Array.extract_extract]
    congr 1 <;> omega
  obtain ⟨x, b', e, hx⟩ := split_addr _ h3 (by omega)
  have hb : b'.size = 0 := by
    have := congrArg Array.size e
    rw [hs, Array.size_append, Addr.bits_size] at this
    omega
  refine ⟨x, ?_, hx⟩
  rw [e, Array.eq_empty_of_size_eq_zero hb, Array.append_empty]

/-- The rest starts with bits a condition of the path says (`SDBEGINS`, the tag of an optional address). -/
theorem split_lit {b l : BitString} {n : Nat} (h : b.extract 0 n = l) (_hn : n ≤ b.size) :
    ∃ b' : BitString, b = l ++ b' := by
  refine ⟨b.extract n b.size, ?_⟩
  rw [← h, Array.extract_append_extract]
  simp [Nat.max_eq_right _hn]

/-- Two addresses of the same bits. -/
theorem Addr.bits_inj {a b : Addr} (ha : a.Ok) (hb : b.Ok) (h : a.bits = b.bits) : a = b := by
  have h1 : (twosBits a.workchain 8 ++ natToBits a.hash 256) = twosBits b.workchain 8 ++ natToBits b.hash 256 :=
    (Array.append_right_inj _).mp h
  have s : (twosBits a.workchain 8).size = (twosBits b.workchain 8).size := by simp [twosBits_size]
  obtain ⟨h2, h3⟩ := Array.append_inj h1 s
  have e1 := congrArg bitsToIntSignedTwos h2
  rw [bitsToIntSignedTwos_twosBits _ _ (by decide) ha.1.1 ha.1.2,
    bitsToIntSignedTwos_twosBits _ _ (by decide) hb.1.1 hb.1.2] at e1
  have e2 := congrArg bitsToNat h3
  rw [bitsToNat_natToBits, bitsToNat_natToBits, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at e2
  cases a; cases b; simp_all

end TvmLean.Layout
