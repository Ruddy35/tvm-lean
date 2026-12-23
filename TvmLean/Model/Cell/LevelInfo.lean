import TvmLean.Model.Cell.Cell

/-!
# Level information of cells in compiled code: each cell object once

`Cell.computeLevelInfo?` (level mask, depths, hashes) is a structural recursion: compiled as it is, it computes the hash of a
cell as many times as the cell is reached from the root, 4^n times at worst for a graph of n cells. `Cell.levelInfoM`
computes the same with a table of the cell objects already seen (`LevelMemo`), found by their address.

Everything here is proved, nothing is assumed but the two functions of Lean's core library which give compiled code the
address of an object, `withPtrAddr` and `withPtrEqDecEq`: they ask for a proof that the result does not depend on the
address. The result here is `Cell.LevelInfo c`, the values equal to `c.computeLevelInfo?`, with a `LevelMemo`, a quotient
with one element (`Squash`), so that a pair of them is unique: whatever the address, the table and what is found in it.
An entry carries the proof that its level information is that of its cell; `withPtrEqDecEq` gives the proof that the cell
found is the one looked up (at run time: the same object).

The `csimp` lemmas (`Cell.computeLevelInfo?_eq_compiled` and those of the functions of `Cell.lean` that call it) make the
compiler use it in the modules that import this one. The kernel and the proofs do not see it.
-/

namespace TvmLean

/-! ## An ordinary cell of level 0

`Cell.levelInfoFromChildren` is written for every kind of cell and level. Nearly all cells are ordinary, of level 0, with
references of level 0: one hash, one depth. `Compiled.levelInfo0` is that case, with the hashed bytes in a `ByteArray`. -/

namespace Compiled

/-- `n` whole bytes of `bs` from the bit `i` on, after `m`. -/
def pushBytes (bs : BitString) : Nat → Nat → ByteArray → ByteArray
  | 0, _, m => m
  | n + 1, i, m => pushBytes bs n (i + 8) (m.push (byteAt bs i))

/-- The hashed representation of an ordinary cell of level 0: descriptors, data, the depths and the hashes of its
references. -/
def repr0 (c : Cell) (childInfos : Array CellLevelInfo) : ByteArray :=
  let size := c.bits.size
  let full := size / 8
  let rem := size % 8
  let m := (ByteArray.emptyWithCapacity 328).push (UInt8.ofNat c.refs.size)
  let m := m.push (UInt8.ofNat (if rem = 0 then full * 2 else full * 2 + 1))
  let m := pushBytes c.bits full 0 m
  let m := if rem = 0 then m else m.push (bitsToPaddedLastByte c.bits (full * 8) rem)
  let m := childInfos.foldl (fun m ci =>
    let d := ci.getDepth 0
    (m.push (UInt8.ofNat (d >>> 8))).push (UInt8.ofNat d)) m
  childInfos.foldl (fun m ci => (ci.getHash 0).foldl ByteArray.push m) m

/-- The level information of an ordinary cell of level 0 with references of level 0. -/
def levelInfo0 (c : Cell) (childInfos : Array CellLevelInfo) : CellLevelInfo :=
  let d := childInfos.foldl (fun d ci => let x := ci.getDepth 0; if x > d then x else d) 0
  let d := if c.refs.size = 0 then d else d + 1
  let h := Sha256C.digestBytes (repr0 c childInfos)
  { ty := .ordinary, levelMask := 0, effectiveLevel := 0, depths := #[d, d, d, d], hashes := #[h, h, h, h] }

/-- `Cell.levelInfoFromChildren` for compiled code: `levelInfo0` for a cell it applies to. -/
def levelInfoFromChildren (c : Cell) (childInfos : Array CellLevelInfo) : Except String CellLevelInfo :=
  if !c.special && c.levelMask == 0 && childInfos.all fun ci => ci.levelMask == 0 && ci.effectiveLevel == 0 then
    .ok (levelInfo0 c childInfos)
  else c.levelInfoFromChildren childInfos

theorem getDepth_of_level0 (ci : CellLevelInfo) (h : ci.effectiveLevel = 0) (l : Nat) : ci.getDepth l = ci.getDepth 0 := by
  simp [CellLevelInfo.getDepth, CellLevelInfo.clampLevel, h]

theorem getHash_of_level0 (ci : CellLevelInfo) (h : ci.effectiveLevel = 0) (l : Nat) : ci.getHash l = ci.getHash 0 := by
  simp [CellLevelInfo.getHash, CellLevelInfo.clampLevel, h]

theorem forIn_inv {α β γ : Type} (cis : Array α) (b : α → β → Except String (ForInStep β)) (e : γ → β) (g : γ → α → γ)
    (h : ∀ a ∈ cis, ∀ x, b a (e x) = .ok (.yield (e (g x a)))) (x : γ) :
    forIn cis (e x) b = .ok (e (cis.foldl g x)) := by
  rcases cis with ⟨l⟩
  simp only [List.forIn_toArray, List.foldl_toArray']
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, h a (by simp)]
    exact ih _ fun a ha => h a (by simp at ha ⊢; exact .inr ha)

/-- The depths, all the same, and the level mask in the first loop of the model. -/
def depths4 (d : Nat) : MProd (Array Nat) Nat := ⟨#[d, d, d, d], 0⟩

theorem ofNat_and_255 (x : Nat) : UInt8.ofNat (x &&& 255) = UInt8.ofNat x := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem pushBytes_data (bs : BitString) (n i : Nat) (m : ByteArray) :
    (pushBytes bs n (i * 8) m).data =
      List.foldl (fun b a => b.push (TvmLean.bitsToByte bs (a * 8) 8)) m.data (List.range' i n) := by
  induction n generalizing i m with
  | zero => rfl
  | succ n ih =>
    rw [pushBytes, ← Nat.succ_mul, ih, List.range'_succ, List.foldl_cons, bitsToByte_eq]
    rfl

/-- `bitStringToBytesBE` for compiled code. -/
def bitStringToBytesBE (bs : BitString) : Array UInt8 := (pushBytes bs (bs.size / 8) 0 ByteArray.empty).data

@[csimp] theorem bitStringToBytesBE_eq : @TvmLean.bitStringToBytesBE = @bitStringToBytesBE := by
  funext bs
  have h := pushBytes_data bs (bs.size / 8) 0 ByteArray.empty
  rw [Nat.zero_mul] at h
  rw [bitStringToBytesBE, h, TvmLean.bitStringToBytesBE]
  simp only [Id.run, Nat.sub_zero, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, pure_bind]
  rfl

/-- `data` of a fold is the fold on `data`. -/
theorem foldl_data {α : Type} (cis : Array α) (f : ByteArray → α → ByteArray) (g : Array UInt8 → α → Array UInt8)
    (h : ∀ m, ∀ a ∈ cis, (f m a).data = g m.data a) (m : ByteArray) : (cis.foldl f m).data = cis.foldl g m.data := by
  rcases cis with ⟨l⟩
  simp only [List.foldl_toArray']
  induction l generalizing m with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih _ (fun m a ha => h m a (by simp at ha ⊢; exact .inr ha)), h m a (by simp)]

theorem repr0_data (c : Cell) (childInfos : Array CellLevelInfo) (hc : ∀ ci ∈ childInfos, ci.effectiveLevel = 0) :
    (repr0 c childInfos).data =
      childInfos.foldl (fun b a => b ++ a.getHash 3)
        (childInfos.foldl (fun b a => (b.push (UInt8.ofNat (a.getDepth 3 >>> 8 &&& 255))).push (UInt8.ofNat (a.getDepth 3 &&& 255)))
          (let F := List.foldl (fun b a => b.push (TvmLean.bitsToByte c.bits (a * 8) 8))
            #[UInt8.ofNat c.refs.size, UInt8.ofNat ((c.bits.size / 8) <<< 1 + if c.bits.size % 8 = 0 then 0 else 1)]
            (List.range' 0 (c.bits.size / 8))
          if c.bits.size % 8 = 0 then F
          else F.push (TvmLean.bitsToPaddedLastByte c.bits (c.bits.size / 8 * 8) (c.bits.size % 8)))) := by
  simp only [repr0]
  rw [foldl_data childInfos _ (fun b a => b ++ a.getHash 3), foldl_data childInfos _ (fun b a =>
    (b.push (UInt8.ofNat (a.getDepth 3 >>> 8 &&& 255))).push (UInt8.ofNat (a.getDepth 3 &&& 255)))]
  · congr 2
    have hp := fun m => pushBytes_data c.bits (c.bits.size / 8) 0 m
    simp only [Nat.zero_mul] at hp
    have h2 : (if c.bits.size % 8 = 0 then c.bits.size / 8 * 2 else c.bits.size / 8 * 2 + 1) =
        (c.bits.size / 8) <<< 1 + if c.bits.size % 8 = 0 then 0 else 1 := by split <;> omega
    rw [h2, bitsToPaddedLastByte_eq]
    split
    · rw [hp]; rfl
    · simp only [ByteArray.push, hp]; rfl
  · intro m ci h
    rw [ofNat_and_255, ofNat_and_255, getDepth_of_level0 ci (hc ci h) 3]; rfl
  · intro m ci h
    rw [getHash_of_level0 ci (hc ci h) 3]
    rcases ci.getHash 0 with ⟨l⟩
    simp only [List.foldl_toArray']
    clear h
    induction l generalizing m with
    | nil => simp
    | cons x l ih => rw [List.foldl_cons, ih]; apply Array.ext'; simp [ByteArray.push]

theorem levelInfo0_eq (c : Cell) (childInfos : Array CellLevelInfo) (hs : c.special = false) (hm : c.levelMask = 0)
    (hc : ∀ ci ∈ childInfos, ci.levelMask = 0 ∧ ci.effectiveLevel = 0) :
    c.levelInfoFromChildren childInfos = .ok (levelInfo0 c childInfos) := by
  unfold Cell.levelInfoFromChildren
  simp only [hs, hm, Id.run, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, pure_bind, Nat.sub_zero, Bool.not_false, if_true,
    Cell.maxLevel, Nat.reduceAdd]
  rw [show (⟨Array.replicate 4 0, 0⟩ : MProd (Array Nat) Nat) = depths4 0 from rfl,
    forIn_inv childInfos _ depths4 (fun d ci => let x := ci.getDepth 0; if x > d then x else d) ?side]
  case side =>
    intro ci hci d
    obtain ⟨h1, h2⟩ := hc ci hci
    simp only [depths4, List.range', List.forIn_cons, List.forIn_nil, getDepth_of_level0 ci h2 1, getDepth_of_level0 ci h2 2,
      getDepth_of_level0 ci h2 3, Nat.reduceAdd, h1]
    by_cases hd : ci.getDepth 0 > d <;> simp [hd] <;> rfl
  have ok : ∀ {α β : Type} (x : α) (f : α → Except String β), (Except.ok x >>= f) = f x := fun _ _ => rfl
  simp only [ok, depths4]
  rw [levelInfo0, Sha256C.digestBytes_eq, repr0_data c childInfos fun ci h => (hc ci h).2]
  generalize childInfos.foldl (fun d ci => let x := ci.getDepth 0; if x > d then x else d) 0 = d
  simp only [bne_iff_ne, ne_eq, Array.size_eq_zero_iff, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, LevelMask.getLevel, gt_iff_lt, Nat.not_lt_zero, List.map_toArray, List.map_cons,
      List.map_nil, List.range', Nat.zero_add, Nat.reduceAdd, LevelMask.isSignificant,
      Nat.add_eq_zero, Nat.succ_ne_self, and_false, decide_false, Nat.add_one_sub_one,
      Nat.zero_shiftRight, Nat.and_one_is_mod, Nat.zero_mod, Nat.zero_ne_one, Bool.or_self,
      Bool.or_false, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, List.isEmpty_toArray,
      List.isEmpty_nil, reduceCtorEq, not_false_eq_true,
      Bool.or_eq_true, beq_iff_eq, or_self, Array.forIn_pure_yield_eq_foldl, pure_bind,
      ite_not, Array.set!_eq_setIfInBounds, List.forIn_cons, Nat.reduceEqDiff,
      List.forIn_nil, List.foldl_cons, List.foldl_nil, map_pure]
  by_cases h8 : c.bits.size % 8 = 0 <;> by_cases hr : c.refs.size = 0 <;>
    simp only [h8, hr, if_true, if_false, bne_self_eq_false, Bool.false_eq_true, bne_iff_ne, ne_eq, not_false_eq_true] <;> rfl

@[csimp] theorem levelInfoFromChildren_eq : @Cell.levelInfoFromChildren = @levelInfoFromChildren := by
  funext c childInfos
  rw [levelInfoFromChildren]
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at h
    exact levelInfo0_eq c childInfos h.1.1 h.1.2 h.2
  · rfl
end Compiled

/-! ## The memo -/

mutual
/-- Decidable equality of cells by structural recursion (kernel-reducible). -/
def cellDecEq : (a b : Cell) → Decidable (a = b)
  | ⟨⟨b1⟩, r1, s1, l1⟩, ⟨⟨b2⟩, r2, s2, l2⟩ =>
    -- bits compared as lists: one linear pass (indexing an array literal is linear per access)
    match List.hasDecEq b1 b2 with
    | isFalse hb => isFalse (by intro h; cases h; exact hb rfl)
    | isTrue hb =>
      if hs : s1 = s2 then
        if hl : l1 = l2 then
          match cellArrDecEq r1 r2 with
          | isTrue hr => isTrue (by subst hb hs hl hr; rfl)
          | isFalse hr => isFalse (by intro h; cases h; exact hr rfl)
        else isFalse (by intro h; cases h; exact hl rfl)
      else isFalse (by intro h; cases h; exact hs rfl)
termination_by structural a => a
def cellArrDecEq : (as bs : Array Cell) → Decidable (as = bs)
  | ⟨l1⟩, ⟨l2⟩ =>
    match cellListDecEq l1 l2 with
    | isTrue h => isTrue (by subst h; rfl)
    | isFalse h => isFalse (by intro e; cases e; exact h rfl)
termination_by structural as => as
def cellListDecEq : (as bs : List Cell) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    match cellDecEq a b, cellListDecEq as bs with
    | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
    | isFalse h1, _ => isFalse (by intro e; cases e; exact h1 rfl)
    | _, isFalse h2 => isFalse (by intro e; cases e; exact h2 rfl)
  | [], _ :: _ => isFalse (by intro e; cases e)
  | _ :: _, [] => isFalse (by intro e; cases e)
termination_by structural as => as
end


/-- The level information of `c`: the values equal to `c.computeLevelInfo?`, that is one. -/
abbrev Cell.LevelInfo (c : Cell) := { r : Except String CellLevelInfo // r = c.computeLevelInfo? }

instance (c : Cell) : Subsingleton c.LevelInfo := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩

/-- A cell with its level information. -/
structure LevelEntry where
  cell : Cell
  info : cell.LevelInfo

/-- Cells with their level information, by the address of the cell (over 16: objects are aligned). -/
abbrev LevelTable := Std.HashMap USize LevelEntry

/-- A table whose contents cannot be observed: a type with one element. -/
def LevelMemo := Squash LevelTable

namespace LevelMemo

instance : Subsingleton LevelMemo := inferInstanceAs (Subsingleton (Squash LevelTable))

def empty : LevelMemo := Squash.mk {}

instance : Inhabited LevelMemo := ⟨empty⟩

/-- Runs `k` on the table. -/
@[inline] def use {β : Type} [Subsingleton β] (m : LevelMemo) (k : LevelTable → β) : β := Squash.lift m k

/-- The entry of `t` at address `u`, if it is that of `c`. -/
@[inline] def find? (t : LevelTable) (u : USize) (c : Cell) : Option c.LevelInfo :=
  match t[u]? with
  | none => none
  | some e =>
    match withPtrEqDecEq e.cell c fun _ => cellDecEq e.cell c with
    | isTrue h => some ⟨e.info.1, h ▸ e.info.2⟩
    | isFalse _ => none

/-- Runs `k` on the address of `c`. -/
@[inline] def withAddr {β : Type} [Subsingleton β] (c : Cell) (k : USize → β) : β :=
  withPtrAddr c (fun u => k (u >>> 4)) fun _ _ => Subsingleton.elim _ _

/-- The level information of `c` from the memo, or by `k`, whose result is entered. -/
@[inline] def get (m : LevelMemo) (c : Cell) (k : LevelMemo → c.LevelInfo × LevelMemo) : c.LevelInfo × LevelMemo :=
  withAddr c fun u => m.use fun t =>
    match find? t u c with
    | some r => (r, Squash.mk t)
    | none =>
      let (r, m) := k (Squash.mk t)
      (r, m.use fun t => Squash.mk (t.insert u ⟨c, r⟩))

end LevelMemo

theorem Cell.computeLevelInfo?_mk (bits : BitString) (refs : List Cell) (special : Bool) (levelMask : Nat) :
    Cell.computeLevelInfo? ⟨bits, ⟨refs⟩, special, levelMask⟩ =
      if refs.length > 4 then throw "Too many references"
      else if bits.size > 1023 then throw "Too many data bits"
      else Cell.childLevelInfos? refs >>= Cell.levelInfoFromChildren ⟨bits, ⟨refs⟩, special, levelMask⟩ := by
  rw [Cell.computeLevelInfo?]
  simp only [List.size_toArray]
  split
  · rfl
  · split <;> rfl

mutual
/-- The level information of a cell, that of the cells in the memo not computed again. -/
def Cell.levelInfoM : (c : Cell) → LevelMemo → c.LevelInfo × LevelMemo
  | ⟨bits, ⟨refs⟩, special, levelMask⟩, m =>
    let c : Cell := ⟨bits, ⟨refs⟩, special, levelMask⟩
    m.get c fun m =>
      if h1 : c.refs.size > 4 then
        (⟨throw "Too many references", by rw [Cell.computeLevelInfo?_mk, if_pos (by simpa [c] using h1)]⟩, m)
      else if h2 : c.bits.size > 1023 then
        (⟨throw "Too many data bits", by
          rw [Cell.computeLevelInfo?_mk, if_neg (by simpa [c] using h1), if_pos (by simpa [c] using h2)]⟩, m)
      else
        let (r, m) := Cell.levelInfosM refs #[] m
        (⟨r.1 >>= Cell.levelInfoFromChildren c, by
          rw [r.2, Cell.computeLevelInfo?_mk, if_neg (by simpa [c] using h1), if_neg (by simpa [c] using h2)]
          simp [c]⟩, m)
termination_by structural c => c
/-- The level information of a list of references, after that of those before them. -/
def Cell.levelInfosM : (rs : List Cell) → (acc : Array CellLevelInfo) → LevelMemo →
    { r : Except String (Array CellLevelInfo) // r = (acc ++ ·) <$> Cell.childLevelInfos? rs } × LevelMemo
  | [], acc, m => (⟨pure acc, by simp [Cell.childLevelInfos?]⟩, m)
  | r :: rs, acc, m =>
    match Cell.levelInfoM r m with
    | (⟨.error e, h⟩, m) => (⟨.error e, by rw [Cell.childLevelInfos?, ← h]; rfl⟩, m)
    | (⟨.ok i, h⟩, m) =>
      let (is, m) := Cell.levelInfosM rs (acc.push i) m
      (⟨is.1, by
        rw [is.2, Cell.childLevelInfos?, ← h]
        cases Cell.childLevelInfos? rs <;> simp [bind, Except.bind, pure, Except.pure, Functor.map, Except.map]⟩, m)
termination_by structural rs => rs
end

/-- `Cell.computeLevelInfo?` for compiled code. -/
def Cell.levelInfoCompiled (c : Cell) : Except String CellLevelInfo := (c.levelInfoM .empty).1.1

@[csimp] theorem Cell.computeLevelInfo?_eq_compiled : @Cell.computeLevelInfo? = @Cell.levelInfoCompiled :=
  funext fun c => (c.levelInfoM .empty).1.2.symm

/-- `Cell.depth` for compiled code. -/
def Cell.depthCompiled (c : Cell) : Nat :=
  match c.computeLevelInfo? with
  | .ok info => info.getDepth Cell.maxLevel
  | .error _ => 0

@[csimp] theorem Cell.depth_eq_compiled : @Cell.depth = @Cell.depthCompiled := rfl

/-- `Cell.hashBytes` for compiled code. -/
def Cell.hashBytesCompiled (c : Cell) : Array UInt8 :=
  match c.computeLevelInfo? with
  | .ok info => info.getHash Cell.maxLevel
  | .error _ => Array.replicate 32 0

@[csimp] theorem Cell.hashBytes_eq_compiled : @Cell.hashBytes = @Cell.hashBytesCompiled := rfl

/-- `c.hashBytes`, the level information of the cells in the memo not computed again. -/
def Cell.hashBytesM (c : Cell) (m : LevelMemo) : { h : Array UInt8 // h = c.hashBytes } × LevelMemo :=
  let (r, m) := c.levelInfoM m
  (⟨match r.1 with
    | .ok info => info.getHash Cell.maxLevel
    | .error _ => Array.replicate 32 0, by rw [r.2]; rfl⟩, m)

end TvmLean
