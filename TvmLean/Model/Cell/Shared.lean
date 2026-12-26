import TvmLean.Model.Cell.LevelInfo

/-!
# Walks over a cell in compiled code: each cell object once

A cell is a graph: a cell referenced many times is one object. `Cell.depthLe`, `Cell.depthAt` and `Cell.beq` are recursions
over the tree of references, and compiled as they are they visit a cell as many times as it is reached from the root, 4^n
times at worst for n cells: a contract can keep such data (mainnet has some: 531 cells, 10^300 as a tree), and C++, which
keeps the depth and the hash in the cell, visits it in no time.

Here are the same functions with a table of the objects already seen (`WalkMemo`), found by their address, proved equal
(`csimp`): nothing is assumed but `withPtrAddr` and `withPtrEqDecEq` of Lean's core library, as in `LevelInfo.lean`, where
the way is explained. The kernel and the proofs see the definitions only.
-/

namespace TvmLean

/-! ## The memo -/

/-- What a walk is about: an object, or two, found by a word made of their addresses. -/
class WalkKey (ι : Type) where
  /-- Runs `k` on that word; the result does not depend on it. -/
  withAddr {β : Type} [Subsingleton β] : ι → (USize → β) → β
  /-- At once for the same objects. -/
  decEq : (a b : ι) → Decidable (a = b)

/-- The address of a cell (over 16: distinct cells are further apart). -/
@[inline] def withCellAddr {β : Type} [Subsingleton β] (c : Cell) (k : USize → β) : β :=
  withPtrAddr c (fun u => k (u >>> 4)) fun _ _ => Subsingleton.elim _ _

@[inline] def cellPtrDecEq (a b : Cell) : Decidable (a = b) := withPtrEqDecEq a b fun _ => cellDecEq a b

instance : WalkKey Cell := ⟨withCellAddr, cellPtrDecEq⟩

/-- A cell and a level (at most 3 in a valid cell). -/
instance : WalkKey (Cell × Nat) where
  withAddr p k := withCellAddr p.1 fun u => k ((u <<< 3) + p.2.toUSize)
  decEq p q :=
    if h : p.2 = q.2 then
      match cellPtrDecEq p.1 q.1 with
      | isTrue g => isTrue (Prod.ext g h)
      | isFalse g => isFalse fun e => g (congrArg Prod.fst e)
    else isFalse fun e => h (congrArg Prod.snd e)

instance : WalkKey (Cell × Cell) where
  withAddr p k := withCellAddr p.1 fun u => withCellAddr p.2 fun v => k (u * 0x9e3779b1 + v)
  decEq p q :=
    match cellPtrDecEq p.1 q.1 with
    | isTrue g =>
      match cellPtrDecEq p.2 q.2 with
      | isTrue h => isTrue (Prod.ext g h)
      | isFalse h => isFalse fun e => h (congrArg Prod.snd e)
    | isFalse g => isFalse fun e => g (congrArg Prod.fst e)

/-- The value of `f` at `i`: a type with one element. -/
abbrev Val {ι α : Type} (f : ι → α) (i : ι) := { x : α // x = f i }

instance {ι α : Type} (f : ι → α) (i : ι) : Subsingleton (Val f i) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩

structure WalkEntry {ι α : Type} (f : ι → α) where
  key : ι
  val : Val f key

/-- The values of `f` at the objects already seen: a table whose contents cannot be observed. -/
def WalkMemo {ι α : Type} (f : ι → α) := Squash (Std.HashMap USize (WalkEntry f))

namespace WalkMemo

variable {ι α : Type} {f : ι → α}

instance : Subsingleton (WalkMemo f) := inferInstanceAs (Subsingleton (Squash _))

def empty : WalkMemo f := Squash.mk {}

instance : Inhabited (WalkMemo f) := ⟨empty⟩

/-- Runs `k` on the table. -/
@[inline] def use {β : Type} [Subsingleton β] (m : WalkMemo f) (k : Std.HashMap USize (WalkEntry f) → β) : β :=
  Squash.lift m k

/-- The entry of `t` at the word `u`, if it is that of `i`. -/
@[inline] def find? [WalkKey ι] (t : Std.HashMap USize (WalkEntry f)) (u : USize) (i : ι) : Option (Val f i) :=
  match t[u]? with
  | none => none
  | some e =>
    match WalkKey.decEq e.key i with
    | isTrue h => some ⟨e.val.1, h ▸ e.val.2⟩
    | isFalse _ => none

/-- `f i` from the memo, or by `k`, whose result is entered. -/
@[inline] def get [WalkKey ι] (m : WalkMemo f) (i : ι) (k : WalkMemo f → Val f i × WalkMemo f) : Val f i × WalkMemo f :=
  WalkKey.withAddr i fun u => m.use fun t =>
    match find? t u i with
    | some r => (r, Squash.mk t)
    | none =>
      let (r, m) := k (Squash.mk t)
      (r, m.use fun t => Squash.mk (t.insert u ⟨i, r⟩))

end WalkMemo

/-! ## `Cell.depthLe`

The depth of the tree is computed once per cell and compared with the limit. -/

mutual
/-- The depth of a cell as a tree of references: 0 for none. -/
def Cell.treeDepth : Cell → Nat
  | ⟨_, ⟨refs⟩, _, _⟩ => Cell.treeDepths refs
termination_by structural c => c
/-- One more than the largest `Cell.treeDepth` of a list of references, 0 for none. -/
def Cell.treeDepths : List Cell → Nat
  | [] => 0
  | r :: rs => Nat.max (Cell.treeDepth r + 1) (Cell.treeDepths rs)
termination_by structural rs => rs
end

theorem Cell.treeDepths_le (n : Nat) (rs : List Cell) : Cell.treeDepths rs ≤ n + 1 ↔ ∀ r ∈ rs, Cell.treeDepth r ≤ n := by
  induction rs with
  | nil => simp [Cell.treeDepths]
  | cons r rs ih =>
    rw [Cell.treeDepths]
    simp only [List.mem_cons, forall_eq_or_imp, ← ih]
    exact Nat.max_le.trans ⟨fun h => ⟨Nat.le_of_succ_le_succ h.1, h.2⟩, fun h => ⟨Nat.succ_le_succ h.1, h.2⟩⟩

theorem Cell.depthLe_eq (n : Nat) (c : Cell) : c.depthLe n = decide (c.treeDepth ≤ n) := by
  induction n generalizing c with
  | zero =>
    rcases c with ⟨bits, ⟨refs⟩, special, levelMask⟩
    cases refs with
    | nil => rfl
    | cons r rs =>
      have h : ¬ Cell.treeDepths (r :: rs) ≤ 0 := by
        rw [Cell.treeDepths]
        exact fun h => absurd (Nat.max_le.mp h).1 (Nat.not_succ_le_zero _)
      simp [Cell.depthLe, Cell.treeDepth, h]
  | succ n ih =>
    rcases c with ⟨bits, ⟨refs⟩, special, levelMask⟩
    rw [Cell.depthLe, Cell.treeDepth]
    apply Bool.eq_iff_iff.mpr
    simp only [ih, List.all_toArray, List.all_eq_true, decide_eq_true_eq]
    exact (Cell.treeDepths_le n refs).symm

mutual
/-- `Cell.treeDepth`, that of the cells in the memo not computed again. -/
def Cell.treeDepthM : (c : Cell) → WalkMemo Cell.treeDepth → Val Cell.treeDepth c × WalkMemo Cell.treeDepth
  | ⟨_, ⟨[]⟩, _, _⟩, m => (⟨0, by rw [Cell.treeDepth, Cell.treeDepths]⟩, m)
  | ⟨bits, ⟨r :: rs⟩, special, levelMask⟩, m =>
    m.get ⟨bits, ⟨r :: rs⟩, special, levelMask⟩ fun m =>
      let (d, m) := Cell.treeDepthM r m
      let (e, m) := Cell.treeDepthsM rs (d.1 + 1) m
      (⟨e.1, by rw [e.2, Cell.treeDepth, Cell.treeDepths, d.2]⟩, m)
termination_by structural c => c
/-- The largest of `acc` and `Cell.treeDepths` of a list of references. -/
def Cell.treeDepthsM : (rs : List Cell) → (acc : Nat) → WalkMemo Cell.treeDepth →
    { d : Nat // d = Nat.max acc (Cell.treeDepths rs) } × WalkMemo Cell.treeDepth
  | [], acc, m => (⟨acc, by simp [Cell.treeDepths]⟩, m)
  | r :: rs, acc, m =>
    let (d, m) := Cell.treeDepthM r m
    let (e, m) := Cell.treeDepthsM rs (Nat.max acc (d.1 + 1)) m
    (⟨e.1, by rw [e.2, Cell.treeDepths, d.2]; exact Nat.max_assoc ..⟩, m)
termination_by structural rs => rs
end

/-- `Cell.depthLe` for compiled code. -/
def Cell.depthLeCompiled (c : Cell) (n : Nat) : Bool := decide ((c.treeDepthM .empty).1.1 ≤ n)

@[csimp] theorem Cell.depthLe_eq_compiled : @Cell.depthLe = @Cell.depthLeCompiled := by
  funext c n
  rw [Cell.depthLeCompiled, (c.treeDepthM .empty).1.2, Cell.depthLe_eq]

/-! ## `Cell.depthAt` -/

/-- `Cell.depthAt` of a pair. -/
def Cell.depthAt' (p : Cell × Nat) : Nat := p.1.depthAt p.2

mutual
/-- `Cell.depthAt`, that of the cells in the memo not computed again. -/
def Cell.depthAtM : (c : Cell) → (i : Nat) → WalkMemo Cell.depthAt' → Val Cell.depthAt' (c, i) × WalkMemo Cell.depthAt'
  | ⟨bits, ⟨refs⟩, special, levelMask⟩, i, m =>
    if h : special = false ∧ refs.isEmpty = true then
      (⟨0, by rw [Cell.depthAt', Cell.depthAt]; simp [h.1, h.2]⟩, m)
    else
      let k := Nat.min (LevelMask.getLevel levelMask) i
      m.get (⟨bits, ⟨refs⟩, special, levelMask⟩, i) fun m =>
        if hs : (!special) = true then
          let (d, m) := Cell.maxRefDepthAtM refs k 0 m
          (⟨d.1 + 1, by
            rw [d.2, Cell.depthAt', Cell.depthAt, if_pos hs, if_neg]
            · simp [k]
            · simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hs
              simpa [hs] using h⟩, m)
        else if ht : (bits.size ≥ 8 && (bitsToNat (bits.take 8) == 3 || bitsToNat (bits.take 8) == 4)) = true then
          let (d, m) := Cell.maxRefDepthAtM refs (Nat.min Cell.maxLevel (k + 1)) 0 m
          (⟨d.1 + 1, by
            rw [d.2, Cell.depthAt', Cell.depthAt, if_neg hs, if_pos ht]
            simp [k]⟩, m)
        else
          (⟨match Cell.computeLevelInfo? ⟨bits, ⟨refs⟩, special, levelMask⟩ with
            | .ok info => info.getDepth i
            | .error _ => 0, by rw [Cell.depthAt', Cell.depthAt, if_neg hs, if_neg ht]; rfl⟩, m)
termination_by structural c => c
/-- The largest of `acc` and `Cell.maxRefDepthAt` of a list of references. -/
def Cell.maxRefDepthAtM : (rs : List Cell) → (i acc : Nat) → WalkMemo Cell.depthAt' →
    { d : Nat // d = Nat.max acc (Cell.maxRefDepthAt rs i) } × WalkMemo Cell.depthAt'
  | [], _, acc, m => (⟨acc, by simp [Cell.maxRefDepthAt]⟩, m)
  | r :: rs, i, acc, m =>
    let (d, m) := Cell.depthAtM r i m
    let (e, m) := Cell.maxRefDepthAtM rs i (Nat.max acc d.1) m
    (⟨e.1, by rw [e.2, Cell.maxRefDepthAt, d.2, Cell.depthAt']; exact Nat.max_assoc ..⟩, m)
termination_by structural rs => rs
end

/-- `Cell.depthAt` for compiled code. -/
def Cell.depthAtCompiled (c : Cell) (i : Nat) : Nat := (c.depthAtM i .empty).1.1

@[csimp] theorem Cell.depthAt_eq_compiled : @Cell.depthAt = @Cell.depthAtCompiled :=
  funext fun c => funext fun i => (c.depthAtM i .empty).1.2.symm

/-- `Cell.maxRefDepthAt` for compiled code. -/
def Cell.maxRefDepthAtCompiled (rs : List Cell) (i : Nat) : Nat := (Cell.maxRefDepthAtM rs i 0 .empty).1.1

@[csimp] theorem Cell.maxRefDepthAt_eq_compiled : @Cell.maxRefDepthAt = @Cell.maxRefDepthAtCompiled :=
  funext fun rs => funext fun i => by rw [Cell.maxRefDepthAtCompiled, (Cell.maxRefDepthAtM rs i 0 .empty).1.2]; simp

/-- Whether the depth of `r` at each of the `n` levels from `i` on is below `Cell.maxDepth`. -/
def Cell.levelsDepthOkM (r : Cell) : (n i : Nat) → WalkMemo Cell.depthAt' →
    { b : Bool // b = (List.range' i n).all fun i => r.depthAt i < Cell.maxDepth } × WalkMemo Cell.depthAt'
  | 0, _, m => (⟨true, rfl⟩, m)
  | n + 1, i, m =>
    let (d, m) := r.depthAtM i m
    if h : d.1 < Cell.maxDepth then
      let (b, m) := Cell.levelsDepthOkM r n (i + 1) m
      (⟨b.1, by
        have h' : r.depthAt i < Cell.maxDepth := by simpa [d.2, Cell.depthAt'] using h
        rw [b.2, List.range'_succ, List.all_cons, decide_eq_true h', Bool.true_and]⟩, m)
    else
      (⟨false, by
        have h' : ¬ r.depthAt i < Cell.maxDepth := by simpa [d.2, Cell.depthAt'] using h
        rw [List.range'_succ, List.all_cons, decide_eq_false h', Bool.false_and]⟩, m)

/-- `Cell.refsDepthOk` of a list of references. -/
def Cell.refsDepthOkM : (rs : List Cell) → WalkMemo Cell.depthAt' →
    { b : Bool // b = rs.all fun r => (List.range (LevelMask.getLevel r.levelMask + 1)).all fun i => r.depthAt i < Cell.maxDepth }
  | [], _ => ⟨true, rfl⟩
  | r :: rs, m =>
    let (b, m) := Cell.levelsDepthOkM r (LevelMask.getLevel r.levelMask + 1) 0 m
    if h : b.1 = true then
      let e := Cell.refsDepthOkM rs m
      ⟨e.1, by rw [e.2, List.all_cons, List.range_eq_range', ← b.2, h, Bool.true_and]⟩
    else ⟨false, by rw [List.all_cons, List.range_eq_range', ← b.2, Bool.eq_false_iff.mpr h, Bool.false_and]⟩

/-- `Cell.refsDepthOk` for compiled code. -/
def Cell.refsDepthOkCompiled (refs : Array Cell) : Bool := (Cell.refsDepthOkM refs.toList .empty).1

@[csimp] theorem Cell.refsDepthOk_eq_compiled : @Cell.refsDepthOk = @Cell.refsDepthOkCompiled := by
  funext refs
  rw [Cell.refsDepthOkCompiled, (Cell.refsDepthOkM refs.toList .empty).2, Cell.refsDepthOk, Array.all_toList]

/-! ## `Cell.beq`

The same object is equal to itself, and two objects are compared once. -/

mutual
theorem Cell.beq_refl : (c : Cell) → Cell.beq c c = true
  | ⟨⟨b⟩, ⟨r⟩, s, l⟩ => by rw [Cell.beq]; simp [Cell.beqList_refl r]
termination_by structural c => c
theorem Cell.beqList_refl : (cs : List Cell) → Cell.beqList cs cs = true
  | [] => rfl
  | c :: cs => by rw [Cell.beqList, Cell.beq_refl c, Cell.beqList_refl cs]; rfl
termination_by structural cs => cs
end

/-- `Cell.beq` of a pair. -/
def Cell.beq' (p : Cell × Cell) : Bool := p.1.beq p.2

/-- Runs `k` unless `a` and `b` are the same object. -/
@[inline] def Cell.beqPtr (a b : Cell) (m : WalkMemo Cell.beq')
    (k : WalkMemo Cell.beq' → Val Cell.beq' (a, b) × WalkMemo Cell.beq') : Val Cell.beq' (a, b) × WalkMemo Cell.beq' :=
  withCellAddr a fun u => withCellAddr b fun v =>
    if u == v then
      match cellPtrDecEq a b with
      | isTrue h => (⟨true, by rw [Cell.beq', ← h]; exact (Cell.beq_refl a).symm⟩, m)
      | isFalse _ => k m
    else k m

mutual
/-- `Cell.beq`, that of the pairs in the memo not computed again. -/
def Cell.beqM : (a b : Cell) → WalkMemo Cell.beq' → Val Cell.beq' (a, b) × WalkMemo Cell.beq'
  | ⟨⟨b1⟩, ⟨r1⟩, s1, l1⟩, ⟨⟨b2⟩, ⟨r2⟩, s2, l2⟩, m =>
    Cell.beqPtr ⟨⟨b1⟩, ⟨r1⟩, s1, l1⟩ ⟨⟨b2⟩, ⟨r2⟩, s2, l2⟩ m fun m =>
      if h : (s1 == s2 && l1 == l2 && b1 == b2 && r1.length == r2.length) = true then
        if h1 : r1.isEmpty = true ∧ r2.isEmpty = true then
          (⟨true, by rw [Cell.beq', Cell.beq, h, List.isEmpty_iff.mp h1.1, List.isEmpty_iff.mp h1.2]; rfl⟩, m)
        else
          m.get (⟨⟨b1⟩, ⟨r1⟩, s1, l1⟩, ⟨⟨b2⟩, ⟨r2⟩, s2, l2⟩) fun m =>
            let (r, m) := Cell.beqListM r1 r2 m
            (⟨r.1, by rw [r.2, Cell.beq', Cell.beq, h, Bool.true_and]⟩, m)
      else (⟨false, by rw [Cell.beq', Cell.beq, Bool.eq_false_iff.mpr h, Bool.false_and]⟩, m)
termination_by structural a => a
/-- `Cell.beqList` with the memo. -/
def Cell.beqListM : (as bs : List Cell) → WalkMemo Cell.beq' →
    { r : Bool // r = Cell.beqList as bs } × WalkMemo Cell.beq'
  | [], [], m => (⟨true, rfl⟩, m)
  | a :: as, b :: bs, m =>
    let (r, m) := Cell.beqM a b m
    if h : r.1 = true then
      let (e, m) := Cell.beqListM as bs m
      (⟨e.1, by rw [e.2, Cell.beqList, show a.beq b = true from r.2.symm.trans h, Bool.true_and]⟩, m)
    else (⟨false, by rw [Cell.beqList, show a.beq b = false from r.2.symm.trans (Bool.eq_false_iff.mpr h), Bool.false_and]⟩, m)
  | [], _ :: _, m => (⟨false, rfl⟩, m)
  | _ :: _, [], m => (⟨false, rfl⟩, m)
termination_by structural as => as
end

/-- `Cell.beq` for compiled code. -/
def Cell.beqCompiled (a b : Cell) : Bool := (a.beqM b .empty).1.1

@[csimp] theorem Cell.beq_eq_compiled : @Cell.beq = @Cell.beqCompiled :=
  funext fun a => funext fun b => (a.beqM b .empty).1.2.symm

/-- The `==` of cells for compiled code. -/
def instBEqCellCompiled : BEq Cell := ⟨Cell.beqCompiled⟩

@[csimp] theorem instBEqCell_eq_compiled : @instBEqCell = @instBEqCellCompiled := by
  rw [instBEqCell, instBEqCellCompiled, Cell.beq_eq_compiled]

end TvmLean
