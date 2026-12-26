import TvmLean.Transaction.Config

/-!
# Storage statistics of cell trees

C++ `vm::CellStorageStat` (`crypto/vm/boc.cpp`, with `kill_dup`: every distinct cell counted once)
and `block::AccountStorageStat` (`crypto/block/account-storage-stat.cpp`: the distinct cells of the
account's storage with their reference counts and Merkle depths, kept in a dictionary whose hash is
stored in the account from version 11).
-/

namespace TvmLean.Tx

def bytesToBits (bs : Array UInt8) : BitString :=
  bs.foldl (fun acc b => acc ++ natToBits b.toNat 8) #[]

/-- A distinct cell of a tree: its bits, the number of references to it (from the distinct cells
and the roots), its Merkle depth (capped at 3). -/
structure CellEntry where
  bits : Nat
  refcnt : Nat
  merkleDepth : Nat

/-- The Merkle depth of a cell from those of its children: one more for a Merkle proof or update
(exotic types 3 and 4). -/
def merkleBump (c : Cell) (d : Nat) : Nat :=
  if c.special && c.bits.size ≥ 8 && (bitsToNat (c.bits.extract 0 8) == 3 || bitsToNat (c.bits.extract 0 8) == 4)
  then d + 1 else d

/-- The distinct cells reachable from `roots` (keyed by hash), each root and each reference from a
distinct cell counted in `refcnt` (`AccountStorageStat::add_cell`). `fuel` bounds the depth. -/
def collectCells (roots : List Cell) : Std.HashMap (Array UInt8) CellEntry :=
  let rec go : Nat → Cell → Std.HashMap (Array UInt8) CellEntry → Nat × Std.HashMap (Array UInt8) CellEntry
    | 0, _, m => (0, m)
    | fuel + 1, c, m =>
        let h := c.hashBytes
        match m.get? h with
        | some e => (e.merkleDepth, m.insert h { e with refcnt := e.refcnt + 1 })
        | none =>
            let (d, m) := c.refs.foldl (fun (d, m) r =>
              let (dr, m) := go fuel r m
              (Nat.max d dr, m)) (0, m)
            let d := Nat.min (merkleBump c d) 3
            (d, m.insert h { bits := c.bits.size, refcnt := 1, merkleDepth := d })
  roots.foldl (fun m r => (go (Cell.maxDepth + 2) r m).2) {}

/-! `collectCells` for compiled code: the hashes with a memo of the level information (`Cell.levelInfoM`), so that each cell
is hashed once and not once for each cell above it. -/

namespace Compiled

/-- `collectCells.go` with the memo. -/
def collect : Nat → Cell → LevelMemo → Std.HashMap (Array UInt8) CellEntry →
    LevelMemo × Nat × Std.HashMap (Array UInt8) CellEntry
  | 0, _, memo, m => (memo, 0, m)
  | fuel + 1, c, memo, m =>
      let (h, memo) := c.hashBytesM memo
      match m.get? h.1 with
      | some e => (memo, e.merkleDepth, m.insert h.1 { e with refcnt := e.refcnt + 1 })
      | none =>
          let (memo, d, m) := c.refs.foldl (fun (memo, d, m) r =>
            let (memo, dr, m) := collect fuel r memo m
            (memo, Nat.max d dr, m)) (memo, 0, m)
          let d := Nat.min (merkleBump c d) 3
          (memo, d, m.insert h.1 { bits := c.bits.size, refcnt := 1, merkleDepth := d })

/-- `collectCells` from a memo, and the memo after it. -/
def collectCellsM (roots : List Cell) (memo : LevelMemo) : LevelMemo × Std.HashMap (Array UInt8) CellEntry :=
  roots.foldl (fun (s : LevelMemo × Std.HashMap (Array UInt8) CellEntry) r =>
    let r := collect (Cell.maxDepth + 2) r s.1 s.2
    (r.1, r.2.2)) (memo, {})

def collectCells (roots : List Cell) : Std.HashMap (Array UInt8) CellEntry := (collectCellsM roots .empty).2

theorem collect_snd (fuel : Nat) (c : Cell) (memo : LevelMemo) (m : Std.HashMap (Array UInt8) CellEntry) :
    (collect fuel c memo m).2 = collectCells.go fuel c m := by
  induction fuel generalizing c memo m with
  | zero => rfl
  | succ fuel ih =>
    have hf : ∀ (l : List Cell) (memo : LevelMemo) (d : Nat) (m : Std.HashMap (Array UInt8) CellEntry),
        (l.foldl (fun (s : LevelMemo × Nat × Std.HashMap (Array UInt8) CellEntry) r =>
          let q := collect fuel r s.1 s.2.2
          (q.1, Nat.max s.2.1 q.2.1, q.2.2)) (memo, d, m)).2 =
        l.foldl (fun (s : Nat × Std.HashMap (Array UInt8) CellEntry) r =>
          let q := collectCells.go fuel r s.2
          (Nat.max s.1 q.1, q.2)) (d, m) := by
      intro l
      induction l with
      | nil => intros; rfl
      | cons r l ihl =>
        intro memo d m
        rw [List.foldl_cons, List.foldl_cons, ihl]
        simp only [ih]
    rw [collect, collectCells.go]
    simp only [(c.hashBytesM memo).1.2]
    split
    · rfl
    · have h := hf c.refs.toList (c.hashBytesM memo).2 0 m
      rw [Array.foldl_toList, Array.foldl_toList] at h
      simp only [← h]

theorem collectCellsM_snd (roots : List Cell) (memo : LevelMemo) : (collectCellsM roots memo).2 = Tx.collectCells roots := by
  have h : ∀ (l : List Cell) (s : LevelMemo × Std.HashMap (Array UInt8) CellEntry),
      (l.foldl (fun (s : LevelMemo × Std.HashMap (Array UInt8) CellEntry) r =>
          let r := collect (Cell.maxDepth + 2) r s.1 s.2
          (r.1, r.2.2)) s).2 =
        l.foldl (fun m r => (collectCells.go (Cell.maxDepth + 2) r m).2) s.2 := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons r l ih =>
      intro s
      rw [List.foldl_cons, List.foldl_cons, ih]
      simp only [collect_snd]
  exact h roots (memo, {})

@[csimp] theorem collectCells_eq : @Tx.collectCells = @collectCells :=
  funext fun roots => (collectCellsM_snd roots .empty).symm

/-- The largest Merkle depth of `refs` in the statistic `m` of them. -/
def rootsDepth (m : Std.HashMap (Array UInt8) CellEntry) : List Cell → LevelMemo → Nat → Nat
  | [], _, d => d
  | r :: rs, memo, d =>
    let (h, memo) := r.hashBytesM memo
    rootsDepth m rs memo (Nat.max d (((m.get? h.1).map (·.merkleDepth)).getD 0))

theorem rootsDepth_eq (m : Std.HashMap (Array UInt8) CellEntry) (refs : List Cell) (memo : LevelMemo) (d : Nat) :
    rootsDepth m refs memo d =
      refs.foldl (fun d r => Nat.max d (((m.get? r.hashBytes).map (·.merkleDepth)).getD 0)) d := by
  induction refs generalizing memo d with
  | nil => rfl
  | cons r rs ih =>
    rw [rootsDepth, List.foldl_cons]
    simp only [ih, (r.hashBytesM memo).1.2]

/-- Whether the cells of a pair have different hashes, for some pair. -/
def hashesDiffer : List (Cell × Cell) → LevelMemo → Bool × LevelMemo
  | [], memo => (false, memo)
  | (a, b) :: l, memo =>
    let (x, memo) := a.hashBytesM memo
    let (y, memo) := b.hashBytesM memo
    if x.1 != y.1 then (true, memo) else hashesDiffer l memo

theorem hashesDiffer_fst (l : List (Cell × Cell)) (memo : LevelMemo) :
    (hashesDiffer l memo).1 = l.any fun (a, b) => a.hashBytes != b.hashBytes := by
  induction l generalizing memo with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    rw [hashesDiffer, List.any_cons]
    simp only [(a.hashBytesM memo).1.2, (b.hashBytesM (a.hashBytesM memo).2).1.2]
    split
    · rename_i h; rw [h]; rfl
    · rename_i h; rw [ih, Bool.not_eq_true _ |>.mp h]; rfl

/-- Whether two arrays of references differ, in number or in a hash. -/
def refsDiffer (old new : Array Cell) : Bool × LevelMemo :=
  if old.size != new.size then (true, .empty) else hashesDiffer (old.zip new).toList .empty

theorem refsDiffer_fst (old new : Array Cell) :
    (refsDiffer old new).1 = (old.size != new.size || (old.zip new).any fun (a, b) => a.hashBytes != b.hashBytes) := by
  rw [refsDiffer]
  cases old.size != new.size with
  | true => rfl
  | false => simp only [Bool.false_or, Bool.false_eq_true, if_false, hashesDiffer_fst, Array.any_toList]

/-- Whether a root of `refs` has a Merkle depth above `limit` in the statistic `m` of them. -/
def anyDeeper (m : Std.HashMap (Array UInt8) CellEntry) (limit : Nat) : List Cell → LevelMemo → Bool
  | [], _ => false
  | r :: rs, memo =>
    let (h, memo) := r.hashBytesM memo
    if ((m.get? h.1).map (·.merkleDepth)).getD 0 > limit then true else anyDeeper m limit rs memo

theorem anyDeeper_eq (m : Std.HashMap (Array UInt8) CellEntry) (limit : Nat) (refs : List Cell) (memo : LevelMemo) :
    anyDeeper m limit refs memo = refs.any fun r => ((m.get? r.hashBytes).map (·.merkleDepth)).getD 0 > limit := by
  induction refs generalizing memo with
  | nil => rfl
  | cons r rs ih =>
    rw [anyDeeper, List.any_cons]
    simp only [ih, (r.hashBytesM memo).1.2]
    by_cases h : ((m.get? r.hashBytes).map (·.merkleDepth)).getD 0 > limit <;> simp only [h, if_true, if_false, decide_true, decide_false,
      Bool.true_or, Bool.false_or]

/-- Whether two optional cells have the same hash. -/
def sameHash (a b : Option Cell) (memo : LevelMemo) : Bool × LevelMemo :=
  match a, b with
  | some x, some y =>
    let (x, memo) := x.hashBytesM memo
    let (y, memo) := y.hashBytesM memo
    (x.1 == y.1, memo)
  | none, none => (true, memo)
  | _, _ => (false, memo)

theorem sameHash_fst (a b : Option Cell) (memo : LevelMemo) :
    (sameHash a b memo).1 =
      match a, b with
      | some x, some y => x.hashBytes == y.hashBytes
      | none, none => true
      | _, _ => false := by
  cases a <;> cases b <;> try rfl
  rename_i x y
  simp only [sameHash, (x.hashBytesM memo).1.2, (y.hashBytesM (x.hashBytesM memo).2).1.2]

end Compiled

/-- The number of distinct cells and their bits. -/
def cellsAndBits (m : Std.HashMap (Array UInt8) CellEntry) : Nat × Nat :=
  m.fold (fun (c, b) _ e => (c + 1, b + e.bits)) (0, 0)

/-- `CellStorageStat::compute_used_storage` of a slice: the slice as a root cell (its bits), and the
distinct cells it references. -/
def sliceStorage (s : Slice) : Nat × Nat × Nat :=
  let refs := (s.cell.refs.extract s.refPos s.cell.refs.size).toList
  let m := collectCells refs
  let (c, b) := cellsAndBits m
  let depth := refs.foldl (fun d r => Nat.max d ((m.get? r.hashBytes).map (·.merkleDepth) |>.getD 0)) 0
  (c + 1, b + s.bitsRemaining, depth)

/-- `sliceStorage` for compiled code: one memo for the statistic and the depths. -/
def Compiled.sliceStorage (s : Slice) : Nat × Nat × Nat :=
  let refs := (s.cell.refs.extract s.refPos s.cell.refs.size).toList
  let (memo, m) := collectCellsM refs .empty
  let (c, b) := cellsAndBits m
  (c + 1, b + s.bitsRemaining, rootsDepth m refs memo 0)

@[csimp] theorem Compiled.sliceStorage_eq : @Tx.sliceStorage = @Compiled.sliceStorage := by
  funext s
  simp only [Tx.sliceStorage, Compiled.sliceStorage, rootsDepth_eq, collectCellsM_snd]

/-- `AccountStorageStat::get_dict_hash` of a fresh statistic of `roots`: the dictionary of the
distinct cells (`HashmapE 256`: refcnt:uint32 max_merkle_depth:uint2), its root hash (zero if empty). -/
def storageDictHash (m : Std.HashMap (Array UInt8) CellEntry) : Option BitString := do
  let entries := m.toArray.qsort (fun a b => bytesToNatBE a.1 < bytesToNatBE b.1)
  let root ← entries.foldlM (init := (none : Option Cell)) fun root (h, e) =>
    let val : Builder := { bits := natToBits e.refcnt 32 ++ natToBits e.merkleDepth 2, refs := #[] }
    match dictSetBuilderWithCells root (bytesToBits h) val .set with
    | .ok (r, _, _, _) => some r
    | .error _ => none
  return match root with
    | none => natToBits 0 256
    | some c => bytesToBits c.hashBytes

/-! `storageDictHash` for compiled code: the keys, of 32 bytes, are sorted by their bytes and not by the numbers they write,
which two calls of `bytesToNatBE` made for every comparison. -/

namespace Compiled

/-- Whether the bytes of `a` come before those of `b`, from the index `i` on, `n` bytes. -/
def bytesLt (a b : Array UInt8) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, i =>
    let x := a[i]!
    let y := b[i]!
    if x < y then true else if y < x then false else bytesLt a b n (i + 1)

/-- `bytesToNatBE a < bytesToNatBE b`. -/
def keyLt (a b : Array UInt8) : Bool :=
  if a.size = b.size then bytesLt a b a.size 0 else bytesToNatBE a < bytesToNatBE b

/-- The number `l` writes after `acc`. -/
def natBE (l : List UInt8) (acc : Nat) : Nat := l.foldl (fun acc b => (acc <<< 8) + b.toNat) acc

theorem natBE_acc (l : List UInt8) (acc : Nat) : natBE l acc = acc * 256 ^ l.length + natBE l 0 := by
  induction l generalizing acc with
  | nil => simp [natBE]
  | cons x l ih =>
    have h : ∀ acc, natBE (x :: l) acc = natBE l ((acc <<< 8) + x.toNat) := fun _ => rfl
    rw [h, h, ih, ih ((0 <<< 8) + x.toNat), List.length_cons, Nat.pow_succ, Nat.shiftLeft_eq]
    simp only [Nat.zero_shiftLeft, Nat.zero_add, Nat.add_mul, Nat.add_assoc, Nat.reducePow]
    rw [Nat.mul_assoc, Nat.mul_comm 256]

theorem natBE_lt (l : List UInt8) : natBE l 0 < 256 ^ l.length := by
  induction l with
  | nil => simp [natBE]
  | cons x l ih =>
    have h : natBE (x :: l) 0 = natBE l x.toNat := by simp [natBE]
    have hx : x.toNat + 1 ≤ 256 := x.toNat_lt
    have hm := Nat.mul_le_mul_right (256 ^ l.length) hx
    rw [h, natBE_acc, List.length_cons, Nat.pow_succ, Nat.mul_comm (256 ^ l.length)]
    rw [Nat.add_mul] at hm
    omega

theorem bytesLt_eq (a b : Array UInt8) (n i : Nat) (ha : i + n = a.size) (hb : i + n = b.size) :
    bytesLt a b n i = decide (natBE (a.toList.drop i) 0 < natBE (b.toList.drop i) 0) := by
  induction n generalizing i with
  | zero => rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp; omega)]; rfl
  | succ n ih =>
    have hia : i < a.toList.length := by simp; omega
    have hib : i < b.toList.length := by simp; omega
    have h : ∀ (x : UInt8) (l : List UInt8), natBE (x :: l) 0 = x.toNat * 256 ^ l.length + natBE l 0 := fun x l => by
      rw [← natBE_acc]; simp [natBE]
    rw [bytesLt, ih _ (by omega) (by omega), List.drop_eq_getElem_cons hia, List.drop_eq_getElem_cons hib, h, h,
      show a[i]! = a.toList[i] by simp [getElem!_pos a i (by omega)],
      show b[i]! = b.toList[i] by simp [getElem!_pos b i (by omega)]]
    have hla : (a.toList.drop (i + 1)).length = n := by simp; omega
    have hlb : (b.toList.drop (i + 1)).length = n := by simp; omega
    have h1 := natBE_lt (a.toList.drop (i + 1))
    have h2 := natBE_lt (b.toList.drop (i + 1))
    rw [hla] at h1 ⊢
    rw [hlb] at h2 ⊢
    generalize natBE (a.toList.drop (i + 1)) 0 = u at *
    generalize natBE (b.toList.drop (i + 1)) 0 = v at *
    generalize a.toList[i] = x
    generalize b.toList[i] = y
    simp only [UInt8.lt_iff_toNat_lt]
    have less : ∀ p q u v : Nat, p < q → u < 256 ^ n → p * 256 ^ n + u < q * 256 ^ n + v := fun p q u v hpq hu => by
      have := Nat.mul_le_mul_right (256 ^ n) (show p + 1 ≤ q from hpq)
      rw [Nat.add_mul] at this
      omega
    split
    · rename_i hxy; exact (decide_eq_true (less _ _ _ _ hxy h1)).symm
    · split
      · rename_i hyx; exact (decide_eq_false (Nat.not_lt.mpr (Nat.le_of_lt (less _ _ _ _ hyx h2)))).symm
      · rw [show x.toNat = y.toNat by omega]; simp

theorem keyLt_eq (a b : Array UInt8) : keyLt a b = decide (bytesToNatBE a < bytesToNatBE b) := by
  have h : ∀ a : Array UInt8, bytesToNatBE a = natBE (a.toList.drop 0) 0 := fun a => by
    rw [bytesToNatBE, ← Array.foldl_toList]; rfl
  rw [keyLt]
  split
  · rename_i hs; rw [bytesLt_eq a b _ 0 (by omega) (by omega), h, h]
  · rfl

def storageDictHash (m : Std.HashMap (Array UInt8) CellEntry) : Option BitString := do
  let entries := m.toArray.qsort (fun a b => keyLt a.1 b.1)
  let root ← entries.foldlM (init := (none : Option Cell)) fun root (h, e) =>
    let val : Builder := { bits := natToBits e.refcnt 32 ++ natToBits e.merkleDepth 2, refs := #[] }
    match dictSetBuilderWithCells root (bytesToBits h) val .set with
    | .ok (r, _, _, _) => some r
    | .error _ => none
  return match root with
    | none => natToBits 0 256
    | some c => bytesToBits c.hashBytes

@[csimp] theorem storageDictHash_eq : @Tx.storageDictHash = @storageDictHash := by
  funext m
  simp only [Tx.storageDictHash, storageDictHash, keyLt_eq]

end Compiled

end TvmLean.Tx
