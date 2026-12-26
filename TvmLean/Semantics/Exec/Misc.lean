import TvmLean.Semantics.Exec.Common

namespace TvmLean

open Std

structure DataSizeAcc where
  visited : HashSet ByteArray
  cells : Nat
  bits : Nat
  refs : Nat

def DataSizeAcc.empty : DataSizeAcc :=
  { visited := {}
    cells := 0
    bits := 0
    refs := 0 }

def DataSizeAcc.visitCell (limit : Nat) (c : Cell) (acc : DataSizeAcc) : Except Excno DataSizeAcc := do
  let h : ByteArray := ByteArray.mk (Cell.hashBytes c)
  if acc.visited.contains h then
    return acc
  if acc.cells ≥ limit then
    throw .cellOv
  let acc :=
    { visited := acc.visited.insert h
      cells := acc.cells + 1
      bits := acc.bits + c.bits.size
      refs := acc.refs + c.refs.size }
  let mut acc := acc
  for hr : r in c.refs do
    acc ← DataSizeAcc.visitCell limit r acc
  return acc
termination_by sizeOf c
decreasing_by
  all_goals
    have h1 := Array.sizeOf_lt_of_mem hr
    cases c
    simp_all
    omega

def VM.visitDataSizeCell (limit : Nat) (c : Cell) (acc : DataSizeAcc) : VM DataSizeAcc := do
  let h : ByteArray := ByteArray.mk (Cell.hashBytes c)
  if acc.visited.contains h then
    return acc
  if acc.cells ≥ limit then
    throw .cellOv
  -- Match C++ `VmStorageStat::add_storage`: loading a newly visited cell charges cell-load gas. It
  -- is `load_cell_slice_special` (boc.cpp:1257): a library cell stays as it is, no library is loaded.
  VM.registerCellLoadSpecial c
  let acc :=
    { visited := acc.visited.insert h
      cells := acc.cells + 1
      bits := acc.bits + c.bits.size
      refs := acc.refs + c.refs.size }
  let mut acc := acc
  for hr : r in c.refs do
    acc ← VM.visitDataSizeCell limit r acc
  return acc
termination_by sizeOf c
decreasing_by
  all_goals
    have h1 := Array.sizeOf_lt_of_mem hr
    cases c
    simp_all
    omega

/-! `VM.visitDataSizeCell` for compiled code: the hashes with a memo of the level information (`Cell.levelInfoM`), so that
each cell is hashed once and not once for each cell above it. -/

mutual
def VM.visitDataSizeCellM (limit : Nat) : (c : Cell) → (acc : DataSizeAcc) → LevelMemo → VM (DataSizeAcc × LevelMemo)
  | ⟨bits, ⟨refs⟩, special, levelMask⟩, acc, memo => do
    let c : Cell := ⟨bits, ⟨refs⟩, special, levelMask⟩
    let (h, memo) := c.hashBytesM memo
    if acc.visited.contains (ByteArray.mk h.1) then
      return (acc, memo)
    if acc.cells ≥ limit then
      throw .cellOv
    VM.registerCellLoadHash h.1
    VM.visitDataSizeCellsM limit refs
      { visited := acc.visited.insert (ByteArray.mk h.1)
        cells := acc.cells + 1
        bits := acc.bits + c.bits.size
        refs := acc.refs + c.refs.size } memo
termination_by structural c => c
def VM.visitDataSizeCellsM (limit : Nat) : (rs : List Cell) → (acc : DataSizeAcc) → LevelMemo → VM (DataSizeAcc × LevelMemo)
  | [], acc, memo => pure (acc, memo)
  | r :: rs, acc, memo => do
    let (acc, memo) ← VM.visitDataSizeCellM limit r acc memo
    VM.visitDataSizeCellsM limit rs acc memo
termination_by structural rs => rs
end

mutual
theorem VM.visitDataSizeCellM_fst (limit : Nat) : (c : Cell) → (acc : DataSizeAcc) → (memo : LevelMemo) →
    Prod.fst <$> VM.visitDataSizeCellM limit c acc memo = VM.visitDataSizeCell limit c acc
  | ⟨bits, ⟨refs⟩, special, levelMask⟩, acc, memo => by
    rw [VM.visitDataSizeCellM, VM.visitDataSizeCell]
    simp only [(Cell.hashBytesM _ memo).1.2, VM.registerCellLoadHash_eq]
    have h := fun acc memo => VM.visitDataSizeCellsM_fst limit refs acc memo
    split
    · simp
    · split
      · rfl
      · simp only [map_bind, pure_bind, h]
        simp
termination_by structural c => c
theorem VM.visitDataSizeCellsM_fst (limit : Nat) : (rs : List Cell) → (acc : DataSizeAcc) → (memo : LevelMemo) →
    Prod.fst <$> VM.visitDataSizeCellsM limit rs acc memo = rs.foldlM (fun acc r => VM.visitDataSizeCell limit r acc) acc
  | [], acc, memo => by rw [VM.visitDataSizeCellsM]; simp
  | r :: rs, acc, memo => by
    rw [VM.visitDataSizeCellsM, List.foldlM_cons, ← VM.visitDataSizeCellM_fst limit r acc memo]
    simp only [map_bind, bind_map_left, VM.visitDataSizeCellsM_fst limit rs]
termination_by structural rs => rs
end

def VM.visitDataSizeCellCompiled (limit : Nat) (c : Cell) (acc : DataSizeAcc) : VM DataSizeAcc :=
  Prod.fst <$> VM.visitDataSizeCellM limit c acc .empty

@[csimp] theorem VM.visitDataSizeCell_eq_compiled : @VM.visitDataSizeCell = @VM.visitDataSizeCellCompiled := by
  funext limit c acc
  rw [VM.visitDataSizeCellCompiled, VM.visitDataSizeCellM_fst]

def VM.execCdataSize (quiet : Bool) : VM Unit := do
  VM.checkUnderflow 2
  -- C++ `exec_compute_data_size`: `pop_int` (NaN allowed), the cell or slice, then range_chk for
  -- a bound that is NaN or negative
  let bound ← VM.popInt
  let c? ← VM.popMaybeCell
  let n : Int ←
    match bound with
    | .nan => throw .rangeChk
    | .num n => if n < 0 then throw .rangeChk else pure n
  let maxBoundNat : Nat := (1 <<< 63) - 1
  let maxBound : Int := Int.ofNat maxBoundNat
  let limit : Nat := if n > maxBound then maxBoundNat else n.toNat
  match c? with
  | none =>
      VM.pushSmallInt 0
      VM.pushSmallInt 0
      VM.pushSmallInt 0
      if quiet then
        VM.pushSmallInt (-1)
  | some c =>
      try
        let acc ← VM.visitDataSizeCell limit c DataSizeAcc.empty
        VM.pushSmallInt (Int.ofNat acc.cells)
        VM.pushSmallInt (Int.ofNat acc.bits)
        VM.pushSmallInt (Int.ofNat acc.refs)
        if quiet then
          VM.pushSmallInt (-1)
      catch
      | .cellOv =>
          if quiet then
            VM.pushSmallInt 0
          else
            throw .cellOv
      | e =>
          throw e

def VM.execSdataSize (quiet : Bool) : VM Unit := do
  VM.checkUnderflow 2
  -- C++ `exec_compute_data_size`: `pop_int` (NaN allowed), the cell or slice, then range_chk for
  -- a bound that is NaN or negative
  let bound ← VM.popInt
  let s ← VM.popSlice
  let n : Int ←
    match bound with
    | .nan => throw .rangeChk
    | .num n => if n < 0 then throw .rangeChk else pure n
  let maxBoundNat : Nat := (1 <<< 63) - 1
  let maxBound : Int := Int.ofNat maxBoundNat
  let limit : Nat := if n > maxBound then maxBoundNat else n.toNat
  let mut acc : DataSizeAcc :=
    { DataSizeAcc.empty with bits := s.bitsRemaining, refs := s.refsRemaining }
  let mut ok : Bool := true
  for i in [s.refPos:s.cell.refs.size] do
    let c := s.cell.refs[i]!
    try
      let acc' ← VM.visitDataSizeCell limit c acc
      acc := acc'
    catch
    | .cellOv =>
        ok := false
        break
    | e =>
        throw e

  if ok then
    VM.pushSmallInt (Int.ofNat acc.cells)
    VM.pushSmallInt (Int.ofNat acc.bits)
    VM.pushSmallInt (Int.ofNat acc.refs)
    if quiet then
      VM.pushSmallInt (-1)
  else
    if quiet then
      VM.pushSmallInt 0
    else
      throw .cellOv

set_option maxHeartbeats 1000000 in
def execInstrMisc (i : Instr) (next : VM Unit) : VM Unit := do
  match i with
  | .cellExt (.cdataSize quiet) => VM.execCdataSize quiet
  | .cellExt (.sdataSize quiet) => VM.execSdataSize quiet
  | _ => next

end TvmLean
