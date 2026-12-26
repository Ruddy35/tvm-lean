import TvmLean.Proofs.Fast.Decode
import TvmLean.Proofs.Fast.Run
import TvmLean.Proofs.Fast.MadeLemmas
import TvmLean.Proofs.Exec.Step
import TvmLean.Proofs.Exec.Tactic

/-!
# The instruction at a place of a code, by its first byte

`decodeFact? s sv rhs`: for a closed slice `s` (value `sv`) of a code, the proof of
`(s.bitsRemaining, s.opcode24, decodeCp0WithBits s) = rhs` from the theorem of its first byte
(TvmLean/Proofs/Fast/Decode.lean): the kernel reads the first bits and makes the few comparisons that theorem leaves.
The number of the bits of a cell is computed once for each cell.
-/

namespace TvmLean.Fast.Decode

open TvmLean Lean Meta

theorem bitsToNat_zeros (bs : BitString) (k : Nat) : bitsToNat (bs ++ Array.replicate k false) = bitsToNat bs * 2 ^ k := by
  rw [bitsToNat_eq_fast, bitsToNat_eq_fast]
  simp only [bitsToNatFast, Array.toList_append, List.foldl_append, Array.toList_replicate]
  rw [foldl_bits, List.length_replicate]
  have : ∀ k, (List.replicate k false).foldl (fun acc b => (acc <<< 1) + (if b then 1 else 0)) 0 = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.foldl_cons]; exact ih
  rw [this, Nat.add_zero]

theorem readBits_size_le {s : Slice} {m : Nat} (h : m ≤ s.bitsRemaining) : (s.readBits m).size = m := by
  simp only [Slice.bitsRemaining] at h
  simp only [Slice.readBits, Array.size_extract]; omega

theorem opcode24_head {s : Slice} {m : Nat} (h : s.bitsRemaining = m) (hm : m ≤ 24) : s.opcode24 = head s m * 2 ^ (24 - m) := by
  have e : Nat.min 24 s.bitsRemaining = m := by rw [h]; exact Nat.min_eq_right hm
  rw [← head_eq]
  unfold Slice.opcode24
  simp only [e, readBits_size_le (Nat.le_of_eq h.symm), bitsToNat_zeros]

theorem opcode24_head24 {s : Slice} (h : s.haveBits 24 = true) : s.opcode24 = head s 24 := by
  have h' : 24 ≤ s.bitsRemaining := by
    simp only [Slice.haveBits, decide_eq_true_eq] at h
    simp only [Slice.bitsRemaining]; omega
  have e : Nat.min 24 s.bitsRemaining = 24 := Nat.min_eq_left h'
  rw [← head_eq]
  unfold Slice.opcode24
  simp only [e, readBits_size_le h', bitsToNat_zeros, Nat.sub_self, Nat.pow_zero, Nat.mul_one]

/-- A place with 24 bits or more left. -/
theorem place24 {s : Slice} {size pos b op rem : Nat} {D d : Except Excno (Instr × Nat × Slice)} (hsize : s.cell.bits.size = size) (hpos : s.bitPos = pos)
    (hle : Nat.ble (pos + 24) size = true) (hrem : size - pos = rem)
    (hdec : s.haveBits 24 = true → head s 8 = b → decodeCp0WithBits s = D) (h : (head s 8, head s 24, D) = (b, op, d)) :
    (s.bitsRemaining, s.opcode24, decodeCp0WithBits s) = (rem, op, d) := by
  have hb : s.haveBits 24 = true := by
    simp only [Slice.haveBits, decide_eq_true_eq, hsize, hpos]
    exact Nat.le_of_ble_eq_true hle
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [opcode24_head24 hb, h2, hdec hb h1, h3, Slice.bitsRemaining, hsize, hpos, hrem]

/-- A place with 8 or 16 bits left. -/
theorem placeEnd {s : Slice} {size pos b v op rem : Nat} {D d : Except Excno (Instr × Nat × Slice)} (hsize : s.cell.bits.size = size) (hpos : s.bitPos = pos)
    (hrem : size - pos = rem) (hle : Nat.ble rem 24 = true) (hop : v * 2 ^ (24 - rem) = op)
    (hdec : s.bitsRemaining = rem → head s 8 = b → decodeCp0WithBits s = D) (h : (head s 8, head s rem, D) = (b, v, d)) :
    (s.bitsRemaining, s.opcode24, decodeCp0WithBits s) = (rem, op, d) := by
  have hr : s.bitsRemaining = rem := by rw [Slice.bitsRemaining, hsize, hpos, hrem]
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [opcode24_head hr (Nat.le_of_ble_eq_true hle), h2, hop, hdec hr h1, h3, hr]

/-- `Exec.decodeExprs` with small cells of its own in the place of the references of the cell: the decoder does not look into
them, and as terms they are `cellE.refs[k]!`. (A reference written out is the whole code under it, at every place of the code.) -/
def decodeExprs (cellE : Expr) (s : Slice) : MetaM (Expr × Option (Expr × Expr × Expr)) :=
  let marks := s.cell.refs.mapIdx fun k _ => Cell.mkOrdinary (natToBits (0x5a5a5a5a00 + k) 40) #[]
  Exec.decodeExprs cellE { s with cell := { s.cell with refs := marks } }

/-- The numbers of the bits of the cells of codes, proved. -/
initialize sizeCache : IO.Ref (Std.HashMap Expr (Name × MadeLemmas)) ← IO.mkRef {}

/-- A proof of `cell.bits.size = n`. -/
def sizeFact (cellE : Expr) (n : Nat) : MetaM Expr := do
  if let some (c, made) := (← sizeCache.get)[cellE]? then if ← made.still then return mkConst c
  let ty ← mkEq (← mkAppM ``Array.size #[← mkAppM ``Cell.bits #[cellE]]) (mkNatLit n)
  let name ← mkAuxLemma [] ty (← fastRflProof ty)
  let made ← madeLemmas #[mkConst name]
  sizeCache.modify (·.insert cellE (name, made))
  return mkConst name

/-- A proof of a closed equation: by the kernel as it is, or over the fast twins if it reads bits by the model's functions. -/
def closedEq (ty : Expr) : MetaM Expr := do
  let some (_, lhs, _) := ty.eq? | throwError "closedEq"
  let slow := (lhs.find? fun e => e.isConstOf ``Slice.readBits || e.isConstOf ``bitsToNat || e.isConstOf ``Slice.takeBitsAsNat ||
    e.isConstOf ``Slice.haveBits).isSome
  if slow then return ← fastRflProof ty
  return mkConst (← mkAuxLemma [] ty (← mkEqRefl lhs))

/-- See the module docstring; `s` a term `Slice.mk cell pos refPos` or one that unfolds to it, `cellE` its cell. `none`: no theorem
for its first byte. -/
def decodeFact? (s cellE : Expr) (sv : Slice) (decE : Expr) : MetaM (Option Expr) := do
  let rem := sv.bitsRemaining
  if rem < 8 then return none
  let n := if 24 ≤ rem then 24 else rem
  let b := bitsToNat (sv.readBits 8)
  let thm := thmName b n
  unless (← getEnv).contains thm do return none
  let hdec := mkApp (mkConst thm) s
  let .forallE _ _ (.forallE _ _ eq _) _ ← inferType hdec | return none
  let some (_, _, D) := eq.eq? | return none
  let size := sv.cell.bits.size
  let hsize ← sizeFact cellE size
  let lit := mkNatLit
  let rfl' (n : Nat) := mkEqRefl (lit n)
  let v := bitsToNat (sv.readBits n)
  let h ← closedEq (← mkEq (← mkAppM ``Prod.mk #[mkApp2 (mkConst ``head) s (lit 8), ← mkAppM ``Prod.mk #[mkApp2 (mkConst ``head) s (lit n), D]])
    (← mkAppM ``Prod.mk #[lit b, ← mkAppM ``Prod.mk #[lit v, decE]]))
  let tt := refl true
  if n == 24 then
    return some (mkAppN (mkConst ``place24) #[s, lit size, lit sv.bitPos, lit b, lit v, lit rem, D, decE, hsize, ← rfl' sv.bitPos, tt, ← rfl' rem, hdec, h])
  else
    let op := v * 2 ^ (24 - n)
    return some (mkAppN (mkConst ``placeEnd) #[s, lit size, lit sv.bitPos, lit b, lit v, lit op, lit rem, D, decE, hsize, ← rfl' sv.bitPos, ← rfl' rem, tt,
      ← rfl' op, hdec, h])

end TvmLean.Fast.Decode
