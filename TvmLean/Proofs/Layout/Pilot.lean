import TvmLean.Proofs.Check.Layout

/-!
# The layout of the data: small checks of the steps

Each read of an unknown rest splits it, each read of a known part is computed, at offsets that are not
literals too, and the data left at the end of a path is matched with an invariant (the steps of
TvmLean/Proofs/Check/Layout.lean, one by one, on goals of the form the runs leave).
-/

namespace TvmLean.Layout.Pilot

open TvmLean.Check TvmLean.Layout

set_option maxRecDepth 100000

/-- `LDU 64` after an address: the rest is a number and a new rest. -/
example (P : Nat → Prop) (c : Cell) (a : Addr) (rest : BitString) (hb : c.bits = a.bits ++ rest)
    (h : 64 ≤ rest.size) (g : ∀ x (r : BitString), c.bits = a.bits ++ (natToBits x 64 ++ r) → x < 2 ^ 64 → P x) :
    P (bitsToNat (Array.extract rest 0 64)) := by
  check_layout_split
  exact g _ _ hb (by omega)

/-- `LDI 64`. -/
example (P : Int → Prop) (c : Cell) (a : Addr) (rest : BitString) (hb : c.bits = a.bits ++ rest)
    (h : 64 ≤ rest.size) (g : ∀ x (r : BitString), c.bits = a.bits ++ (twosBits x 64 ++ r) → P x) :
    P (bitsToIntSignedTwos (Array.extract rest 0 64)) := by
  check_layout_split
  exact g _ _ hb

/-- `LDGRAMS`: the length, then the amount, at an offset that depends on the length. -/
example (P : Nat → Slice → Prop) (c : Cell) (a : Addr) (rest : BitString) (hb : c.bits = a.bits ++ rest)
    (h : 4 ≤ rest.size) (h' : 271 + bitsToNat (Array.extract rest 0 4) * 8 ≤ c.bits.size)
    (g : ∀ l x (r : BitString), c.bits = a.bits ++ (natToBits l 4 ++ (natToBits x (l * 8) ++ r)) → x < 2 ^ 120 →
      P x ⟨c, 271 + l * 8, 0⟩) :
    P (bitsToNat (Array.extract c.bits 271 (271 + bitsToNat (Array.extract rest 0 4) * 8)))
      ⟨c, 271 + bitsToNat (Array.extract rest 0 4) * 8, 0⟩ := by
  simp only [check_run_simp]
  check_layout_split
  check_layout_split
  exact g _ _ _ hb (by omega)

/-- `LDMSGADDR` of an address the invariant names, then of the rest. -/
example (P : Slice → Prop) (c : Cell) (i gv : Nat) (a : Addr) (rest : BitString)
    (hb : c.bits = natToBits i 64 ++ (a.bits ++ rest)) (hr : c.refs = #[])
    (g1 : P (Slice.ofCell (Cell.mkOrdinary a.bits #[]))) (g2 : ∀ b, P (Slice.ofCell (Cell.mkOrdinary b #[]))) :
    (match Slice.skipMessageAddr ⟨c, 64, 0⟩ gv with
      | .ok t => P (Slice.ofCell (Slice.prefixCell ⟨c, 64, 0⟩ t))
      | .error _ => False) ∧
    (match Slice.skipMessageAddr ⟨c, 331, 0⟩ gv with
      | .ok t => P (Slice.ofCell (Slice.prefixCell ⟨c, 331, 0⟩ t))
      | .error _ => True) := by
  constructor
  · simp only [check_run_simp]
    exact g1
  · check_layout_split
    simp only [check_run_simp]
    exact g2 _

/-- `LDDICT` of an unknown rest: the bit read in the condition, then the reference. -/
example (P : Value → Slice → Prop) (c : Cell) (a : Addr) (rest : BitString) (rr : Array Cell)
    (hb : c.bits = a.bits ++ rest) (hr : c.refs = rr)
    (g0 : P .null ⟨c, 268, 0⟩) (g1 : ∀ r, P (.cell r) ⟨c, 268, 1⟩) :
    if 1 ≤ rest.size ∧ (if (rest.extract 0 1)[0]! = true then 1 else 0) ≤ rr.size then
      P (if (rest.extract 0 1)[0]! = true then .cell rr[0]! else .null)
        ⟨c, 268, if (rest.extract 0 1)[0]! = true then 1 else 0⟩
    else True := by
  check_layout_split
  · check_layout_split
    · exact g0
    · by_cases h : 1 ≤ rr.size
      · rw [if_pos h]
        check_layout_split
        exact g1 _
      · rw [if_neg h]; trivial
  · rw [if_neg (by omega)]; trivial

/-- A number read past bits the code skipped (`SDSKIPFIRST`). -/
example (P : Nat → Prop) (c : Cell) (a : Addr) (rest : BitString) (hb : c.bits = a.bits ++ rest)
    (h : 32 ≤ rest.size) (h' : 96 ≤ rest.size)
    (g : ∀ (f : BitString) x (r : BitString), c.bits = a.bits ++ (f ++ (natToBits x 64 ++ r)) → f.size = 32 → P x) :
    P (bitsToNat (Slice.readBits ⟨c, 299, 0⟩ 64)) := by
  simp only [check_run_simp]
  check_layout_split
  check_layout_split
  exact g _ _ _ hb (by assumption)

/-- The sender's address: any slice of a message. -/
example (P : Slice → Prop) (sl : Slice) (g : ∀ a : Addr, a.Ok → P (Slice.ofCell (Cell.mkOrdinary a.bits #[]))) :
    match Slice.skipStdMessageAddr ⟨sl.cell, sl.bitPos + 32, sl.refPos⟩ with
    | .ok t => P (Slice.ofCell (Slice.prefixCell ⟨sl.cell, sl.bitPos + 32, sl.refPos⟩ t))
    | .error _ => True := by
  check_layout_split
  exact g _ haddrOk

/-- The end of a path: the data written, an optional address and a dictionary among its fields. -/
example (admin p : Addr) (info r : Cell) (f : Nat) (hf : ¬ 16 ≤ (natLenBits f + 7) / 8) (ha : admin.Ok) (hp : p.Ok) :
    ∃ pending fee entries,
      Layout.Is (some (Cell.mkOrdinary (admin.bits ++ p.bits ++ (natToBits ((natLenBits f + 7) / 8) 4 ++
        natToBits f ((natLenBits f + 7) / 8 * 8)) ++ #[true]) (#[r].push info)))
      [.stdAddr admin, .optStdAddr pending, .coins fee, .dict entries, .ref info] := by
  run_tac do
    Lean.Elab.Tactic.replaceMainGoal (← closeData (← Lean.Elab.Tactic.getMainGoal) #[])

/-- The data starts with fields and nothing follows them. -/
example (i : Nat) (a : Addr) (content : Cell) (ha : a.Ok) (hi : i < 2 ^ 64) :
    Layout.Starts (some (Cell.mkOrdinary (natToBits i 64 ++ a.bits) (#[].push content))) [.uint 64 i, .stdAddr a] := by
  run_tac do
    Lean.Elab.Tactic.replaceMainGoal (← closeData (← Lean.Elab.Tactic.getMainGoal) #[])

end TvmLean.Layout.Pilot
