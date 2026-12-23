import TvmLean.Proofs.Check.Layout
import TvmLean.Proofs.Check.SliceView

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

/-- A message's body: its first read gives it a layout, a field read is a variable. -/
example (P : Nat → Slice → Prop) (body : Slice) (h : body.bitPos + 32 ≤ body.cell.bits.size)
    (g : ∀ x c p r, x < 2 ^ 32 → P x ⟨c, p + 32, r⟩) :
    P (bitsToNat (body.readBits 32)) ⟨body.cell, body.bitPos + 32, body.refPos⟩ := by
  check_slice_view
  check_layout_split
  exact g _ _ _ _ (by omega)

/-- Reads inside a part the code passed first: an amount before the address it has read. -/
example (P : Nat → Nat → Prop) (c : Cell) (f rest : BitString) (x : Nat) (hb : c.bits = natToBits x 4 ++ (f ++ rest))
    (hx : x < 16) (hf : f.size = x * 8 + 68) (h : 32 ≤ rest.size) (g : ∀ y z, z < 2 ^ 64 → P y z) :
    P (bitsToNat (c.bits.extract 4 (4 + x * 8))) (bitsToNat (c.bits.extract (4 + x * 8) (68 + x * 8))) := by
  simp only [check_run_simp]
  check_layout_split
  check_layout_split
  exact g _ _ (by omega)

/-- The length of bits cut at a place the run knows only by bounds (an invariant that names the bits of an
address and the 64 after them, read at the end `q` of the address the code found). -/
example (o i : BitString) (x q : Nat) (hi : i.size = 64) (h : q + 64 ≤ o.size + 64) :
    ∃ i' : BitString, o ++ (i.extract (0 - o.size) (q - o.size) ++ natToBits x 64) = o ++ i' ∧ i'.size = 64 := by
  run_tac do
    Lean.Elab.Tactic.replaceMainGoal (← closeData (← Lean.Elab.Tactic.getMainGoal) #[])

/-- `LDMSGADDR` of a slice the run knows nothing of. -/
example (P : Slice → Slice → Prop) (sl : Slice) (gv : Nat)
    (g : ∀ b c p r, P (Slice.ofCell (Cell.mkOrdinary b #[])) ⟨c, p + 4 + b.size, r⟩) :
    match Slice.skipMessageAddr ⟨sl.cell, sl.bitPos + 4, sl.refPos⟩ gv with
    | .ok t => P (Slice.ofCell (Slice.prefixCell ⟨sl.cell, sl.bitPos + 4, sl.refPos⟩ t)) t
    | .error _ => True := by
  check_slice_view
  check_layout_split
  check_layout_split
  simp only [check_run_simp]
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using g _ _ _ _

/-- The end of a path: the data written, an optional address and a dictionary among its fields. -/
example (admin p : Addr) (info r : Cell) (f : Nat) (hf : ¬ 16 ≤ (natLenBits f + 7) / 8) (ha : admin.Ok) (hp : p.Ok) :
    ∃ pending fee entries,
      Layout.Is (some (Cell.mkOrdinary (admin.bits ++ p.bits ++ (natToBits ((natLenBits f + 7) / 8) 4 ++
        natToBits f ((natLenBits f + 7) / 8 * 8)) ++ #[true]) (#[r].push info)))
      [.stdAddr admin, .optStdAddr pending, .coins fee, .dict entries, .ref info] := by
  run_tac do
    Lean.Elab.Tactic.replaceMainGoal (← closeData (← Lean.Elab.Tactic.getMainGoal) #[])

/-- A dictionary alone among the references of the data. -/
example (x : Nat) (r : Cell) (hx : x < 2 ^ 32) (hr : Dict.WF (some r) 64) :
    ∃ r', Layout.Is (some (Cell.mkOrdinary (natToBits x 32 ++ #[true]) #[r])) [.uint 32 x, .dict r'] ∧ Dict.WF r' 64 := by
  run_tac do
    Lean.Elab.Tactic.replaceMainGoal (← closeData (← Lean.Elab.Tactic.getMainGoal) #[])

/-- Numbers the code stored as constants: the bits are written out in the data. -/
example (x : Nat) (a : Addr) (hx : x < 2 ^ 16) (ha : a.Ok) :
    (∃ y z f, Layout.Is (some (Cell.mkOrdinary (natToBits x 16 ++ #[false, false, false, true, true]) #[]))
      [.uint 16 y, .uint 3 z, .int 1 f, .int 1 f]) ∧
    ∃ y z, Layout.Is (some (Cell.mkOrdinary (#[true, false] ++ a.bits ++ #[false, true, true, false]) #[]))
      [.uint 2 y, .stdAddr a, .int 4 z] := by
  constructor <;>
  run_tac do
    Lean.Elab.Tactic.replaceMainGoal (← closeData (← Lean.Elab.Tactic.getMainGoal) #[])

/-- A cell inside the data, written anew or left as it was: what the invariant says of its fields. -/
example (owner : Addr) (t cfg lim : Cell) (x : Nat) (rest : BitString) (rr : Array Cell) (ho : owner.Ok) (hx : x < 2 ^ 16)
    (hs : cfg.special = false) (hb : cfg.bits = natToBits x 16 ++ rest) (hr : cfg.refs = rr) (h : x ≤ 1000) :
    (∃ config fee, Layout.Starts (some (Cell.mkOrdinary owner.bits (#[Cell.mkOrdinary (natToBits x 16) #[lim]].push t)))
      [.stdAddr owner, .ref config] ∧ Layout.At config [.uint 16 fee] ∧ fee ≤ 1000) ∧
    ∃ config fee, Layout.Starts (some (Cell.mkOrdinary owner.bits (#[cfg].push t))) [.stdAddr owner, .ref config] ∧
      Layout.At config [.uint 16 fee] ∧ fee ≤ 1000 := by
  constructor <;>
  run_tac do
    Lean.Elab.Tactic.replaceMainGoal (← closeData (← Lean.Elab.Tactic.getMainGoal) #[])

/-- An address read where the invariant names bits only (`.raw`): the bits read anew, what the invariant
says of them kept. -/
example (P : Slice → Prop) (c : Cell) (gv i : Nat) (owner : BitString) (hb : c.bits = owner ++ natToBits i 64)
    (hr : c.refs = #[]) (g : ∀ b, P (Slice.ofCell (Cell.mkOrdinary b #[]))) :
    match Slice.skipMessageAddr ⟨c, 0, 0⟩ gv with
    | .ok t => P (Slice.ofCell (Slice.prefixCell ⟨c, 0, 0⟩ t))
    | .error _ => True := by
  check_layout_split
  check_layout_split
  simp only [check_run_simp]
  exact g _

/-- The data starts with fields and nothing follows them. -/
example (i : Nat) (a : Addr) (content : Cell) (ha : a.Ok) (hi : i < 2 ^ 64) :
    Layout.Starts (some (Cell.mkOrdinary (natToBits i 64 ++ a.bits) (#[].push content))) [.uint 64 i, .stdAddr a] := by
  run_tac do
    Lean.Elab.Tactic.replaceMainGoal (← closeData (← Lean.Elab.Tactic.getMainGoal) #[])

end TvmLean.Layout.Pilot
