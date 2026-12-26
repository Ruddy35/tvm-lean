import TvmLean.Proofs.Tx.Standard

/-!
# What a signature leaves open of a message

A signature is good for a part of the body of the message (`Tx.SigPlace`). What is beside it anybody can write who has a signed message. With the signature first and all after it signed
(`.after 0`), or last and all before it signed (`.last`), nothing is beside it: two bodies with the same signature and the same signed part are the same (`whole_after`, `whole_last`). So of these
two places `contract-check --standard` asks no further; of the others it asks whether the contract reads what is not signed (tools/contract-check/standard_rests.py).
-/

namespace TvmLean.Tx

theorem extract_cut {α : Type} (a : Array α) {p q r : Nat} (h : p ≤ q) (h' : q ≤ r) : a.extract p r = a.extract p q ++ a.extract q r := by
  rw [Array.extract_append_extract, Nat.min_eq_left h, Nat.max_eq_right h']

theorem extract_min {α : Type} (a : Array α) (i j : Nat) : a.extract i (min j a.size) = a.extract i j := by
  apply Array.ext
  · simp only [Array.size_extract]; omega
  · intro k _ _; simp only [Array.getElem_extract]

/-- The signature in the first 512 bits, all after them signed: the signature and what is signed are the whole body. -/
theorem SigPlace.whole_after {b b' : Slice} (h : b.haveBits 512 = true) (h' : b'.haveBits 512 = true) (hs : (SigPlace.after 0).bits b = (SigPlace.after 0).bits b')
    (hc : (SigPlace.after 0).cell b = (SigPlace.after 0).cell b') : b.toCellRemaining = b'.toCellRemaining := by
  simp only [Slice.haveBits, decide_eq_true_eq] at h h'
  simp only [SigPlace.bits, SigPlace.cell, Slice.readBits, Slice.advanceBits, Slice.toCellRemaining, Cell.mkOrdinary, Nat.add_zero, Nat.zero_add, Cell.mk.injEq, true_and] at hs hc ⊢
  refine ⟨?_, hc.2⟩
  rw [extract_cut b.cell.bits (Nat.le_add_right b.bitPos 512) h, extract_cut b'.cell.bits (Nat.le_add_right b'.bitPos 512) h', hs, hc.1]

/-- The signature in the last 512 bits, all before them signed: the same. -/
theorem SigPlace.whole_last {b b' : Slice} (h : b.haveBits 512 = true) (h' : b'.haveBits 512 = true) (hs : SigPlace.last.bits b = SigPlace.last.bits b')
    (hc : SigPlace.last.cell b = SigPlace.last.cell b') : b.toCellRemaining = b'.toCellRemaining := by
  simp only [Slice.haveBits, decide_eq_true_eq] at h h'
  simp only [SigPlace.bits, SigPlace.cell, Slice.readBits, Slice.advanceBits, Slice.bitsRemaining, Slice.toCellRemaining, Cell.mkOrdinary, Cell.mk.injEq, true_and] at hs hc ⊢
  refine ⟨?_, hc.2⟩
  have e : b.bitPos + (b.cell.bits.size - b.bitPos - 512) + 512 = b.cell.bits.size := by omega
  have e' : b'.bitPos + (b'.cell.bits.size - b'.bitPos - 512) + 512 = b'.cell.bits.size := by omega
  rw [e] at hs; rw [e'] at hs
  rw [extract_cut b.cell.bits (q := b.bitPos + (b.cell.bits.size - b.bitPos - 512)) (by omega) (by omega),
    extract_cut b'.cell.bits (q := b'.bitPos + (b'.cell.bits.size - b'.bitPos - 512)) (by omega) (by omega), hs, hc.1]

/-- The signature at the bit `q`, all after it signed, the counter behind it: a body with the same signed part has the same number there. (What the page calls "the counter is signed".) -/
theorem SigPlace.counter_after {b b' : Slice} {q at' w : Nat} (hq : q + 512 ≤ at') (hc : (SigPlace.after q).cell b = (SigPlace.after q).cell b') :
    (b.advanceBits at').readBits w = (b'.advanceBits at').readBits w := by
  simp only [SigPlace.cell, Slice.readBits, Slice.advanceBits, Slice.toCellRemaining, Cell.mkOrdinary, Cell.mk.injEq] at hc ⊢
  have cut (s : Slice) : s.cell.bits.extract (s.bitPos + at') (s.bitPos + at' + w) =
      (s.cell.bits.extract (s.bitPos + (q + 512)) s.cell.bits.size).extract (at' - (q + 512)) (at' - (q + 512) + w) := by
    rw [Array.extract_extract, show s.bitPos + (q + 512) + (at' - (q + 512)) = s.bitPos + at' by omega,
      show s.bitPos + (q + 512) + (at' - (q + 512) + w) = s.bitPos + at' + w by omega]
    exact (extract_min _ _ _).symm
  rw [cut b, cut b', hc.1]

end TvmLean.Tx
