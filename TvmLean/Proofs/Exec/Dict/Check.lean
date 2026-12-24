import TvmLean.Proofs.Exec.Dict.Map
import TvmLean.Proofs.Layout.DictVals

/-!
# Is a dictionary written out well-formed?

`Dict.check P fuel c n` goes through all nodes of the dictionary `c` with `n`-bit keys: each reads as a label, a fork has
nothing but it and two references, and every value satisfies `P`. For the data of an account given as a literal
(`contract-check --data`): the kernel evaluates it.
-/

namespace TvmLean

/-- Every node of the dictionary `c` with `n`-bit keys is good, and every value satisfies `P`. -/
def Dict.check (P : Cell → Bool) : (fuel : Nat) → Cell → (n : Nat) → Bool
  | 0, _, _ => false
  | fuel + 1, c, n =>
    match parseDictLabel c n Cell.rejectSpecial with
    | .error _ => false
    | .ok lbl =>
      if n - lbl.len > 0 then
        lbl.remainder.bitsRemaining == lbl.storedBits && lbl.remainder.refsRemaining == 2 &&
          Dict.check P fuel lbl.remainder.cell.refs[0]! (n - lbl.len - 1) &&
          Dict.check P fuel lbl.remainder.cell.refs[1]! (n - lbl.len - 1)
      else P (lbl.remainder.advanceBits lbl.storedBits).toCellRemaining

namespace DictMap

theorem check_sound (P : Cell → Bool) : ∀ (fuel : Nat) (c : Cell) (key : BitString), Dict.check P fuel c key.size = true →
    ∃ w, val (dictLookupWithCells (some c) key) = .ok w ∧ ∀ v, w = some v → P v = true
  | 0, _, _, h => by simp [Dict.check] at h
  | fuel + 1, c, key, h => by
    unfold Dict.check at h
    cases hp : parseDictLabel c key.size Cell.rejectSpecial with
    | error e => rw [hp] at h; cases h
    | ok lbl =>
      rw [hp] at h
      dsimp only at h
      obtain ⟨_, _, _, _, hlen, _, _⟩ := parseDictLabel_ok hp
      rw [lookup_some, val_lookup_node Cell.rejectSpecial c key lbl hp]
      by_cases hpos : key.size - lbl.len > 0
      · rw [if_pos hpos] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        rw [if_neg (by simp [h1, h2])]
        by_cases hm : key.extract 0 lbl.len = dictLabelBits lbl
        · rw [if_pos hm, if_neg (by omega)]
          have hs : (key.extract (lbl.len + 1) key.size).size = key.size - lbl.len - 1 := by simp; omega
          have := check_sound P fuel (lbl.remainder.cell.refs[if key[lbl.len]! then 1 else 0]!)
            (key.extract (lbl.len + 1) key.size) (by rw [hs]; cases key[lbl.len]! <;> assumption)
          rwa [lookup_some] at this
        · rw [if_neg hm]
          exact ⟨none, rfl, fun v hv => by cases hv⟩
      · rw [if_neg hpos] at h
        rw [if_neg (fun hh => hpos hh.1)]
        by_cases hm : key.extract 0 lbl.len = dictLabelBits lbl
        · rw [if_pos hm, if_pos (by omega)]
          exact ⟨_, rfl, fun v hv => by cases hv; exact h⟩
        · rw [if_neg hm]
          exact ⟨none, rfl, fun v hv => by cases hv⟩

end DictMap

/-- A dictionary whose nodes are good is well-formed. -/
theorem Dict.WF.of_check {c : Cell} {n : Nat} (P : Cell → Bool) (fuel : Nat) (h : Dict.check P fuel c n = true) :
    Dict.WF (some c) n := by
  intro key hk
  subst hk
  obtain ⟨w, hw, _⟩ := DictMap.check_sound P fuel c key h
  exact (DictMap.val_ok_iff _).mpr ⟨w, hw⟩

/-- Every value of such a dictionary satisfies `P`. -/
theorem Dict.Vals.of_check {c : Cell} {n : Nat} {Q : Cell → Prop} (P : Cell → Bool) (hP : ∀ v, P v = true → Q v) (fuel : Nat)
    (h : Dict.check P fuel c n = true) : Dict.Vals Q (some c) n := by
  intro key hk v hv
  subst hk
  obtain ⟨w, hw, hg⟩ := DictMap.check_sound P fuel c key h
  rw [DictMap.value_of_val hw] at hv
  exact hP v (hg v hv)

end TvmLean
