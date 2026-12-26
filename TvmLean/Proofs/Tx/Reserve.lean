import TvmLean.Proofs.Tx.OneSend
import TvmLean.Proofs.Contracts.StorageData

/-!
# The reserves of an action list

`Holds e R c5`: the action list `c5` has a `RAWRESERVE` of the mode 0 or 2 of `x` grams with `R x`; a message sent after it carries no more than the
balance less these (`Tx.Within`).
-/

namespace TvmLean.Tx

open TvmLean TvmLean.Proofs.TxTac

theorem extract_mid' {a b c d : BitString} {i j : Nat} (h : d = a ++ (b ++ c)) (hi : i = a.size) (hj : j = a.size + b.size) : d.extract i j = b := by
  rw [h, ← Array.append_assoc]
  exact Contracts.Storage.extract_mid hi hj

/-- The node `RAWRESERVE` adds parses as its action, if the amount has the 120 bits the instruction asks. -/
theorem parseOutAction_reserve_some (m x : Nat) (prev : Cell) (hx : (natLenBits x + 7) / 8 < 16) :
    ∃ c : Currencies, parseOutAction (TvmLean.OutAction.reserve m x prev) = some (.reserve (m % 256) c) ∧ c.grams = x := by
  generalize hL : (natLenBits x + 7) / 8 = L at hx
  have hb : (TvmLean.OutAction.reserve m x prev).bits =
      natToBits 0x36e6b809 32 ++ natToBits m 8 ++ (natToBits L 4 ++ natToBits x (L * 8)) ++ #[false] := by rw [← hL]; rfl
  have hz : (TvmLean.OutAction.reserve m x prev).bits.size = 45 + L * 8 := by rw [hb]; simp; omega
  have r1 : (TvmLean.OutAction.reserve m x prev).bits.extract 32 (32 + 8) = natToBits m 8 :=
    extract_mid' (a := natToBits 0x36e6b809 32) (c := natToBits L 4 ++ natToBits x (L * 8) ++ #[false]) (by rw [hb]; simp only [Array.append_assoc]) (by simp) (by simp)
  have r2 : (TvmLean.OutAction.reserve m x prev).bits.extract 40 (40 + 4) = natToBits L 4 :=
    extract_mid' (a := natToBits 0x36e6b809 32 ++ natToBits m 8) (c := natToBits x (L * 8) ++ #[false]) (by rw [hb]; simp only [Array.append_assoc]) (by simp) (by simp)
  have r3 : (TvmLean.OutAction.reserve m x prev).bits.extract 44 (44 + 8 * L) = natToBits x (L * 8) :=
    extract_mid' (a := natToBits 0x36e6b809 32 ++ natToBits m 8 ++ natToBits L 4) (c := #[false]) (by rw [hb]; simp only [Array.append_assoc]) (by simp) (by simp; omega)
  have r4 : (TvmLean.OutAction.reserve m x prev).bits.extract (44 + 8 * L) (44 + 8 * L + 1) = #[false] :=
    extract_mid' (a := natToBits 0x36e6b809 32 ++ natToBits m 8 ++ natToBits L 4 ++ natToBits x (L * 8)) (c := #[]) (by rw [hb]; simp only [Array.append_assoc, Array.append_empty])
      (by simp; omega) (by simp; omega)
  have hr : (TvmLean.OutAction.reserve m x prev).refs = #[prev] := rfl
  have hsp : (TvmLean.OutAction.reserve m x prev).special = false := rfl
  generalize TvmLean.OutAction.reserve m x prev = node at *
  have h1 : (Reader.uint 8) ⟨node, 32, 1⟩ = some (m % 256, ⟨node, 40, 1⟩) :=
    Reader.uint_eq_some.mpr ⟨by rw [haveBits_iff]; simp only; omega, by
      simp only [Slice.readBits, Slice.advanceBits, r1, bitsToNat_natToBits]⟩
  have h2 : (Reader.uint 4) ⟨node, 40, 1⟩ = some (L, ⟨node, 44, 1⟩) :=
    Reader.uint_eq_some.mpr ⟨by rw [haveBits_iff]; simp only; omega, by
      simp only [Slice.readBits, Slice.advanceBits, r2, bitsToNat_natToBits]; rw [Nat.mod_eq_of_lt (by omega)]⟩
  have hx' : bitsToNat (natToBits x (L * 8)) = x := by
    refine bitsToNat_natToBits_of_lt (Nat.lt_of_lt_of_le (Contracts.Storage.lt_two_pow_natLenBits x) ?_)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : (Reader.uint (8 * L)) ⟨node, 44, 1⟩ = some (x, ⟨node, 44 + 8 * L, 1⟩) :=
    Reader.uint_eq_some.mpr ⟨by rw [haveBits_iff]; simp only; omega, by
      simp only [Slice.readBits, Slice.advanceBits, r3, hx']⟩
  have h4 : Reader.bool ⟨node, 44 + 8 * L, 1⟩ = some (false, ⟨node, 44 + 8 * L + 1, 1⟩) :=
    Reader.bool_eq_some.mpr ⟨by rw [haveBits_iff]; simp only; omega, by simp only [Slice.readBits, Slice.advanceBits, r4]; rfl⟩
  have hg : Reader.grams ⟨node, 40, 1⟩ = some (x, ⟨node, 44 + 8 * L, 1⟩) := by
    simp only [Reader.grams, Reader.varUInt, Reader.lessThan, Reader.bind_eq_some, show (16 - 1 : Nat).log2.succ = 4 from by decide]
    exact ⟨L, _, ⟨L, _, h2, by rw [if_pos hx]; rfl⟩, h3⟩
  obtain ⟨c, hc, hcg, hce⟩ : ∃ c : Currencies, Reader.currencies ⟨node, 40, 1⟩ = some (c, ⟨node, 44 + 8 * L + 1, 1⟩) ∧ c.grams = x ∧ c.extra = none := by
    have : ∃ b, Reader.currencies ⟨node, 40, 1⟩ = some (⟨x, none, b⟩, ⟨node, 44 + 8 * L + 1, 1⟩) := by
      simp only [Reader.currencies, Reader.bind_eq_some, Reader.peek_eq_some]
      exact ⟨_, _, _, rfl, _, _, hg, _, _, by
        simp only [Reader.hashmapE, Reader.maybe, Reader.bind_eq_some]
        exact ⟨_, _, h4, rfl⟩, rfl⟩
    exact this.elim fun b h => ⟨_, h, rfl, rfl⟩
  refine ⟨c, ?_, hcg⟩
  have h5 : (do return (← Reader.uint 8, ← Reader.currencies) : Reader (Nat × Currencies)) ⟨node, 32, 1⟩ =
      some ((m % 256, c), ⟨node, 44 + 8 * L + 1, 1⟩) := by
    simp only [Reader.bind_eq_some]
    exact ⟨_, _, h1, _, _, hc, rfl⟩
  have h0 : Reader.uint 32 ⟨node, 0, 1⟩ = some (0x36e6b809, ⟨node, 32, 1⟩) := by
    refine Reader.uint_eq_some.mpr ⟨by rw [haveBits_iff]; simp only; omega, ?_⟩
    have r0 : node.bits.extract 0 (0 + 32) = natToBits 0x36e6b809 32 :=
      extract_mid' (a := #[]) (c := natToBits m 8 ++ (natToBits L 4 ++ natToBits x (L * 8)) ++ #[false]) (by rw [hb]; simp only [Array.append_assoc, Array.empty_append]) (by simp) (by simp)
    simp only [Slice.readBits, Slice.advanceBits, r0]
    rfl
  unfold parseOutAction
  have e1 : (Slice.mk node (44 + 8 * L + 1) 1).bitsRemaining = 0 := by simp only [Slice.bitsRemaining, hz]; omega
  have e2 : (Slice.mk node (44 + 8 * L + 1) 1).refsRemaining = 0 := by simp only [Slice.refsRemaining, hr]; rfl
  simp only [hsp, Slice.ofCell, Slice.haveRefs, hr, h0, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, if_false,
    show (!decide (0 + 1 ≤ #[prev].size)) = false from rfl, show (921090057 == 247711853) = false from rfl, show (921090057 == 2907562126) = false from rfl,
    show (921090057 == 921090057) = true from rfl, if_true, show (pure PUnit.unit : Option PUnit) = some PUnit.unit from rfl]
  rw [h5]
  simp only [Option.bind_some, e1, e2, hce, show (validateExtraGen none (validateMaxCells - 1)).isNone = false from rfl]
  rfl

/-- An action of the rest of a list is one of the list. -/
theorem ActionIn.tail {x prev : Cell} {a : OutAction} (h : ActionIn prev a) (href : x.refs[0]! = prev) (hx : ¬Terminal x) : ActionIn x a := by
  obtain ⟨i, hi, hp⟩ := h
  refine ⟨i + 1, fun j hj => ?_, by rw [actionNode_succ_of_ref0 x prev href]; exact hp⟩
  cases j with
  | zero => exact hx
  | succ j => rw [actionNode_succ_of_ref0 x prev href]; exact hi j (by omega)

/-- See the module docstring. -/
def Holds (R : Nat → Prop) (c5 : Cell) : Prop := ∃ mode x, ActionIn c5 (.reserve mode x) ∧ (mode = 0 ∨ mode = 2) ∧ R x.grams

theorem Holds.tail {R : Nat → Prop} {x prev : Cell} (h : Holds R prev) (href : x.refs[0]! = prev) (hx : ¬Terminal x) : Holds R x :=
  h.imp fun _ h => h.imp fun _ h => ⟨h.1.tail href hx, h.2⟩

theorem Holds.reserve {R : Nat → Prop} (m x : Nat) (prev : Cell) (hx : (natLenBits x + 7) / 8 < 16) (hm : m % 256 = 0 ∨ m % 256 = 2) (h : R x) :
    Holds R (TvmLean.OutAction.reserve m x prev) := by
  obtain ⟨c, hp, rfl⟩ := parseOutAction_reserve_some m x prev hx
  refine ⟨_, c, ⟨0, fun j hj => ?_, hp⟩, hm, h⟩
  obtain rfl : j = 0 := by omega
  rintro ⟨h, _⟩
  revert h
  show (natToBits 0x36e6b809 32 ++ natToBits m 8 ++ (_ ++ _) ++ #[false]).size ≠ 0
  simp only [Array.size_append, natToBits_size]
  omega

/-- A message sent after such a reserve carries no more than it leaves. -/
theorem Within.of_holds {e : Env} {prev : Cell} {v w : Nat} (h : Within e prev v) (hr : Holds (fun x => e.balance ≤ w + x) prev) : v ≤ w := by
  obtain ⟨mode, x, ha, hm, hx⟩ := hr
  have := h mode x ha hm
  omega

end TvmLean.Tx
