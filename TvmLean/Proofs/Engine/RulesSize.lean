import TvmLean.Proofs.Engine.RulesDict
import TvmLean.Proofs.Engine.StepsSize

/-! # The engine: `CDATASIZE(Q)`, `SDATASIZE(Q)`

The numbers of cells, bits and references are any that are not negative. -/

namespace TvmLean.Engine

open TvmLean Framed

def wDataSize (quiet : Bool) : Wp := fun _ K _ s => underK s.stack 2 fun l => match quiet with
  | true => (∀ x y z : Int, 0 ≤ x → 0 ≤ y → 0 ≤ z → K (s.setStack (.int (-1) :: .int z :: .int y :: .int x :: l))) ∧ K (s.setStack (.int 0 :: l))
  | false => ∀ x y z : Int, 0 ≤ x → 0 ≤ y → 0 ≤ z → K (s.setStack (.int z :: .int y :: .int x :: l))

theorem wDataSize_ok {quiet : Bool} {Γ : Ctx} {K K' : SState → Prop} {s : SState} (hw : wDataSize quiet Γ K K' s) {s' : Stack}
    (h : SizeOk2 quiet (denStack s.stack) s') : ∃ l, s' = denStack l ∧ (K (s.setStack l) ∨ K' (s.setStack l)) := by
  obtain ⟨s0, a, b, h, hok⟩ := h
  obtain ⟨v1, v2, l, e, rfl⟩ := under2 h
  unfold wDataSize at hw
  rw [e] at hw
  simp only [underK] at hw
  cases quiet
  · rcases hok with ⟨x, y, z, rfl⟩ | ⟨h, _⟩
    · exact ⟨.int z :: .int y :: .int x :: l, rfl, Or.inl (hw x y z (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _))⟩
    · cases h
  · rcases hok with ⟨x, y, z, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨.int (-1) :: .int z :: .int y :: .int x :: l, rfl, Or.inl (hw.1 x y z (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _))⟩
    · exact ⟨.int 0 :: l, rfl, Or.inl hw.2⟩

theorem cdataSize_rule (quiet : Bool) : Rule (.cellExt (.cdataSize quiet)) (wDataSize quiet) :=
  steps_rule (m := VM.execCdataSize quiet) (fun _ => by simp only [TvmLean.Exec.reduceExecInstrRun]; rfl) (Steps.cdataSize quiet) fun _ _ _ _ hw _ h => wDataSize_ok hw h
theorem sdataSize_rule (quiet : Bool) : Rule (.cellExt (.sdataSize quiet)) (wDataSize quiet) :=
  steps_rule (m := VM.execSdataSize quiet) (fun _ => by simp only [TvmLean.Exec.reduceExecInstrRun]; rfl) (Steps.sdataSize quiet) fun _ _ _ _ hw _ h => wDataSize_ok hw h

end TvmLean.Engine
