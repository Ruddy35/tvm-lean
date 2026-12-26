import TvmLean.Proofs.Exec.FramedDictSet
import TvmLean.Proofs.Exec.FramedDictMinMax
import TvmLean.Proofs.Exec.FramedDictNear
import TvmLean.Proofs.Exec.FramedDictOptRef
import TvmLean.Proofs.Exec.FramedConfig
import TvmLean.Proofs.Exec.FramedStdAddr
import TvmLean.Proofs.Exec.FramedAddr
import TvmLean.Proofs.Exec.Spec.MsgAddr

/-! # The key of `n` bits, the root and `n` popped, on any arguments -/

namespace TvmLean.Engine

open TvmLean Framed

/-- A key of `n` bits, then the program `f`, with the root and the key popped under `n`. -/
theorem Steps.dictKey (intKey unsigned : Bool) {f : Option Cell → Option BitString → VM Unit} {R : Stack → Stack → Prop}
    (hf : ∀ r k, Steps (f r k) (fun _ s s' => R s s')) :
    Steps (do
      VM.checkUnderflow 3
      let n ← VM.popNatUpTo 1023
      let dictCell? ← VM.popMaybeCell
      let keyBits? : Option BitString ←
        if intKey then
          let idx ← VM.popIntFinite
          pure (dictKeyBits? idx n unsigned)
        else
          let keySlice ← VM.popSlice
          if keySlice.haveBits n then
            pure (some (keySlice.readBits n))
          else
            throw .cellUnd
      f dictCell? keyBits?) (fun _ s s' => ∃ (s0 : Stack) (a b c : Value), s = ((s0.push a).push b).push c ∧ R s0 s') := by
  refine Steps.mono (Steps.bind (Steps.checkUnderflow _) fun _ => Steps.bind (Steps.popNatUpTo _) fun n => Steps.bind Steps.popMaybeCell fun r =>
    (?_ : Steps _ (fun _ s s'' => ∃ s' v, s = s'.push v ∧ R s' s''))) ?_
  · cases intKey
    · simp only [Bool.false_eq_true, if_false]
      refine Steps.mono (Steps.bind Steps.popSlice fun k => (?_ : Steps _ (fun _ s s' => R s s'))) ?_
      · split
        · rw [pure_bind]; exact hf _ _
        · exact Steps.throw_bind (by decide)
      · rintro _ s s'' ⟨_, s1, ⟨v, h1⟩, h2⟩
        exact ⟨s1, v, h1, h2⟩
    · simp only [if_true, pure_bind]
      refine Steps.mono (Steps.bind (by steps_pop : Steps _ (fun _ s s' => ∃ v, s = s'.push v)) fun k => hf r _) ?_
      rintro _ s s'' ⟨_, s1, ⟨v, h1⟩, h2⟩
      exact ⟨s1, v, h1, h2⟩
  · rintro _ s s'' ⟨_, s1, h1, _, s2, ⟨v2, h2⟩, _, s3, ⟨v3, h3⟩, s4, v4, h4, h5⟩
    exact ⟨s4, v4, v3, v2, by rw [← h4, ← h3, ← h2, h1], h5⟩

end TvmLean.Engine
