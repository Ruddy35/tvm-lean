import TvmLean.Proofs.Exec.FramedDictSet
import TvmLean.Proofs.Exec.FramedDictMinMax
import TvmLean.Proofs.Exec.FramedDictNear
import TvmLean.Proofs.Exec.FramedDictOptRef
import TvmLean.Proofs.Exec.FramedConfig
import TvmLean.Proofs.Exec.FramedStdAddr
import TvmLean.Proofs.Exec.FramedAddr
import TvmLean.Proofs.Exec.Spec.MsgAddr

/-! # The steps of `DICT{,I,U}GET{,REF}` on any arguments -/

namespace TvmLean.Engine

open TvmLean Framed

/-- What `DICT*GET` leaves: the value (a slice, or a cell for `REF`) and -1, or 0. -/
def GetOk (byRef : Bool) (s s' : Stack) : Prop :=
  match byRef with
  | false => DictOk s s'
  | true => (∃ c : Cell, s' = (s.push (.cell c)).push (.int (.num (-1)))) ∨ s' = s.push (.int (.num 0))

abbrev GetOk3 (byRef : Bool) (s s' : Stack) : Prop :=
  ∃ (s0 : Stack) (a b c : Value), s = ((s0.push a).push b).push c ∧ GetOk byRef s0 s'

/-- The lookup of `getTail`, the root registered: the value, or 0. -/
macro "get_rest " value:ident byRef:ident : tactic => `(tactic| (
  refine Steps.mono (Steps.bind Steps.get (fun x => (?_ : Steps _ (fun _ s s' => GetOk $byRef s s')))) ?_
  · split
    · rename_i e he
      have he2 : 2 ≤ e.toInt := by
        rcases dictLookupWithCells_err _ _ _ (resolverCellUnd_library _ _ _) e he with h | h <;> (subst h; decide)
      refine Steps.mono (Steps.bind Steps.get (fun _ => Steps.bind (Steps.forLoads _) (fun _ =>
        Steps.throw e he2 (fun _ s s' => GetOk $byRef s s')))) ?_
      rintro _ s s'' ⟨_, s1, h1, _, s2, h2, h3⟩
      rw [h1] at h2; rw [h2] at h3; exact h3
    · refine Steps.mono (Steps.bind (Steps.forLoads _) (fun _ => Steps.push (.int (.num 0)))) ?_
      rintro _ s s'' ⟨_, s1, h1, h2⟩
      have h : s'' = s.push (.int (.num 0)) := by rw [h2, h1]
      first | exact Or.inr h | (cases $byRef:ident <;> exact Or.inr h)
    · exact $value _ _
  · rintro _ s s'' ⟨_, s1, h1, h2⟩
    rw [h1] at h2; exact h2))

theorem Steps.getTailAny (root : Option Cell) (key : BitString) (byRef : Bool) :
    Steps (DictTail.getTail root key byRef) (fun _ s s' => GetOk byRef s s') := by
  unfold DictTail.getTail
  simp only [VM.cellResolver, VM.pushSmallInt, bind_assoc, pure_bind]
  have value (v : Slice) (l : Array Cell) : Steps (do
      forIn l PUnit.unit fun c _ => do
        VM.registerCellLoad c
        pure (ForInStep.yield PUnit.unit)
      if byRef = true then
        if (v.bitsRemaining == 0 && v.refsRemaining == 1) = true then do
          VM.push (.cell v.cell.refs[v.refPos]!)
          VM.push (.int (.num (-1)))
        else throw .dictErr
      else do
        VM.push (.slice v)
        VM.push (.int (.num (-1)))) (fun _ s s' => GetOk byRef s s') := by
    refine Steps.mono (Steps.bind (Steps.forLoads _) (fun _ => (?_ : Steps _ (fun _ s s' => GetOk byRef s s')))) ?_
    · cases byRef
      · refine Steps.mono (Steps.bind (Steps.push _) (fun _ => Steps.push (.int (.num (-1))))) ?_
        rintro _ s s'' ⟨_, s1, h1, h2⟩
        exact Or.inl ⟨_, by rw [h2, h1]⟩
      · simp only [if_true]
        split
        · refine Steps.mono (Steps.bind (Steps.push _) (fun _ => Steps.push (.int (.num (-1))))) ?_
          rintro _ s s'' ⟨_, s1, h1, h2⟩
          exact Or.inl ⟨_, by rw [h2, h1]⟩
        · exact Steps.throw _ (by decide) _
    · rintro _ s s'' ⟨_, s1, h1, h2⟩
      rw [h1] at h2; exact h2
  cases root with
  | none =>
    simp only []
    get_rest value byRef
  | some c =>
    simp only []
    refine Steps.mono (Steps.bind (Steps.registerCellLoad c) (fun _ => (?_ : Steps _ (fun _ s s' => GetOk byRef s s')))) ?_
    · get_rest value byRef
    · rintro _ s s'' ⟨_, s1, h1, h2⟩
      rw [h1] at h2; exact h2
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

theorem Steps.dictGet (intKey unsigned byRef : Bool) : Steps (DictTail.dictGet intKey unsigned byRef) (fun _ s s' => GetOk3 byRef s s') := by
  refine Steps.dictKey intKey unsigned (f := fun r k => match k with
    | none => VM.pushSmallInt 0
    | some k => DictTail.getTail r k byRef) fun r k => ?_
  cases k with
  | none =>
    refine Steps.mono (Steps.push (.int (.num 0))) ?_
    intro _ s s' h
    cases byRef <;> exact Or.inr h
  | some k => exact Steps.getTailAny r k byRef

end TvmLean.Engine
