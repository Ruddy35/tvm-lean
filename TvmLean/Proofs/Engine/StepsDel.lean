import TvmLean.Proofs.Engine.StepsGet

/-! # The steps of `DICT{,I,U}DEL` on any arguments -/

namespace TvmLean.Engine

open TvmLean Framed

/-- What `DICT{,I,U}DEL` leaves: the new root and a flag. -/
abbrev DelOk (s0 s' : Stack) : Prop :=
  (∃ f : Int, s' = (s0.push .null).push (.int (.num f))) ∨ (∃ (r : Cell) (f : Int), s' = (s0.push (.cell r)).push (.int (.num f)))

abbrev DelOk3 (s s' : Stack) : Prop :=
  ∃ (s0 : Stack) (a b c : Value), s = ((s0.push a).push b).push c ∧ DelOk s0 s'

macro_rules
  | `(tactic| steps_close) => `(tactic| (intros; subst_vars; first
      | exact Or.inl ⟨_, rfl⟩
      | exact Or.inr ⟨_, _, rfl⟩))

theorem Steps.delTailAny (root : Option Cell) (key : BitString) : Steps (DictTail.delTail root key) (fun _ s s' => DelOk s s') := by
  unfold DictTail.delTail
  simp only [VM.cellResolver, VM.pushSmallInt, DictTail.pushBool, DictTail.pushDictRoot, bind_assoc, pure_bind]
  steps_auto

theorem Steps.dictDel (intKey unsigned : Bool) : Steps (DictTail.dictDel intKey unsigned) (fun _ s s' => DelOk3 s s') := by
  refine Steps.dictKey intKey unsigned (f := fun r k => match k with
    | none => throw .rangeChk
    | some k => DictTail.delTail r k) fun r k => ?_
  cases k with
  | none => exact Steps.throw _ (by decide) _
  | some k => exact Steps.delTailAny r k

end TvmLean.Engine
