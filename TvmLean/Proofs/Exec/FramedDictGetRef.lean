import TvmLean.Proofs.Exec.FramedDictSet
import TvmLean.Proofs.Exec.FramedDictOptRef

/-!
# `DICT{,I,U}GETREF` on a dictionary the run does not know, framed

The lookup of a value that is one reference (the queries of a highload wallet v3, a cell of its bits by the shift): the
cell found, any, and `-1`, or `0`, or an exception, as `DICT{,I,U}GET` (TvmLean/Proofs/Exec/FramedDict.lean,
FramedDictSlice.lean) leaves any slice.
-/

namespace TvmLean.Framed

open TvmLean

/-- What `DICT{,I,U}GETREF` leaves on the stack `s` under its arguments: a cell and `-1`, or `0`. -/
def DictRefOk (s s' : Stack) : Prop :=
  (∃ c, s' = (s.push (.cell c)).push (.int (.num (-1)))) ∨ s' = s.push (.int (.num 0))

abbrev DictRefOk3 (s s' : Stack) : Prop :=
  ∃ (s0 : Stack) (a b c : Value), s = ((s0.push a).push b).push c ∧ DictRefOk s0 s'

theorem dictLookup_real {root : Option Cell} {key : BitString} {libs : Array Cell} {gv : Nat} {refused : Array BitString}
    {e : Excno} (h : dictLookupWithCells root key (fun c => (libraryResolveLoads libs gv c refused).2) = .error e) :
    2 ≤ e.toInt := by
  rcases dictLookupWithCells_err _ _ _ (resolverCellUnd_library _ _ _) e h with h | h <;> (subst h; decide)

macro_rules
  | `(tactic| steps_err) => `(tactic| exact dictLookup_real (by assumption))

macro_rules
  | `(tactic| steps_close) => `(tactic| (intros; subst_vars; first
      | exact ⟨_, _, _, _, rfl, Or.inl ⟨_, rfl⟩⟩
      | exact ⟨_, _, _, _, rfl, Or.inr rfl⟩))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Steps.dictGetRef (intKey unsigned : Bool) :
    Steps (DictTail.dictGet intKey unsigned true) (fun _ s s' => DictRefOk3 s s') := by
  unfold DictTail.dictGet DictTail.getTail
  simp only [VM.cellResolver, VM.pushSmallInt, bind_assoc, pure_bind]
  cases intKey <;> (try simp only [Bool.false_eq_true, if_true, if_false]) <;> steps_auto

theorem dictGetRef_framed (intKey unsigned : Bool) (s : Stack) (a b c : Value) (st : VmState)
    (hs : st.stack = ((s.push a).push b).push c) : ExecFramed (.dictGet intKey unsigned true) (DictRefOk s) st := by
  obtain ⟨h1, h2, h3, h4⟩ := Steps.dictGetRef intKey unsigned st
  rw [← DictTail.getHandler_eq] at h1 h2 h3 h4
  refine ⟨h1, fun h => ?_, h3, h4⟩
  obtain ⟨_, _, _, _, e, hx⟩ := h2 () h
  rw [hs] at e
  obtain ⟨_, e⟩ := Array.push_eq_push.mp e; obtain ⟨_, e⟩ := Array.push_eq_push.mp e
  obtain ⟨_, e⟩ := Array.push_eq_push.mp e
  rw [e]; exact hx

end TvmLean.Framed
