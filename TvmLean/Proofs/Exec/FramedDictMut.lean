import TvmLean.Proofs.Exec.FramedDictOptRef
import TvmLean.Proofs.Exec.Spec.DictDelGet

/-!
# A step of a run on any dictionary: deletes and sets that give the old value

As TvmLean/Proofs/Exec/FramedDictSet.lean, for `DICT{,I,U}DELGET{,REF}` and `DICT{,I,U}{SET,REPLACE,ADD}GET{,REF,B}`. On any
stack each leaves what its relation says (`MutGetOk`), or fails with an exception of number 2 or more: on a dictionary the
run knows nothing of too (`delGet_framed`, `setGet_framed`, `setGetB_framed`). With the other `*_framed` theorems
(`dictDel_framed`, `dictGetRef_framed`, ...): every instruction of the dictionaries fails so.
-/

namespace TvmLean.Framed

open TvmLean

/-! ## The relations -/

/-- A new root (null or a cell), the old value (a cell with `byRef`, else a slice) if there was one, a flag. -/
def MutGetOk : (byRef : Bool) → Stack → Stack → Prop
  | false, s, s' => (∃ f : Int, s' = (s.push .null).push (.int (.num f))) ∨
      (∃ (c : Cell) (f : Int), s' = (s.push (.cell c)).push (.int (.num f))) ∨
      (∃ (v : Slice) (f : Int), s' = ((s.push .null).push (.slice v)).push (.int (.num f))) ∨
      (∃ (c : Cell) (v : Slice) (f : Int), s' = ((s.push (.cell c)).push (.slice v)).push (.int (.num f)))
  | true, s, s' => (∃ f : Int, s' = (s.push .null).push (.int (.num f))) ∨
      (∃ (c : Cell) (f : Int), s' = (s.push (.cell c)).push (.int (.num f))) ∨
      (∃ (v : Cell) (f : Int), s' = ((s.push .null).push (.cell v)).push (.int (.num f))) ∨
      (∃ (c : Cell) (v : Cell) (f : Int), s' = ((s.push (.cell c)).push (.cell v)).push (.int (.num f)))

/-- `R` of the stack under three, under four arguments. -/
abbrev Under3 (R : Stack → Stack → Prop) (s s' : Stack) : Prop :=
  ∃ (s0 : Stack) (a b c : Value), s = ((s0.push a).push b).push c ∧ R s0 s'
@[inherit_doc Under3] abbrev Under4 (R : Stack → Stack → Prop) (s s' : Stack) : Prop :=
  ∃ (s0 : Stack) (a b c d : Value), s = (((s0.push a).push b).push c).push d ∧ R s0 s'

theorem Under3.under {R : Stack → Stack → Prop} {s : Stack} {a b c : Value} {s' : Stack}
    (h : Under3 R (((s.push a).push b).push c) s') : R s s' := by
  obtain ⟨s0, a', b', c', e, hok⟩ := h
  obtain ⟨_, e1⟩ := Array.push_eq_push.mp e
  obtain ⟨_, e2⟩ := Array.push_eq_push.mp e1
  obtain ⟨_, e3⟩ := Array.push_eq_push.mp e2
  rw [e3]
  exact hok

theorem Under4.under {R : Stack → Stack → Prop} {s : Stack} {a b c d : Value} {s' : Stack}
    (h : Under4 R ((((s.push a).push b).push c).push d) s') : R s s' := by
  obtain ⟨s0, a', b', c', d', e, hok⟩ := h
  obtain ⟨_, e1⟩ := Array.push_eq_push.mp e
  obtain ⟨_, e2⟩ := Array.push_eq_push.mp e1
  obtain ⟨_, e3⟩ := Array.push_eq_push.mp e2
  obtain ⟨_, e4⟩ := Array.push_eq_push.mp e3
  rw [e4]
  exact hok

macro_rules
  | `(tactic| steps_close) => `(tactic| (intros; subst_vars; first
      | exact ⟨_, _, _, _, rfl, Or.inl ⟨_, rfl⟩⟩
      | exact ⟨_, _, _, _, rfl, Or.inr rfl⟩
      | exact ⟨_, _, _, _, rfl, Or.inr ⟨_, _, rfl⟩⟩
      | exact ⟨_, _, _, _, rfl, Or.inr (Or.inl ⟨_, _, rfl⟩)⟩
      | exact ⟨_, _, _, _, rfl, Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))⟩
      | exact ⟨_, _, _, _, rfl, Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl⟩))⟩
      | exact ⟨_, _, _, _, _, rfl, Or.inl ⟨_, rfl⟩⟩
      | exact ⟨_, _, _, _, _, rfl, Or.inr (Or.inl ⟨_, _, rfl⟩)⟩
      | exact ⟨_, _, _, _, _, rfl, Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))⟩
      | exact ⟨_, _, _, _, _, rfl, Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl⟩))⟩))

/-! ## The exceptions and the helpers -/

theorem dictLookupSetSliceWithCells_real {root : Option Cell} {key : BitString} {val : Slice} {mode : DictSetMode}
    {libs : Array Cell} {gv : Nat} {refused : Array BitString} {e : Excno}
    (h : dictLookupSetSliceWithCells root key val mode (fun c => (libraryResolveLoads libs gv c refused).2) = .error e) :
    2 ≤ e.toInt :=
  dictLookupSetGenAuxWithCells_real _ (resolverCellUnd_library _ _ _) _
    (fun b => builderAppendCellChecked_real b val.toCellRemaining) mode _ root key rfl e h

theorem dictLookupSetBuilderWithCells_real {root : Option Cell} {key : BitString} {val : Builder} {mode : DictSetMode}
    {libs : Array Cell} {gv : Nat} {refused : Array BitString} {e : Excno}
    (h : dictLookupSetBuilderWithCells root key val mode (fun c => (libraryResolveLoads libs gv c refused).2) = .error e) :
    2 ≤ e.toInt :=
  dictLookupSetGenAuxWithCells_real _ (resolverCellUnd_library _ _ _) _
    (fun b => builderAppendBuilderChecked_real b val) mode _ root key rfl e h

macro_rules
  | `(tactic| steps_err) => `(tactic| first
      | exact dictLookupSetSliceWithCells_real (by assumption)
      | exact dictLookupSetBuilderWithCells_real (by assumption))

theorem Steps.registerLoaded (loaded : Array Cell) : Steps (DictTail.registerLoaded loaded) (fun _ s s' => s' = s) := by
  unfold DictTail.registerLoaded
  first
    | exact Steps.forLoads loaded
    | exact Steps.keep_bind (Steps.forLoads loaded) (fun _ => Steps.mono (Steps.pure _) (fun _ _ _ h => h.2))

theorem Steps.prechargeRootLoad (dictCell? : Option Cell) :
    Steps (DictTail.prechargeRootLoad dictCell?) (fun _ s s' => s' = s) := by
  unfold DictTail.prechargeRootLoad
  split
  · exact Steps.registerCellLoad _
  · exact Steps.mono (Steps.pure _) (fun _ _ _ h => h.2)

macro_rules
  | `(tactic| steps_keep) => `(tactic| first
      | exact Steps.registerLoaded _ | exact Steps.prechargeRootLoad _)

/-! ## The handlers, framed -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- **`DICT{,I,U}DELGET{,REF}` on any stack is framed.** -/
theorem Steps.mutGetDel (intKey unsigned byRef : Bool) :
    Steps (DictTail.mutGetDel intKey unsigned byRef) (fun _ s s' => Under3 (MutGetOk byRef) s s') := by
  unfold DictTail.mutGetDel DictTail.delGetTail DictTail.delGetWith DictTail.extractRefOrThrow DictTail.pushDictRoot DictTail.pushBool
  simp only [VM.cellResolver, VM.pushSmallInt, bind_assoc, pure_bind]
  cases byRef <;> cases intKey <;> (try simp only [Bool.false_eq_true, if_true, if_false]) <;> steps_auto

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- **`DICT{,I,U}{SET,REPLACE,ADD}GET{,REF}` on any stack is framed.** -/
theorem Steps.mutGetSet (intKey unsigned byRef : Bool) (mode : DictSetMode) :
    Steps (DictTail.mutGetSet intKey unsigned byRef mode) (fun _ s s' => Under4 (MutGetOk byRef) s s') := by
  unfold DictTail.mutGetSet DictTail.setGetWith DictTail.extractRefOrThrow DictTail.pushDictRoot DictTail.pushBool
  simp only [VM.cellResolver, VM.pushSmallInt, bind_assoc, pure_bind]
  cases byRef <;> cases intKey <;> (try simp only [Bool.false_eq_true, if_true, if_false]) <;> steps_auto

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- **`DICT{,I,U}{SET,REPLACE,ADD}GETB` on any stack is framed.** -/
theorem Steps.mutGetB (intKey unsigned : Bool) (mode : DictSetMode) :
    Steps (DictTail.mutGetB intKey unsigned mode) (fun _ s s' => Under4 (MutGetOk false) s s') := by
  unfold DictTail.mutGetB DictTail.setGetWith DictTail.pushDictRoot DictTail.pushBool
  simp only [VM.cellResolver, VM.pushSmallInt, bind_assoc, pure_bind]
  cases intKey <;> (try simp only [Bool.false_eq_true, if_true, if_false]) <;> steps_auto

/-! ## The instructions, framed -/

/-- **`DICT{,I,U}DELGET{,REF}` on any dictionary is framed.** -/
theorem delGet_framed (intKey unsigned byRef : Bool) (s : Stack) (a b c : Value) (st : VmState)
    (hs : st.stack = ((s.push a).push b).push c) :
    ExecFramed (.dictExt (.mutGet intKey unsigned byRef .del)) (MutGetOk byRef s) st := by
  obtain ⟨h1, h2, h3, h4⟩ := Steps.mutGetDel intKey unsigned byRef st
  rw [← DictTail.mutGetDelHandler_eq] at h1 h2 h3 h4
  exact ⟨h1, fun h => (hs ▸ h2 () h).under, h3, h4⟩

/-- **`DICT{,I,U}{SET,REPLACE,ADD}GET{,REF}` on any dictionary is framed.** -/
theorem setGet_framed (intKey unsigned byRef : Bool) (mode : DictMutMode) (hmode : mode ≠ .del) (s : Stack) (a b c d : Value)
    (st : VmState) (hs : st.stack = (((s.push a).push b).push c).push d) :
    ExecFramed (.dictExt (.mutGet intKey unsigned byRef mode)) (MutGetOk byRef s) st := by
  obtain ⟨h1, h2, h3, h4⟩ := Steps.mutGetSet intKey unsigned byRef (Dict.setModeOf mode) st
  rw [← DictTail.mutGetHandler_eq intKey unsigned byRef mode hmode] at h1 h2 h3 h4
  exact ⟨h1, fun h => (hs ▸ h2 () h).under, h3, h4⟩

/-- **`DICT{,I,U}{SET,REPLACE,ADD}GETB` on any dictionary is framed.** -/
theorem setGetB_framed (intKey unsigned : Bool) (mode : DictSetMode) (s : Stack) (a b c d : Value)
    (st : VmState) (hs : st.stack = (((s.push a).push b).push c).push d) :
    ExecFramed (.dictExt (.mutGetB intKey unsigned mode)) (MutGetOk false s) st := by
  obtain ⟨h1, h2, h3, h4⟩ := Steps.mutGetB intKey unsigned mode st
  rw [← DictTail.mutGetBHandler_eq] at h1 h2 h3 h4
  exact ⟨h1, fun h => (hs ▸ h2 () h).under, h3, h4⟩

end TvmLean.Framed
