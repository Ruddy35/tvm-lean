import TvmLean.Proofs.Exec.FramedDictSet

/-!
# A set on any dictionary leaves one that is not empty

`dictSet_framed` (TvmLean/Proofs/Exec/FramedDictSet.lean) lets the new root be null: `DICTREPLACE` on the empty dictionary
leaves it empty. A set or an add never does (`dictSetGenAuxWithCells_some`), so a run that knows no more of the dictionary
need not follow the case (`dictSet_some_framed`, `dictSetB_some_framed`).
-/

namespace TvmLean.Framed

open TvmLean

/-- Every result of `r` satisfies `P`. -/
def OkIn {α : Type} (P : α → Prop) (r : Except Excno α) : Prop := ∀ a, r = .ok a → P a

namespace OkIn

variable {α β : Type}

theorem ok {P : α → Prop} {a : α} (h : P a) : OkIn P (.ok a : Except Excno α) := by intro b e; cases e; exact h

theorem pure {P : α → Prop} {a : α} (h : P a) : OkIn P (Pure.pure a : Except Excno α) := by intro b e; cases e; exact h

theorem throw {P : α → Prop} (e : Excno) : OkIn P (MonadExcept.throw e : Except Excno α) := by intro b h; cases h

theorem bind {P : β → Prop} {x : Except Excno α} {f : α → Except Excno β} (hf : ∀ a, OkIn P (f a)) : OkIn P (x >>= f) := by
  intro b h
  cases x with
  | error e => cases h
  | ok a => exact hf a b h

theorem ite {P : α → Prop} {c : Prop} [Decidable c] {x y : Except Excno α} (hx : c → OkIn P x) (hy : ¬c → OkIn P y) :
    OkIn P (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem dite {P : α → Prop} {c : Prop} [Decidable c] {x : c → Except Excno α} {y : ¬c → Except Excno α}
    (hx : ∀ h, OkIn P (x h)) (hy : ∀ h, OkIn P (y h)) : OkIn P (if h : c then x h else y h) := by
  split
  · exact hx _
  · exact hy _

end OkIn

set_option maxHeartbeats 1000000 in
/-- **A set or an add leaves a dictionary that is not empty.** -/
theorem dictSetGenAuxWithCells_some {root : Option Cell} {key : BitString} {storeVal : Builder → Except Excno Builder}
    {mode : DictSetMode} {r : Cell → Except Excno Cell} (hm : (mode == .replace) = false) :
    OkIn (fun x : Option Cell × Bool × Nat × Array Cell => x.1.isSome = true) (dictSetGenAuxWithCells root key storeVal mode r) := by
  unfold dictSetGenAuxWithCells
  repeat' (first
    | exact OkIn.pure rfl | exact OkIn.ok rfl | exact OkIn.throw _
    | (refine OkIn.bind (fun _ => ?_))
    | (refine OkIn.ite (fun h => ?_) (fun _ => ?_); first | (rw [hm] at h; cases h) | skip)
    | (refine OkIn.dite (fun _ => ?_) (fun _ => ?_)) | split | (dsimp only))

/-- What a set (`.set`) or an add leaves on the stack `s` under its arguments: the new root, and but for `.set` a flag. -/
def SetSome : DictSetMode → Stack → Stack → Prop
  | .set, s, s' => ∃ c : Cell, s' = s.push (.cell c)
  | _, s, s' => ∃ (c : Cell) (f : Int), s' = (s.push (.cell c)).push (.int (.num f))

/-- `SetSome` of the stack under the four arguments. -/
abbrev SetSome4 (mode : DictSetMode) (s s' : Stack) : Prop :=
  ∃ (s0 : Stack) (a b c d : Value), s = (((s0.push a).push b).push c).push d ∧ SetSome mode s0 s'

macro_rules
  | `(tactic| steps_close) => `(tactic| (intros; subst_vars; first
      | exact ⟨_, _, _, _, _, rfl, _, rfl⟩
      | exact ⟨_, _, _, _, _, rfl, _, _, rfl⟩
      | exact Bool.noConfusion (dictSetGenAuxWithCells_some (mode := .set) rfl _ (by assumption))
      | exact Bool.noConfusion (dictSetGenAuxWithCells_some (mode := .add) rfl _ (by assumption))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem Steps.dictSet_some_set (intKey unsigned byRef : Bool) :
    Steps (DictTail.dictSet intKey unsigned byRef .set) (fun _ s s' => SetSome4 .set s s') := by
  unfold DictTail.dictSet DictTail.setRef DictTail.setSlice
  simp only [VM.cellResolver, VM.pushSmallInt, bind_assoc, pure_bind,
    show (DictSetMode.set == DictSetMode.set) = true from rfl, if_true]
  cases byRef <;> cases intKey <;>
    (try simp only [Bool.false_eq_true, if_true, if_false]) <;> steps_auto

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem Steps.dictSet_some_add (intKey unsigned byRef : Bool) :
    Steps (DictTail.dictSet intKey unsigned byRef .add) (fun _ s s' => SetSome4 .add s s') := by
  unfold DictTail.dictSet DictTail.setRef DictTail.setSlice
  simp only [VM.cellResolver, VM.pushSmallInt, bind_assoc, pure_bind,
    show (DictSetMode.add == DictSetMode.set) = false from rfl, Bool.false_eq_true, if_false]
  cases byRef <;> cases intKey <;>
    (try simp only [Bool.false_eq_true, if_true, if_false]) <;> steps_auto

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem Steps.dictSetB_some_set (intKey unsigned : Bool) :
    Steps (DictTail.dictSetB intKey unsigned .set) (fun _ s s' => SetSome4 .set s s') := by
  unfold DictTail.dictSetB DictTail.setBuilder
  simp only [VM.cellResolver, VM.pushSmallInt, bind_assoc, pure_bind,
    show (DictSetMode.set == DictSetMode.set) = true from rfl, if_true]
  cases intKey <;> (try simp only [Bool.false_eq_true, if_true, if_false]) <;> steps_auto

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem Steps.dictSetB_some_add (intKey unsigned : Bool) :
    Steps (DictTail.dictSetB intKey unsigned .add) (fun _ s s' => SetSome4 .add s s') := by
  unfold DictTail.dictSetB DictTail.setBuilder
  simp only [VM.cellResolver, VM.pushSmallInt, bind_assoc, pure_bind,
    show (DictSetMode.add == DictSetMode.set) = false from rfl, Bool.false_eq_true, if_false]
  cases intKey <;> (try simp only [Bool.false_eq_true, if_true, if_false]) <;> steps_auto

theorem SetSome4.under {mode : DictSetMode} {s : Stack} {a b c d : Value} {s' : Stack}
    (h : SetSome4 mode ((((s.push a).push b).push c).push d) s') : SetSome mode s s' := by
  obtain ⟨s0, a', b', c', d', e, hok⟩ := h
  obtain ⟨_, e1⟩ := Array.push_eq_push.mp e
  obtain ⟨_, e2⟩ := Array.push_eq_push.mp e1
  obtain ⟨_, e3⟩ := Array.push_eq_push.mp e2
  obtain ⟨_, e4⟩ := Array.push_eq_push.mp e3
  rw [e4]
  exact hok

/-- **`DICT{,I,U}{SET,ADD}{,REF}` on any dictionary is framed** and leaves a dictionary that is not empty. -/
theorem dictSet_some_framed (intKey unsigned byRef : Bool) (mode : DictSetMode) (hm : mode ≠ .replace) (s : Stack)
    (a b c d : Value) (st : VmState) (hs : st.stack = (((s.push a).push b).push c).push d) :
    ExecFramed (.dictSet intKey unsigned byRef mode) (SetSome mode s) st := by
  have h : Steps (DictTail.dictSet intKey unsigned byRef mode) (fun _ s s' => SetSome4 mode s s') := by
    cases mode with
    | set => exact Steps.dictSet_some_set intKey unsigned byRef
    | add => exact Steps.dictSet_some_add intKey unsigned byRef
    | replace => exact absurd rfl hm
  obtain ⟨h1, h2, h3, h4⟩ := h st
  rw [← DictTail.handler_eq] at h1 h2 h3 h4
  exact ⟨h1, fun h => (hs ▸ h2 () h).under, h3, h4⟩

/-- **`DICT{,I,U}{SET,ADD}B` on any dictionary is framed** and leaves a dictionary that is not empty. -/
theorem dictSetB_some_framed (intKey unsigned : Bool) (mode : DictSetMode) (hm : mode ≠ .replace) (s : Stack)
    (a b c d : Value) (st : VmState) (hs : st.stack = (((s.push a).push b).push c).push d) :
    ExecFramed (.dictSetB intKey unsigned mode) (SetSome mode s) st := by
  have h : Steps (DictTail.dictSetB intKey unsigned mode) (fun _ s s' => SetSome4 mode s s') := by
    cases mode with
    | set => exact Steps.dictSetB_some_set intKey unsigned
    | add => exact Steps.dictSetB_some_add intKey unsigned
    | replace => exact absurd rfl hm
  obtain ⟨h1, h2, h3, h4⟩ := h st
  rw [← DictTail.handlerB_eq] at h1 h2 h3 h4
  exact ⟨h1, fun h => (hs ▸ h2 () h).under, h3, h4⟩

end TvmLean.Framed
