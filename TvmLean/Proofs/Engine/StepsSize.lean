import TvmLean.Proofs.Engine.StepsGet
import TvmLean.Proofs.Exec.Spec.CellSize

/-!
# The steps of `CDATASIZE(Q)` and `SDATASIZE(Q)` on any arguments

The count (`VM.visitDataSizeCell`) leaves the stack as it is also where it fails (`Still`), so that what the handlers push after a failure
goes on the stack of before. Of the numbers only is said that they are not negative.
-/

namespace TvmLean.Engine

open TvmLean Framed

/-- `Steps` of a program that leaves the stack as it is, with a result or an exception. -/
def Still {α : Type} (m : VM α) : Prop := ∀ st : VmState, Frame st (ExceptT.run m st).2 ∧ (ExceptT.run m st).2.stack = st.stack ∧
  (∀ e, (ExceptT.run m st).1 = .error e → 2 ≤ e.toInt) ∧ (st.maxLibraryLoads = none → (ExceptT.run m st).2.librariesMissed = st.librariesMissed)

namespace Still

variable {α β : Type}

theorem steps {m : VM α} (h : Still m) : Steps m (fun _ s s' => s' = s) :=
  fun st => ⟨(h st).1, fun _ _ => (h st).2.1, (h st).2.2.1, (h st).2.2.2⟩

theorem pure (a : α) : Still (Pure.pure a : VM α) := by
  intro st; rw [VM.run_pure]; exact ⟨Frame.refl _, rfl, nofun, fun _ => rfl⟩

theorem throw (e : Excno) (he : 2 ≤ e.toInt) : Still (MonadExceptOf.throw e : VM α) := by
  intro st; rw [show ExceptT.run (MonadExceptOf.throw e : VM α) st = (.error e, st) from VM.run_throw ..]
  exact ⟨Frame.refl _, rfl, fun _ h => by cases h; exact he, fun _ => rfl⟩

theorem bind {m : VM α} {f : α → VM β} (hm : Still m) (hf : ∀ a, Still (f a)) : Still (m >>= f) := by
  intro st
  obtain ⟨h1, h2, h3, h4⟩ := hm st
  rw [VM.run_bind]
  generalize ExceptT.run m st = X at h1 h2 h3 h4
  obtain ⟨r, st1⟩ := X
  simp only at h1 h2 h3 h4
  cases r with
  | error e => rw [VM.bindRes_error]; exact ⟨h1, h2, fun _ h => by cases h; exact h3 e rfl, h4⟩
  | ok a =>
    rw [VM.bindRes_ok]
    obtain ⟨g1, g2, g3, g4⟩ := hf a st1
    exact ⟨h1.trans g1, g2.trans h2, g3, fun hn => by rw [g4 (by rw [h1.maxLibraryLoads]; exact hn), h4 hn]⟩

theorem ite {c : Prop} [Decidable c] {x y : VM α} (hx : Still x) (hy : Still y) : Still (if c then x else y) := by split <;> assumption

theorem tryCatch {m : VM α} {h : Excno → VM α} (hm : Still m) (hh : ∀ e, 2 ≤ e.toInt → Still (h e)) : Still (tryCatch m h) := by
  intro st
  obtain ⟨h1, h2, h3, h4⟩ := hm st
  rw [VM.run_tryCatch]
  generalize ExceptT.run m st = X at h1 h2 h3 h4
  obtain ⟨r, st1⟩ := X
  simp only at h1 h2 h3 h4
  cases r with
  | ok a => exact ⟨h1, h2, nofun, h4⟩
  | error e =>
    obtain ⟨g1, g2, g3, g4⟩ := hh e (h3 e rfl) st1
    exact ⟨h1.trans g1, g2.trans h2, g3, fun hn => by rw [g4 (by rw [h1.maxLibraryLoads]; exact hn), h4 hn]⟩

theorem forIn_list (l : List α) (b0 : β) (f : α → β → VM (ForInStep β)) (hf : ∀ x b, Still (f x b)) : Still (forIn l b0 f) := by
  induction l generalizing b0 with
  | nil => simp only [List.forIn_nil]; exact pure _
  | cons x l ih =>
    simp only [List.forIn_cons]
    refine bind (hf x b0) fun r => ?_
    cases r with
    | done b => exact pure _
    | yield b => exact ih b

theorem forIn_range (r : Std.Range) (b0 : β) (f : Nat → β → VM (ForInStep β)) (hf : ∀ x b, Still (f x b)) : Still (forIn r b0 f) := by
  rw [Std.Range.forIn_eq_forIn_range']
  exact forIn_list _ _ _ hf

theorem registerCellLoadSpecial (c : Cell) : Still (VM.registerCellLoadSpecial c) := by
  intro st
  unfold VM.registerCellLoadSpecial
  simp only [VM.run_bind, VM.run_modify, VM.bindRes_ok, VM.run_get]
  have h : Frame st (st.registerCellLoad c) ∧ (st.registerCellLoad c).stack = st.stack ∧ (st.registerCellLoad c).librariesMissed = st.librariesMissed := by
    unfold VmState.registerCellLoad
    dsimp only
    split <;> exact ⟨rfl, rfl, rfl⟩
  split
  · rw [VM.run_throw]; exact ⟨h.1, h.2.1, fun _ h => by cases h; decide, fun _ => h.2.2⟩
  · rw [VM.run_pure]; exact ⟨h.1, h.2.1, nofun, fun _ => h.2.2⟩

end Still

/-- A program that counts and then goes on without an exception, in a `try`: the exception finds the stack of before. -/
theorem Steps.tryStill {α β : Type} {m : VM α} {f : α → VM β} {h : Excno → VM β} {R : Stack → Stack → Prop} (hm : Still m)
    (hf : ∀ a, Steps (f a) (fun _ s s' => R s s')) (hf' : ∀ a st, ∃ b st', ExceptT.run (f a) st = (.ok b, st'))
    (hh : ∀ e, 2 ≤ e.toInt → Steps (h e) (fun _ s s' => R s s')) : Steps (tryCatch (m >>= f) h) (fun _ s s' => R s s') := by
  intro st
  obtain ⟨h1, h2, h3, h4⟩ := hm st
  rw [VM.run_tryCatch, VM.run_bind]
  generalize ExceptT.run m st = X at h1 h2 h3 h4
  obtain ⟨r, st1⟩ := X
  simp only at h1 h2 h3 h4
  cases r with
  | ok a =>
    rw [VM.bindRes_ok]
    obtain ⟨g1, g2, g3, g4⟩ := hf a st1
    obtain ⟨b, st', e⟩ := hf' a st1
    rw [e] at g1 g2 g3 g4 ⊢
    exact ⟨h1.trans g1, fun a ha => h2 ▸ g2 a ha, nofun, fun hn => by rw [g4 (by rw [h1.maxLibraryLoads]; exact hn), h4 hn]⟩
  | error e =>
    rw [VM.bindRes_error]
    obtain ⟨g1, g2, g3, g4⟩ := hh e (h3 e rfl) st1
    exact ⟨h1.trans g1, fun a ha => h2 ▸ g2 a ha, g3, fun hn => by rw [g4 (by rw [h1.maxLibraryLoads]; exact hn), h4 hn]⟩

/-- One step of the count. -/
theorem visit_eq (limit : Nat) (bits : BitString) (refs : List Cell) (special : Bool) (levelMask : Nat) (acc : DataSizeAcc) :
    VM.visitDataSizeCell limit ⟨bits, ⟨refs⟩, special, levelMask⟩ acc =
      if acc.visited.contains (ByteArray.mk (Cell.hashBytes ⟨bits, ⟨refs⟩, special, levelMask⟩)) then Pure.pure acc else
        if acc.cells ≥ limit then MonadExceptOf.throw Excno.cellOv else (do
          VM.registerCellLoadSpecial ⟨bits, ⟨refs⟩, special, levelMask⟩
          refs.foldlM (fun acc r => VM.visitDataSizeCell limit r acc)
            { visited := acc.visited.insert (ByteArray.mk (Cell.hashBytes ⟨bits, ⟨refs⟩, special, levelMask⟩)), cells := acc.cells + 1,
              bits := acc.bits + bits.size, refs := acc.refs + refs.length }) := by
  rw [VM.visitDataSizeCell]
  split
  · rfl
  · split
    · rfl
    · simp

mutual
/-- **The count leaves the stack as it is.** -/
theorem still_visit (limit : Nat) : (c : Cell) → (acc : DataSizeAcc) → Still (VM.visitDataSizeCell limit c acc)
  | ⟨bits, ⟨refs⟩, special, levelMask⟩, acc => by
    rw [visit_eq]
    exact Still.ite (Still.pure _) (Still.ite (Still.throw _ (by decide)) (Still.bind (Still.registerCellLoadSpecial _) fun _ => still_visits limit refs _))
theorem still_visits (limit : Nat) : (rs : List Cell) → (acc : DataSizeAcc) →
    Still (rs.foldlM (fun acc r => VM.visitDataSizeCell limit r acc) acc)
  | [], acc => by simp only [List.foldlM_nil]; exact Still.pure _
  | r :: rs, acc => by simp only [List.foldlM_cons]; exact Still.bind (still_visit limit r acc) fun acc => still_visits limit rs acc
end

/-- What they leave: three numbers, or (quiet) three numbers and `-1`, or a zero. -/
abbrev SizeOk (quiet : Bool) (s0 s' : Stack) : Prop :=
  (∃ x y z : Nat, s' = if quiet then (((s0.push (.int (.num x))).push (.int (.num y))).push (.int (.num z))).push (.int (.num (-1)))
    else ((s0.push (.int (.num x))).push (.int (.num y))).push (.int (.num z))) ∨ (quiet = true ∧ s' = s0.push (.int (.num 0)))

abbrev SizeOk2 (quiet : Bool) (s s' : Stack) : Prop := ∃ (s0 : Stack) (a b : Value), s = (s0.push a).push b ∧ SizeOk quiet s0 s'

/-- The numbers of a count, pushed. -/
def pushSizes (quiet : Bool) (x y z : Nat) : VM Unit := do
  VM.pushSmallInt (Int.ofNat x)
  VM.pushSmallInt (Int.ofNat y)
  VM.pushSmallInt (Int.ofNat z)
  if quiet then VM.pushSmallInt (-1)

theorem steps_pushSizes (quiet : Bool) (x y z : Nat) : Steps (pushSizes quiet x y z) (fun _ s s' => SizeOk quiet s s') := by
  intro st
  unfold pushSizes VM.pushSmallInt
  cases quiet <;> simp only [VM.run_bind, VM.run_push, VM.bindRes_ok, if_true, if_false, Bool.false_eq_true, VM.run_pure] <;>
    exact ⟨rfl, fun _ _ => Or.inl ⟨x, y, z, rfl⟩, nofun, fun _ => by first | rfl | trivial⟩

theorem run_pushSizes (quiet : Bool) (x y z : Nat) (st : VmState) : ∃ b st', ExceptT.run (pushSizes quiet x y z) st = (.ok b, st') := by
  unfold pushSizes VM.pushSmallInt
  cases quiet <;> simp only [VM.run_bind, VM.run_push, VM.bindRes_ok, if_true, if_false, Bool.false_eq_true, VM.run_pure] <;> exact ⟨_, _, rfl⟩

/-- What a failed count does. -/
theorem steps_none (quiet : Bool) : Steps (if quiet then VM.pushSmallInt 0 else MonadExceptOf.throw Excno.cellOv) (fun _ s s' => SizeOk quiet s s') := by
  cases quiet
  · exact Steps.throw _ (by decide) _
  · exact Steps.mono (Steps.push _) fun _ _ _ h => Or.inr ⟨rfl, h⟩

/-- The three pops of the handlers. -/
theorem SizeOk2.of {quiet : Bool} {s s1 s2 s' : Stack} {a b : Value} (h1 : s = s1.push b) (h2 : s1 = s2.push a) (h : SizeOk quiet s2 s') :
    SizeOk2 quiet s s' := ⟨s2, a, b, by rw [h1, h2], h⟩

theorem Steps.cdataSize (quiet : Bool) : Steps (VM.execCdataSize quiet) (fun _ s s' => SizeOk2 quiet s s') := by
  unfold VM.execCdataSize
  refine Steps.mono (Steps.bind (Steps.checkUnderflow 2) fun _ => Steps.bind Steps.popInt fun bound => Steps.bind Steps.popMaybeCell fun c =>
    (?_ : Steps _ (fun _ s s' => SizeOk quiet s s'))) ?_
  · rcases bound with _ | n
    · exact Steps.throw_bind (by decide)
    · by_cases hn : n < 0
      · simp only [if_pos hn]
        exact Steps.throw_bind (by decide)
      · simp only [if_neg hn, pure_bind]
        rcases c with _ | c
        · exact steps_pushSizes quiet 0 0 0
        · refine Steps.tryStill (still_visit _ _ _) (fun a => steps_pushSizes quiet a.cells a.bits a.refs) (fun a => run_pushSizes quiet a.cells a.bits a.refs) fun e he => ?_
          split
          · exact steps_none quiet
          · exact Steps.throw _ he _
  · rintro _ s s' ⟨_, s0, rfl, i, s1, h1, c, s2, ⟨_, h2⟩, h⟩
    exact SizeOk2.of h1 h2 h

theorem Steps.sdataSize (quiet : Bool) : Steps (VM.execSdataSize quiet) (fun _ s s' => SizeOk2 quiet s s') := by
  unfold VM.execSdataSize
  refine Steps.mono (Steps.bind (Steps.checkUnderflow 2) fun _ => Steps.bind Steps.popInt fun bound => Steps.bind Steps.popSlice fun c =>
    (?_ : Steps _ (fun _ s s' => SizeOk quiet s s'))) ?_
  · rcases bound with _ | n
    · exact Steps.throw_bind (by decide)
    · by_cases hn : n < 0
      · simp only [if_pos hn]
        exact Steps.throw_bind (by decide)
      · simp only [if_neg hn, pure_bind]
        refine Steps.mono (Steps.bind (Still.steps (Still.forIn_range _ _ _ fun i r => ?_)) fun r => (?_ : Steps _ (fun _ s s' => SizeOk quiet s s'))) ?_
        · repeat' first
            | exact Still.pure _
            | exact still_visit _ _ _
            | (refine Still.bind ?_ fun _ => ?_)
            | (refine Still.tryCatch ?_ fun e he => ?_)
            | exact Still.throw _ he
            | split
        · split
          · exact steps_pushSizes quiet _ _ _
          · exact steps_none quiet
        · rintro _ s s' ⟨_, s0, rfl, h⟩
          exact h
  · rintro _ s s' ⟨_, s0, rfl, i, s1, h1, c, s2, ⟨_, h2⟩, h⟩
    exact SizeOk2.of h1 h2 h

end TvmLean.Engine
