import TvmLean.Proofs.Engine.RulesAny
import TvmLean.Proofs.Exec.Spec.HashExt

/-!
# The engine: `HASHEXT`

The number of slices and builders hashed is on the top of the stack: one written out. Of the hash nothing is said.
-/

namespace TvmLean.Engine

open TvmLean Framed

theorem Steps.getStack : Steps (get : VM VmState) (fun a s s' => s' = s ∧ a.stack = s) := by
  intro st; rw [VM.run_get]; exact ⟨Frame.refl _, fun _ h => by cases h; exact ⟨rfl, rfl⟩, nofun, fun _ => rfl⟩

theorem Steps.takeStack (k : Nat) : Steps (modify fun st => { st with stack := st.stack.take (st.stack.size - k) } : VM Unit)
    (fun _ s s' => s' = s.take (s.size - k)) := by
  intro st; rw [VM.run_modify]; exact ⟨rfl, fun _ _ => rfl, nofun, fun _ => rfl⟩

theorem Steps.forIn_list_keep {α β : Type} (l : List α) (b0 : β) (f : α → β → VM (ForInStep β)) (hf : ∀ x b, Steps (f x b) (fun _ s s' => s' = s)) :
    Steps (forIn l b0 f) (fun _ s s' => s' = s) := by
  induction l generalizing b0 with
  | nil => simp only [List.forIn_nil]; exact Steps.pure_end fun _ => rfl
  | cons x l ih =>
    simp only [List.forIn_cons]
    refine Steps.keep_bind (hf x b0) fun r => ?_
    cases r with
    | done b => exact Steps.pure_end fun _ => rfl
    | yield b => exact ih b

theorem Steps.forIn_range_keep {β : Type} (r : Std.Range) (b0 : β) (f : Nat → β → VM (ForInStep β)) (hf : ∀ x b, Steps (f x b) (fun _ s s' => s' = s)) :
    Steps (forIn r b0 f) (fun _ s s' => s' = s) := by
  rw [Std.Range.forIn_eq_forIn_range']
  exact Steps.forIn_list_keep _ _ _ hf

theorem finish_err {acc : BitByteAcc} {e : Excno} (h : acc.finish = .error e) : 2 ≤ e.toInt := by
  unfold BitByteAcc.finish at h
  split at h <;> first | (cases h; decide) | (cases h)

/-- `HASHEXT 0`: the hash is an integer. -/
abbrev HashOk (s s' : Stack) : Prop :=
  ∃ (S : Stack) (n : Int), s = S.push (.int (.num n)) ∧ 0 ≤ n ∧ n.toNat ≤ S.size ∧ ∃ v, s' = (S.take (S.size - n.toNat)).push v

theorem Steps.hashExt (r : Bool) : Steps (HashExt.prog 0 false r) (fun _ s s' => HashOk s s') := by
  unfold HashExt.prog
  refine Steps.mono (Steps.bind Steps.getStack fun g => Steps.bind Steps.getStack fun b => Steps.bind Steps.popInt fun c =>
    (?_ : Steps _ (fun _ s s' => ∃ n, c = .num n ∧ 0 ≤ n ∧ n.toNat + 1 ≤ b.stack.size ∧ ∃ v, s' = (s.take (s.size - n.toNat)).push v))) ?_
  · cases c with
    | nan => exact Steps.throw_bind (by decide)
    | num n =>
      simp only
      by_cases hn : n < 0 ∨ n > Int.ofNat b.stack.size - 1 - (if false = true ∧ g.globalVersion ≥ 9 then 1 else 0)
      · simp only [decide_eq_true hn, if_true]; exact Steps.throw_bind (by decide)
      simp only [decide_eq_false hn]
      simp only [Bool.false_eq_true, if_false, false_and] at hn
      simp only [Bool.false_eq_true, if_false, pure_bind]
      have hb : 0 ≤ n ∧ n.toNat + 1 ≤ b.stack.size := by simp only [Int.ofNat_eq_coe] at hn; omega
      refine Steps.mono (P := fun _ s s' => ∃ v, s' = (s.take (s.size - n.toNat)).push v) ?_ fun _ _ _ h => ⟨n, rfl, hb.1, hb.2, h⟩
      refine Steps.keep_bind Steps.get fun st0 => ?_
      try simp only []
      refine Steps.keep_bind (Steps.forIn_range_keep _ _ _ fun i acc => ?_) fun acc => ?_
      · split
        · try simp only [pure_bind]
          exact Steps.keep_bind (Steps.consumeGas _) fun _ => Steps.pure_end fun _ => rfl
        · try simp only [pure_bind]
          exact Steps.keep_bind (Steps.consumeGas _) fun _ => Steps.pure_end fun _ => rfl
        · exact Steps.mono (Steps.bind (Steps.takeStack _) fun _ => Steps.throw_bind (R := fun _ _ => False) (by decide))
            (by rintro _ _ _ ⟨_, _, _, h⟩; exact h.elim)
      refine Steps.mono (Steps.bind (Steps.takeStack _) fun _ => (?_ : Steps _ (fun _ s s' => ∃ v, s' = s.push v))) ?_
      · split
        · try simp only [pure_bind]
          split
          · exact Steps.pushIntQuiet_kind_end fun s n => ⟨_, rfl⟩
          · exact Steps.push_end fun s => ⟨_, rfl⟩
        · rename_i e he
          exact Steps.throw_bind (finish_err he)
      · rintro _ s s' ⟨_, s1, rfl, h⟩; exact h
  · rintro _ s s' ⟨g, s0, ⟨rfl, _⟩, b, s1, ⟨rfl, hb⟩, c, s2, h1, n, rfl, h0, hn, v, rfl⟩
    refine ⟨s2, n, h1, h0, ?_, v, rfl⟩
    rw [hb, h1, Array.size_push] at hn
    omega

def wHashExt : Wp := fun _ K _ s => popK s.stack fun v l => match v with
  | .int n => match n with
    | .ofNat k => underK l k fun l => ∀ v : Value, K (s.setStack (.any v :: l))
    | .negSucc _ => True
  | _ => False

theorem underK_drop {l : List SVal} {k : Nat} {f : List SVal → Prop} (h : underK l k f) (hk : k ≤ l.length) : f (l.drop k) := by
  induction k generalizing l with
  | zero => unfold underK at h; exact h
  | succ k ih => cases l with
    | nil => simp at hk
    | cons v l => exact ih h (by simpa using hk)

theorem hashExt_rule (r : Bool) : Rule (.cryptoOp (.hashExt 0 false r)) wHashExt := by
  refine steps_rule (m := HashExt.prog 0 false r) (fun x => Spec.hashExt_sha256 x false r) (Steps.hashExt r) ?_
  rintro Γ K K' s hw s' ⟨S, n, h, h0, hn, v, rfl⟩
  obtain ⟨v1, l, e, rfl, hv⟩ := denStack_push h
  unfold wHashExt popK at hw
  rw [e] at hw
  simp only at hw
  cases v1 with
  | int m =>
    cases hv
    cases n with
    | negSucc _ => omega
    | ofNat k =>
      rw [denStack_size] at hn
      refine ⟨.any v :: l.drop k, ?_, Or.inl (underK_drop hw hn v)⟩
      rw [denStack_drop hn]; rfl
  | _ => exact hw.elim

end TvmLean.Engine
