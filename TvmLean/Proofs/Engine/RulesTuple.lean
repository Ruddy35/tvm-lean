import TvmLean.Proofs.Engine.RulesRest
import TvmLean.Proofs.Exec.Spec.Tuple

/-!
# The engine: rules of tuples, of the least and greatest keys of a dictionary, more flags
-/

namespace TvmLean.Engine

open TvmLean Framed

/-! ## Tuples -/

theorem denList_reverse (l : List SVal) : (denList l.reverse).toArray = denStack l := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [denStack, ← ih, denList_eq, denList_eq]
    simp

/-- The list reversed, built at once. -/
def revK (l acc : List SVal) (f : List SVal → Prop) : Prop := match l with
  | [] => f acc
  | v :: l => revK l (v :: acc) f
theorem revK_eq {l acc : List SVal} {f : List SVal → Prop} (h : revK l acc f) : f (l.reverse ++ acc) := by
  induction l generalizing acc with
  | nil => exact h
  | cons v l ih => have := ih h; simpa using this

/-- `n TUPLE`. -/
def wMktuple (n : Nat) : Wp := fun _ K _ s => splitK s.stack n fun t l => revK t [] fun t => K (s.setStack (.tuple t :: l))
theorem mktuple_rule (n : Nat) : Rule (.tupleOp (.mktuple n)) (wMktuple n) := by
  intro Γ m K K' hΓ hK hK' s x₀ R x h hc hH hw
  rw [Spec.mktuple]
  refine Out.iteRes (fun hn => ?_) (fun _ => h.err' (e := .stkUnd) (by decide))
  have hs := h.den.stack
  rw [hs, denStack_size] at hn
  have hw := revK_eq (splitK_eq hw hn)
  rw [List.append_nil] at hw
  refine Here.next (Here.gas (h.setStack' (l := .tuple (s.stack.take n).reverse :: s.stack.drop n) ?_) _) (hK _ hw)
  rw [hs, denStack_drop hn, denStack, SVal.den]
  congr 2
  rw [denList_reverse, ← denStack_top hn]

/-- `n UNTUPLE`: a tuple written out, or any value. -/
def anyList (ps : Array Value) : Nat → List SVal
  | 0 => []
  | n + 1 => .any ps[n]! :: anyList ps n

def wUntuple (n : Nat) : Wp := fun _ K _ s => popK s.stack fun v l => match v with
  | .tuple t => t.length = n → revK t l fun l => K (s.setStack l)
  | .any w => ∀ ps, w = .tuple ps → ps.size = n → K (s.setStack (anyList ps n ++ l))
  | _ => True

theorem anyList_den (ps : Array Value) (n : Nat) (h : n ≤ ps.size) : denStack (anyList ps n) = ps.take n := by
  induction n with
  | zero => simp [anyList, denStack]
  | succ n ih =>
    rw [anyList, denStack, ih (by omega)]
    apply Array.ext
    · simp; omega
    · intro i h1 h2
      simp [Array.getElem_push]
      split
      · rfl
      · have : i = n := by simp at h2; omega
        subst this
        simp [SVal.den, getElem!_pos ps i (by omega)]

theorem untuple_rule (n : Nat) : Rule (.tupleOp (.untuple n)) (wUntuple n) := by
  intro Γ m K K' hΓ hK hK' s x₀ R x h hc hH hw
  unfold wUntuple at hw
  have e : ∀ x, ExceptT.run (execInstr (.tupleOp (.untuple n))) x = ExceptT.run (VM.pop >>= fun v => match v with
      | .tuple items => if items.size = n then do
            for i in [0:n] do VM.push (items[i]!)
            modify fun st => st.consumeTupleGas n
          else throw .typeChk
      | _ => throw .typeChk) x := by intro x; vm_open; rfl
  have done : ∀ (l : List SVal) (items : Array Value) (l' : List SVal), x.stack = (denStack l).push (.tuple items) →
      (items.size = n → denStack l ++ items = denStack l' ∧ K (s.setStack l')) →
      Out x₀ R (ExceptT.run (execInstr (.tupleOp (.untuple n))) x) (fun _ y => Next Γ x₀ R m y) := by
    intro l items l' hs hk
    rw [Spec.untuple x (denStack l) items n hs]
    refine Out.iteRes (fun hn => ?_) (fun _ => h.err (e := .typeChk) (by decide) _)
    obtain ⟨e1, hk⟩ := hk hn
    exact Here.next (Here.gas (h.setStack' e1) _) (hK _ hk)
  cases hl : s.stack with
  | nil => rw [e]; exact Out.bind (Out.pop h (F := fun _ _ => False) (by rw [hl]; trivial) fun _ _ h => h.elim)
  | cons v l =>
    rw [hl] at hw
    have hs : x.stack = (denStack l).push v.den := by rw [h.den.stack, hl]; rfl
    have bad : (∀ items, v.den ≠ .tuple items) → Out x₀ R (ExceptT.run (execInstr (.tupleOp (.untuple n))) x) (fun _ y => Next Γ x₀ R m y) := by
      intro hv
      rw [e, VM.run_bind, run_pop_den h hl, VM.bindRes_ok]
      have : ∀ w : Value, (∀ items, w ≠ .tuple items) → ExceptT.run (match w with
          | .tuple items => if items.size = n then do
                for i in [0:n] do VM.push (items[i]!)
                modify fun st => st.consumeTupleGas n
              else throw .typeChk
          | _ => throw .typeChk : VM Unit) { x with stack := denStack l } = (.error .typeChk, { x with stack := denStack l }) := by
        intro w hw; cases w <;> first | rfl | exact absurd rfl (hw _)
      rw [this _ hv]
      exact h.err (e := .typeChk) (by decide) _
    cases v with
    | tuple t =>
      refine done l (denList t).toArray (t.reverse ++ l) hs fun hn => ⟨?_, revK_eq (hw (by simpa [denList_eq] using hn))⟩
      rw [denStack_append, ← denList_reverse t.reverse, List.reverse_reverse]
    | any w => cases w with
      | tuple ps =>
        refine done l ps (anyList ps n ++ l) hs fun hn => ⟨?_, hw ps rfl hn⟩
        rw [denStack_append, anyList_den ps n (by omega), ← hn]
        simp
      | _ => exact bad (by intro items h; cases h)
    | maybe o => cases o <;> exact bad (by intro items h; cases h)
    | _ => exact bad (by intro items h; cases h)

end TvmLean.Engine
