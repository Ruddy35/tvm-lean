import TvmLean.Proofs.Engine.RulesFlow
import TvmLean.Proofs.Engine.RulesStack2
import TvmLean.Proofs.Exec.Spec.CallArgs
import TvmLean.Proofs.Exec.Spec.SetContVarArgs

/-!
# The engine: calls that pass some values, continuations that carry values

`CALLXARGS p,-1`: the callee gets the top `p` values, the others come back under its results (`SCont.clo`).
-/

namespace TvmLean

/-- The stacks of a call that passes `p` values to a continuation without closure data. -/
theorem VM.run_callComputeStacks_args (st : VmState) (stack : Stack) (p : Nat) (h : ¬stack.size < p) :
    ExceptT.run (VM.callComputeStacks stack #[] (-1) (Int.ofNat p)) st =
      (.ok (stack.take (stack.size - p), stack.extract (stack.size - p) stack.size, true), st) := by
  unfold VM.callComputeStacks
  have h1 : ¬ (stack.size : Int) < -1 := by omega
  have h2 : ¬ (p : Int) < -1 := by omega
  simp [h1, h2, h, VM.run_pure]

/-- A call that passes `p` values, of plain code without a `c0` of its own. -/
theorem VM.run_call_args (st : VmState) (code : Slice) (saved : Continuation) (cregs : OrdCregs) (hc0 : cregs.c0 = none) (p : Nat) :
    ExceptT.run (VM.call (.ordinary code saved cregs OrdCdata.empty) (Int.ofNat p) (-1)) st =
      if st.stack.size < p then (.error .stkUnd, st)
      else (.ok (), { ({ st with stack := st.stack.extract (st.stack.size - p) st.stack.size } : VmState).consumeStackGas
            (st.stack.extract (st.stack.size - p) st.stack.size).size with
          regs := { st.regs with c0 := st.retContWith (st.stack.take (st.stack.size - p)) }, cc := .ordinary code saved cregs OrdCdata.empty }) := by
  unfold VM.call
  simp only [VM.run_bind, VM.run_get, VM.bindRes_ok, hc0, Option.isSome_none, Bool.false_eq_true, if_false]
  by_cases h : st.stack.size < p
  · simp [h, VM.run_bind, VM.run_throw]
  · simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, ge_iff_le, decide_true, if_true, Int.toNat_natCast, gt_iff_lt, h, if_false,
      VM.run_bind, VM.run_pure, VM.bindRes_ok, OrdCdata.empty]
    rw [show (p : Int) = Int.ofNat p from rfl, VM.run_callComputeStacks_args _ _ _ h]
    simp only [VM.run_bind, VM.run_set, VM.run_modify, VM.bindRes_ok, VM.run_get, if_true, VmState.consumeStackGas_eq, VmState.consumeGas]
    obtain ⟨stack, regs, cc, cp, gas⟩ := st
    cases cc <;> rfl

namespace Engine

open TvmLean Framed

/-- The first `n` values and the others; `True` if there are fewer. -/
def takeK (n : Nat) (l : List SVal) (f : List SVal → List SVal → Prop) : Prop :=
  match n with
  | 0 => f [] l
  | n + 1 => match l with
    | [] => True
    | v :: l => takeK n l fun a r => f (v :: a) r

theorem takeK_spec {n : Nat} {l : List SVal} {f : List SVal → List SVal → Prop} (h : takeK n l f) :
    l.length < n ∨ (n ≤ l.length ∧ f (l.take n) (l.drop n)) := by
  induction n generalizing l f with
  | zero => exact Or.inr ⟨Nat.zero_le _, h⟩
  | succ n ih => cases l with
    | nil => exact Or.inl (Nat.succ_pos _)
    | cons v l => rcases ih h with h | ⟨h, h'⟩
                  · exact Or.inl (Nat.succ_lt_succ h)
                  · exact Or.inr ⟨Nat.succ_le_succ h, h'⟩

variable {Γ : Ctx} {x₀ : VmState} {R : Array BitString} {s : SState} {x : VmState}

/-- The continuation of the code after a call that kept the values `l`. -/
def SState.retWith (s : SState) (l : List SVal) : SCont :=
  match s with
  | ⟨_, c0, _, _, _, _, _, _, cc, _⟩ => match cc with
    | .code r c _ => .clo r c (.mk (some c0) none none none none none none) l
    | _ => .quit 0

theorem Here.retContWith (h : Here Γ x₀ R s x) (hc : s.InCode) (l : List SVal) : x.retContWith (denStack l) = (s.retWith l).den := by
  have h2 := h.den.regs
  have h3 := h.den.cc
  obtain ⟨r, c, hc⟩ := hc
  unfold VmState.retContWith
  rw [h3, h2]
  obtain ⟨_, c0, _, _, _, _, _, _, cc, _⟩ := s
  subst hc
  rw [denStack_toArray]
  rfl

/-- A call that passes `p` values. -/
def callArgsK (k : SCont) (p : Nat) (K : SState → Prop) (s : SState) (l : List SVal) : Prop :=
  match k with
  | .code _ _ _ => match k.hasC0? with
    | some false => takeK p l fun a r => K (((s.setStack a).setC0 (s.retWith r)).setCc k)
    | _ => False
  | _ => False

/-- `CALLXARGS p,-1`. -/
def wCallxArgs (p : Nat) : Wp := fun _ K _ s => popContK s.stack fun k l => callArgsK k p K s l

theorem callxArgs_rule (p : Nat) : Rule (.callxArgs p (-1)) (wCallxArgs p) := by
  rule_start
  pop_next Out.popCont'
  intro k l y hw hh
  unfold callArgsK at hw
  split at hw
  · rename_i t c r
    split at hw
    · rename_i hk
      have h0 : r.den.c0 = none := by
        have := hasC0?_den hk
        simpa [SCont.den, Continuation.hasC0] using this
      have hs : y.stack = denStack l := by rw [hh.den.stack, setStack_stack]
      have hret := hh.retContWith (setStack_inCode hc)
      rw [SCont.den, VM.run_call_args _ _ _ _ h0]
      refine Out.iteRes (fun _ => hh.err' (e := .stkUnd) (by decide)) (fun hp => ?_)
      rcases takeK_spec hw with hlt | ⟨hle, hw⟩
      · rw [hs, denStack_size] at hp; exact absurd hlt hp
      have e1 : y.stack.extract (y.stack.size - p) y.stack.size = denStack (l.take p) := by
        rw [hs, ← denStack_top hle]
      have e2 : y.stack.take (y.stack.size - p) = denStack (l.drop p) := by rw [hs, denStack_drop hle]
      have e3 : (s.setStack l).retWith (l.drop p) = s.retWith (l.drop p) := by cases s; rfl
      rw [e1, e2, hret, e3]
      have hb := hh.setStack (l.take p)
      rw [setStack_setStack] at hb
      exact Here.next (((hb.gas (({ y with stack := denStack (l.take p) } : VmState).consumeStackGas (denStack (l.take p)).size).gas).setC0 (s.retWith (l.drop p))).setCc (.code t c r)) (hK _ hw)
    · exact hw.elim
  · exact hw.elim

/-- `SETCONTVARARGS` with -1 for the number of results: the values under the continuation go with it. Their number must be written
out: the evaluation is stuck otherwise. -/
def wSetContVarArgs : Wp := fun _ K _ s => match s.stack with
  | m :: v :: k :: l => match m, v, k with
    | .int more, .int copy, .cont k => match k with
      | .code t c r => match decide (more = -1) with
        | true => 0 ≤ copy → takeK copy.toNat l fun a rest => K (s.setStack (.cont (.clo t c r a) :: rest))
        | false => False
      | _ => False
    | _, _, _ => False
  | _ => False

theorem setContVarArgs_rule : Rule .setContVarArgs wSetContVarArgs := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw
  unfold wSetContVarArgs at hw
  split at hw
  · rename_i m v k l hl
    split at hw
    · rename_i more copy k
      split at hw
      · rename_i t c r
        split at hw
        · rename_i hm
          have hm : more = -1 := by simpa using hm
          subst hm
          have hs : x.stack = (((denStack l).push (.cont (.ordinary t (.quit 0) r.den OrdCdata.empty))).push (.int (.num copy))).push (.int (.num (-1))) := by
            rw [h.den.stack, hl]; rfl
          rw [Spec.setContVarArgs_ord x (denStack l) t (.quit 0) r.den copy (-1) hs]
          refine Out.iteRes (fun _ => h.err (e := .rangeChk) (by decide) _) (fun _ => ?_)
          refine Out.iteRes (fun _ => h.err (e := .rangeChk) (by decide) _) (fun h0 => ?_)
          refine Out.iteRes (fun _ => h.err (e := .stkUnd) (by decide) _) (fun hp => ?_)
          rcases takeK_spec (hw (by omega)) with hlt | ⟨hle, hw⟩
          · rw [denStack_size] at hp; exact absurd hlt hp
          refine Out.iteRes (fun hz => ?_) (fun hz => ?_)
          · -- nothing to take
            have e0 : l.take copy.toNat = [] := by rw [hz.1]; rfl
            have e1 : l.drop copy.toNat = l := by rw [hz.1]; rfl
            rw [e0, e1] at hw
            exact Here.next (h.setStack (.cont (.clo t c r []) :: l)) (hK _ hw)
          · refine Out.iteRes (fun hz' => absurd ⟨hz', rfl⟩ hz) (fun _ => ?_)
            rw [denStack_drop hle]
            rw [show (denStack l).extract ((denStack l).size - copy.toNat) (denStack l).size = denStack (l.take copy.toNat) from denStack_top hle,
              denStack_toArray (l.take copy.toNat)]
            exact Here.next ((h.setStack (.cont (.clo t c r (l.take copy.toNat)) :: l.drop copy.toNat)).gas
              (({ x with stack := denStack (l.drop copy.toNat) } : VmState).consumeStackGas copy.toNat).gas) (hK _ hw)
        · exact hw.elim
      · exact hw.elim
    · exact hw.elim
  · exact hw.elim

end Engine
end TvmLean
