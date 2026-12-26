import TvmLean.Proofs.Engine.Contexts

/-!
# The engine: a run it cannot go on with, by the steps of `ran_case`

`Later Γ n s` at an instruction the engine has no rule for (or none for its arguments): the goals `check_paths`
(TvmLean/Proofs/Check/Tactic.lean, FastStep.lean) proves, `Keeps P (VmState.runWith execInstr m x)` for the states `x` that
`s` stands for, written out; what the engine does not say of `x` (the gas, the loaded cells, the counters) are variables.
A state committed before (`COMMIT`) is one more goal, with what the engine showed of it.
-/

namespace TvmLean.Engine

open TvmLean Framed Check

/-- The state `s` with what it does not say. -/
def fullState (l : List SVal) (c0 c1 c2 c3 : SCont) (c4 c5 : Cell) (c7 : List SVal) (cc : SCont) (gv : Nat) (libs : Array Cell)
    (mll : Option Nat) (gas : GasLimits) (ck : Nat) (lc : Array (Array UInt8)) (cs : Array CallFrame) (cst : CommittedState) (mdd : Nat)
    (gfree : Int) (eb : Nat) (hx : Bool) (st : Nat) (ll : Array BitString) : VmState :=
  { stack := denStack l
    regs := { c0 := c0.den, c1 := c1.den, c2 := c2.den, c3 := c3.den, c4 := c4, c5 := c5, c7 := (denList c7).toArray }
    cc := cc.den, cp := 0, gas := gas, chksgnCounter := ck, loadedCells := lc, libraries := libs, callStack := cs, cstate := cst
    maxDataDepth := mdd, globalVersion := gv, freeGasConsumed := gfree, getExtraBalanceCounter := eb, handlingExc := hx, steps := st
    maxLibraryLoads := mll, loadedLibraries := ll }

theorem later_full {Γ : Ctx} {n : Nat} {l : List SVal} {c0 c1 c2 c3 : SCont} {c4 c5 : Cell} {c7 : List SVal} {cc : SCont}
    (h : ∀ m gas ck lc cs cst mdd gfree eb hx st ll, (∀ r : StepResult, r.state.cstate = cst → Γ.P r) →
      Γ.P (VmState.runWith execInstr m (fullState l c0 c1 c2 c3 c4 c5 c7 cc Γ.gv Γ.libs Γ.mll gas ck lc cs cst mdd gfree eb hx st ll))) :
    Later Γ n ⟨l, c0, c1, c2, c3, c4, c5, c7, cc, 0⟩ := by
  refine ⟨fun m _ x hd h1 h2 => ?_⟩
  have e : x = fullState l c0 c1 c2 c3 c4 c5 c7 cc Γ.gv Γ.libs Γ.mll x.gas x.chksgnCounter x.loadedCells x.callStack x.cstate
      x.maxDataDepth x.freeGasConsumed x.getExtraBalanceCounter x.handlingExc x.steps x.loadedLibraries := by
    obtain ⟨stack, regs, cc', cp, gas, ck, lc, libs, cs, cst, mdd, gv, gfree, eb, ch, hx, st, mll, ll, lr, lm⟩ := x
    have a1 := hd.stack; have a2 := hd.regs; have a3 := hd.cc; have a4 := hd.cp; have a5 := hd.gv; have a6 := hd.libs
    have a7 := hd.mll; have a8 := Nat.le_zero.mp hd.chain
    simp only at a1 a2 a3 a4 a5 a6 a7 a8 h1 h2
    subst a1 a2 a3 a4 a5 a6 a7 a8 h1 h2
    rfl
  rw [e]
  exact h m _ _ _ _ _ _ _ _ _ _ _ hd.com

theorem later_keeps {P : Option Cell → Prop} {gv lo : Nat} {libs : Array Cell} {mll : Option Nat} {n : Nat} {l : List SVal}
    {c0 c1 c2 c3 : SCont} {c4 c5 : Cell} {c7 : List SVal} {cc : SCont}
    (h0 : ∀ m gas ck lc cs mdd gfree eb hx st ll d a, Keeps P (VmState.runWith execInstr m
      (fullState l c0 c1 c2 c3 c4 c5 c7 cc gv libs mll gas ck lc cs ⟨d, a, false⟩ mdd gfree eb hx st ll)))
    (h1 : ∀ m gas ck lc cs mdd gfree eb hx st ll d a, P (some d) → SafeActs a → Keeps P (VmState.runWith execInstr m
      (fullState l c0 c1 c2 c3 c4 c5 c7 cc gv libs mll gas ck lc cs ⟨d, a, true⟩ mdd gfree eb hx st ll))) :
    Later (keepsCtx P gv lo libs mll) n ⟨l, c0, c1, c2, c3, c4, c5, c7, cc, 0⟩ := by
  refine later_full fun m gas ck lc cs cst mdd gfree eb hx st ll hcom => ?_
  obtain ⟨d, a, _ | _⟩ := cst
  · exact h0 _ _ _ _ _ _ _ _ _ _ _ _ _
  · obtain ⟨hp, ha⟩ := hcom (.continue (fullState l c0 c1 c2 c3 c4 c5 c7 cc gv libs mll gas ck lc cs ⟨d, a, true⟩ mdd gfree eb hx st ll)) rfl rfl
    exact h1 _ _ _ _ _ _ _ _ _ _ _ _ _ hp ha

theorem later_keepsActs {P : Option Cell → Prop} {A : Cell → Cell → Prop} {gv lo : Nat} {libs : Array Cell} {mll : Option Nat} {n : Nat}
    {l : List SVal} {c0 c1 c2 c3 : SCont} {c4 c5 : Cell} {c7 : List SVal} {cc : SCont}
    (h0 : ∀ m gas ck lc cs mdd gfree eb hx st ll d a, KeepsActs P A (VmState.runWith execInstr m
      (fullState l c0 c1 c2 c3 c4 c5 c7 cc gv libs mll gas ck lc cs ⟨d, a, false⟩ mdd gfree eb hx st ll)))
    (h1 : ∀ m gas ck lc cs mdd gfree eb hx st ll d a, P (some d) → A d a → KeepsActs P A (VmState.runWith execInstr m
      (fullState l c0 c1 c2 c3 c4 c5 c7 cc gv libs mll gas ck lc cs ⟨d, a, true⟩ mdd gfree eb hx st ll))) :
    Later (keepsActsCtx P A gv lo libs mll) n ⟨l, c0, c1, c2, c3, c4, c5, c7, cc, 0⟩ := by
  refine later_full fun m gas ck lc cs cst mdd gfree eb hx st ll hcom => ?_
  obtain ⟨d, a, _ | _⟩ := cst
  · exact h0 _ _ _ _ _ _ _ _ _ _ _ _ _
  · obtain ⟨hp, ha⟩ := hcom (.continue (fullState l c0 c1 c2 c3 c4 c5 c7 cc gv libs mll gas ck lc cs ⟨d, a, true⟩ mdd gfree eb hx st ll)) rfl rfl
    exact h1 _ _ _ _ _ _ _ _ _ _ _ _ _ hp ha

/-- The two goals of `later_keeps` for a blocked state, the state written out as `ran_case` has it. -/
macro "engine_unfold" : tactic => `(tactic| (
  first | apply later_keeps | apply later_keepsActs
  all_goals intros
  all_goals simp only [fullState, denStack, denList, SVal.den, SCont.den, SRegs.den, denOpt, List.push_toArray, List.nil_append, List.cons_append,
    Nat.add_zero, List.append_nil]))

end TvmLean.Engine
