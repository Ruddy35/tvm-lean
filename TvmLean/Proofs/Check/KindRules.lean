import TvmLean.Proofs.Check.Rules
import TvmLean.Proofs.Tx.KindRules

/-!
# Checking rules on the transactions of one kind

`keepsRuleFor_of`: `KeepsRuleFor` (TvmLean/Proofs/Tx/KindRules.lean) from the runs of the kinds `k`, global version from 4 and
below, as `keepsRule_of` (TvmLean/Proofs/Check/Rules.lean) has `KeepsRule` from the runs of all kinds. For a contract the tool
follows to the end for one kind of message only.
-/

namespace TvmLean.Check

open TvmLean.Tx

theorem keepsRuleFor_of {Lib : LibCond} {k : MsgKind → Prop} {L C : Cell} {P : Option Cell → Prop} {A : Env → Cell → Prop} {K : Env → Cell → Prop}
    {R : Env → Cell → Cell → Cell → Prop}
    (hC : RunsCode Lib L C) (hA : ∀ e c5, A e c5 → ∀ c, ActionIn c5 (.setCode c) → K e c)
    (h : RunsRuleOf L C P A R k (4 ≤ ·)) (hOld : RunsRuleOf L C P A R k (· < 4)) : KeepsRuleForWith Lib k L P K R := by
  intro e data c4 c5 hkind hwf hP hr
  obtain ⟨st, ⟨gv, libs, stack, c7, gl, gm, gc, mdd, mll, -, rfl⟩, ⟨hs, ⟨params, hc7, hpar⟩, hgv⟩, hcomm, -,
    rfl, rfl, hl⟩ := hr
  replace hs : stack = e.stack := hs
  replace hgv : gv = e.gv := hgv
  replace hc7 : c7 = .tuple params := by
    have h : (#[c7] : Array Value) = #[.tuple params] := hc7
    exact (List.cons.inj (congrArg Array.toList h)).1
  subst hs hgv hc7
  rcases hC.start (gv := e.gv) (libs := libs) hl with hc | hno
  rotate_left
  · rw [vmFinal_eq, hno] at hcomm; cases hcomm
  rw [hc] at hcomm ⊢
  have hst : ({ computePhaseInit C (data.getD Cell.empty) e.stack #[.tuple params] gl gm gc e.gv with
      libraries := libs, maxDataDepth := mdd, maxLibraryLoads := mll } : VmState) =
      start C (data.getD Cell.empty) e.stack (.tuple params) gl gm gc e.gv libs mdd mll #[] := rfl
  rw [hst, vmFinal_eq] at hcomm ⊢
  have hk : ∀ fuel, KeepsActs P (fun c4 c5 => A e c5 ∧ R e (data.getD Cell.empty) c4 c5) (VmState.runWith execInstr fuel
      (start C (data.getD Cell.empty) e.stack (.tuple params) gl gm gc e.gv libs mdd mll #[])) := by
    intro fuel
    by_cases hv : 4 ≤ e.gv
    · exact h e hkind hwf hv data hP params hpar gl gm gc libs mdd mll #[] fuel
    · exact hOld e hkind hwf (by omega) data hP params hpar gl gm gc libs mdd mll #[] fuel
  obtain ⟨h4, h5, hR⟩ := hk _ hcomm
  exact ⟨h4, hA e _ h5, hR⟩

end TvmLean.Check
