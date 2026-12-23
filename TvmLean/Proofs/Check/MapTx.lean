import TvmLean.Proofs.Check.MapsTo
import TvmLean.Proofs.Check.Tactic
import TvmLean.Proofs.Check.InMsg

/-!
# The map of a contract over the kinds of transactions

`tools/contract-map` maps the runs of a contract by kind (an external message, an internal message,
tick-tock; global version from 4 and below, as `ran_preserves_ord_of`), a theorem `complete` each.
`ran_on_map`: every committed run of the compute phase of a transaction (`Tx.Ran`) is on a path of one
of the six maps.
-/

namespace TvmLean.Check

open TvmLean.Tx

/-- Every run of `code` from the stack `stack` and data satisfying `P` that commits is one of `Q` of
the data, `c7` and the global version (one satisfying `G`): the statement of the theorem `complete` of
a map. -/
def RunsMap (code : Cell) (P : Option Cell → Prop) (stack : Stack) (G : Nat → Prop)
    (Q : Option Cell → Value → Nat → Int → Cell → Cell → Prop) : Prop :=
  ∀ data : Option Cell, P data → ∀ (c7 : Value) (gl gm gc : Int) (gv : Nat), G gv →
    ∀ (libs : Array Cell) (mdd : Nat) (mll : Option Nat) (lc : Array (Array UInt8)) (fuel : Nat),
      MapsTo Kept.nil (Q data c7 gv) (VmState.runWith execInstr fuel
        (start code (data.getD Cell.empty) stack c7 gl gm gc gv libs mdd mll lc))

/-- **Completeness of the map of a contract.** Every committed run of the compute phase from data
satisfying `P` is on a path of the map of its kind, for the balance, the message, `c7`, the version and
the exit code of the run. -/
theorem ran_on_map {C : Cell} {P : Option Cell → Prop} (hC : C.special = false)
    {Ext ExtOld Int_ IntOld : Int → Int → Cell → Slice → Option Cell → Value → Nat → Int → Cell → Cell → Prop}
    {Tt TtOld : Int → Int → Int → Option Cell → Value → Nat → Int → Cell → Cell → Prop}
    (hext : ∀ bal val msg body, msg.special = false →
      RunsMap C P (computePhaseStack bal val msg body true) (4 ≤ ·) (Ext bal val msg body))
    (hextOld : ∀ bal val msg body, msg.special = false →
      RunsMap C P (computePhaseStack bal val msg body true) (· < 4) (ExtOld bal val msg body))
    (hint : ∀ bal val msg body, msg.special = false →
      RunsMap C P (computePhaseStack bal val msg body false) (4 ≤ ·) (Int_ bal val msg body))
    (hintOld : ∀ bal val msg body, msg.special = false →
      RunsMap C P (computePhaseStack bal val msg body false) (· < 4) (IntOld bal val msg body))
    (htt : ∀ bal addr tock, RunsMap C P (tickTockStack bal addr tock) (4 ≤ ·) (Tt bal addr tock))
    (httOld : ∀ bal addr tock, RunsMap C P (tickTockStack bal addr tock) (· < 4) (TtOld bal addr tock)) :
    ∀ data c4 c5, P data → Ran C data c4 c5 → ∃ (c7 : Value) (gv : Nat) (exit : Int),
      (∃ bal val msg body, (4 ≤ gv ∧ (Ext bal val msg body data c7 gv exit c4 c5 ∨
          Int_ bal val msg body data c7 gv exit c4 c5)) ∨
        (gv < 4 ∧ (ExtOld bal val msg body data c7 gv exit c4 c5 ∨
          IntOld bal val msg body data c7 gv exit c4 c5))) ∨
      ∃ bal addr tock, (4 ≤ gv ∧ Tt bal addr tock data c7 gv exit c4 c5) ∨
        (gv < 4 ∧ TtOld bal addr tock data c7 gv exit c4 c5) := by
  intro data c4 c5 hP hr
  obtain ⟨st, ⟨gv, libs, stack, c7, gl, gm, gc, mdd, mll, hstack, rfl⟩, hcomm, -, rfl, rfl, hmsg⟩ := hr
  rw [convertCodeCell_ordinary C gv libs hC] at hcomm ⊢
  have hst : ({ computePhaseInit C (data.getD Cell.empty) stack #[c7] gl gm gc gv with
      libraries := libs, maxDataDepth := mdd, maxLibraryLoads := mll } : VmState) =
      start C (data.getD Cell.empty) stack c7 gl gm gc gv libs mdd mll #[] := rfl
  rw [hst, vmFinal_eq] at hcomm ⊢
  refine ⟨c7, gv, (VmState.runWith execInstr ((start C (data.getD Cell.empty) stack c7 gl gm gc gv libs mdd
    mll #[]).gas.stepBound + 16) (start C (data.getD Cell.empty) stack c7 gl gm gc gv libs mdd mll #[])).exitCode, ?_⟩
  rcases hstack with ⟨bal, val, msg, body, ext, rfl⟩ | ⟨bal, addr, tock, rfl⟩
  · have hm : msg.special = false := hmsg bal val msg body ext rfl
    refine Or.inl ⟨bal, val, msg, body, ?_⟩
    by_cases hgv : 4 ≤ gv
    · refine Or.inl ⟨hgv, ?_⟩
      cases ext
      · exact Or.inr (hint bal val msg body hm data hP c7 gl gm gc gv hgv libs mdd mll #[] _ hcomm)
      · exact Or.inl (hext bal val msg body hm data hP c7 gl gm gc gv hgv libs mdd mll #[] _ hcomm)
    · have hgv' : gv < 4 := by omega
      refine Or.inr ⟨hgv', ?_⟩
      cases ext
      · exact Or.inr (hintOld bal val msg body hm data hP c7 gl gm gc gv hgv' libs mdd mll #[] _ hcomm)
      · exact Or.inl (hextOld bal val msg body hm data hP c7 gl gm gc gv hgv' libs mdd mll #[] _ hcomm)
  · refine Or.inr ⟨bal, addr, tock, ?_⟩
    by_cases hgv : 4 ≤ gv
    · exact Or.inl ⟨hgv, htt bal addr tock data hP c7 gl gm gc gv hgv libs mdd mll #[] _ hcomm⟩
    · have hgv' : gv < 4 := by omega
      exact Or.inr ⟨hgv', httOld bal addr tock data hP c7 gl gm gc gv hgv' libs mdd mll #[] _ hcomm⟩

end TvmLean.Check
