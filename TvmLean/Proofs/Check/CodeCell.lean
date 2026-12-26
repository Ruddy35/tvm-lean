import TvmLean.Proofs.Tx.CodeCell
import TvmLean.Proofs.Exec.FineStep

/-!
# The runs of a code kept in a library

An account whose code is a library cell `L` runs the code `C` that the library collections of the transaction have under
its hash (TvmLean/Proofs/Tx/CodeCell.lean). `RunsCode.start`: the compute phase starts `L` as it starts `C`
(`VmState::convert_code_cell` loads it, from version 9 on), or, where the library is missing, in a cell with one reference
to `L`, and that run commits nothing: its implicit `JMPREF` fails. So the obligations of the inductions over transactions for
`L` are those for `C`, from the same runs: TvmLean/Proofs/Check/InMsg.lean, `keepsRule_of` (TvmLean/Proofs/Check/Rules.lean).
-/

namespace TvmLean.Tx

/-- **The start of the code cell `L`** is that of the code `C`, or a run that commits nothing. -/
theorem RunsCode.start {Lib : LibCond} {L C : Cell} (h : RunsCode Lib L C) {gv : Nat} {libs : Array Cell}
    (hl : Lib.Of gv libs) : convertCodeCell L gv libs = C ∨
      ∀ (data : Cell) (stack : Stack) (c7 : Value) (gl gm gc : Int) (mdd : Nat) (mll : Option Nat) (fuel : Nat),
        (VmState.runWith execInstr fuel { computePhaseInit (convertCodeCell L gv libs) data stack #[c7] gl gm gc gv with
          libraries := libs, maxDataDepth := mdd, maxLibraryLoads := mll }).state.cstate.committed = false := by
  obtain ⟨hC, rfl | ⟨rfl, hh, hv⟩⟩ := h
  · exact Or.inl (convertCodeCell_ordinary L gv libs hC)
  · have hgv : 9 ≤ gv := hv gv hl.1
    unfold convertCodeCell
    dsimp only
    rw [if_pos hgv]
    split
    · rename_i c hc
      exact Or.inl (libraryCell_resolves hC (fun l hm => hh l (hl.2 l hm)) (by omega) hc)
    · rename_i e he
      refine Or.inr fun data stack c7 gl gm gc mdd mll fuel => ?_
      refine Framed.runWith_implicitJmpRef_any (cs := CommittedState.empty) (c := libraryCell C)
        (code := Slice.ofCell (Cell.mkOrdinary #[] #[libraryCell C])) (P := fun r => r.state.cstate.committed = false)
        rfl rfl (show (1 : Nat) ≠ 0 by decide) (show (0 : Nat) < 1 by decide) rfl
        (show (0 : Nat) < freeNestedContJump by decide) rfl rfl rfl rfl (Framed.Ends.all (fun r hr => ?_) rfl) ?_
      · show r.state.cstate.committed = false
        rw [hr]; rfl
      intro R root hroot
      have := resolves_of_refused (gv := gv) (by omega) hroot
      rw [he] at this
      cases this

end TvmLean.Tx
