import TvmLean.Model.Cell.Primitives

/-!
# Libraries from version 4 on

Before version 4 `VmState::load_library` looks a library up with the VM's own interface: the nodes of the collections are loaded,
charged, and followed if they are library cells (`libraryLookupLoads`). From version 4 on the lookup makes no loads
(`libraryFindLoads_free`), and what a cell loads as is what its chain of libraries ends in (`libraryResolveLoads_ok`).
-/

namespace TvmLean

/-- From version 4 on the libraries are looked for without loads (`VmState::load_library`, vm.cpp:657). -/
theorem libraryFindLoads_free (resolve : Cell → Array LibraryLoadStep → Array LibraryLoadStep × Except Excno Cell) {gv : Nat}
    (hv : 4 ≤ gv) (h : BitString) : ∀ (libs : List Cell) (ls : Array LibraryLoadStep),
      libraryFindLoads resolve gv h libs ls = (ls, .ok (libs.findSome? (lookupLibraryIn? h))) := by
  intro libs
  induction libs with
  | nil => intro ls; rfl
  | cons lib libs ih =>
    intro ls
    rw [libraryFindLoads, if_pos hv, List.findSome?_cons]
    cases lookupLibraryIn? h lib with
    | some r => rfl
    | none => exact ih ls

/-- From version 4 on a cell resolves as its loads end. -/
theorem libraryResolveLoads_ok {libs : Array Cell} {gv : Nat} (hv : 4 ≤ gv) {c root : Cell} {R : Array BitString} :
    (libraryResolveLoads libs gv c R).2 = .ok root ↔
      (libraryResolveLoadsAux libs gv R libraryChainBound c #[]).2 = .ok root := by
  unfold libraryResolveLoads
  split
  · rename_i ls h
    rw [h]
    exact ⟨fun h' => (by cases h'), fun h' => (by cases h')⟩
  · rename_i ls e _ h
    rw [h]
  · rename_i ls r h
    rw [h, if_neg (by simp; omega)]

end TvmLean
