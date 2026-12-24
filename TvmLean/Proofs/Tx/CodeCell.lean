import TvmLean.Proofs.Tx.Shape

/-!
# A code kept in a library

The code of an account may be a library cell: the exotic cell `0x02` with the representation hash of the code proper,
which the masterchain's public libraries (or, before version 15, the account's own or the message's) have.
`VmState::convert_code_cell` (crypto/vm/vm.cpp:84, `Tx.convertCodeCell`) loads it from version 9 on, free of gas; where it
does not load, the VM starts in a cell with one reference to it, whose implicit `JMPREF` fails (cell_und) and nothing is
committed. Before version 9 the VM always starts in that cell, the `JMPREF` loads the code with gas, and `c3` stays the cell:
those versions are left out (`keptInLibrary`).

* `libraryCell C`: the library cell of `C`; `libraryCell_resolves`: with collections that satisfy `LibHolds C` it loads as
  `C`, or not at all;
* `RunsCode Lib L C`: the code cell `L` of an account runs `C`: `L` is `C`, an ordinary cell, or its library cell. The
  obligations of the inductions over transactions, on the runs of `L`, come from the runs of `C`
  (`RunsCode.start`, TvmLean/Proofs/Check/CodeCell.lean).
-/

namespace TvmLean.Tx

/-- **The library cell of the code `C`**: the exotic cell `0x02` with the representation hash of `C`, which an account
whose code is kept in a library stores as its code. -/
def libraryCell (C : Cell) : Cell :=
  { bits := natToBits 2 8 ++ bytesToBits C.hashBytes, refs := #[], special := true, levelMask := 0 }

theorem found_mem {h : BitString} {gv : Nat} : ∀ (libs : List Cell) (ls : Array LibraryLoadStep) (o : Option Cell) (root : Cell),
    (libs.foldl (fun (x : Array LibraryLoadStep × Option Cell) lib =>
      match x with
      | (ls, found) =>
        match found with
        | some _ => (ls, found)
        | none => (if gv < 4 then ls ++ (dictLookupVisitedCells (some lib) h).map .cell else ls, lookupLibraryIn? h lib))
      (ls, o)).2 = some root → o = some root ∨ ∃ lib ∈ libs, lookupLibraryIn? h lib = some root := by
  intro libs
  induction libs with
  | nil => intro ls o root hr; exact Or.inl hr
  | cons lib libs ih =>
    intro ls o root hr
    rw [List.foldl_cons] at hr
    cases o with
    | some x =>
      rcases ih _ _ _ hr with h1 | ⟨l, hl, h1⟩
      · exact Or.inl h1
      · exact Or.inr ⟨l, List.mem_cons_of_mem _ hl, h1⟩
    | none =>
      rcases ih _ _ _ hr with h1 | ⟨l, hl, h1⟩
      · exact Or.inr ⟨lib, List.mem_cons_self, h1⟩
      · exact Or.inr ⟨l, List.mem_cons_of_mem _ hl, h1⟩

/-- **What the library cell of `C` loads as** with collections of which `LibHolds` holds: `C`, or nothing. -/
theorem libraryCell_resolves {C : Cell} (hC : C.special = false) {libs : Array Cell} (hl : ∀ l ∈ libs, LibHolds C l)
    {gv : Nat} {R : Array BitString} {root : Cell}
    (h : (libraryResolveLoads libs gv (libraryCell C) R).2 = .ok root) : root = C := by
  have hsize : (bytesToBits C.hashBytes).size = 256 := by
    rw [bytesToBits_size, Cell.hashBytes_size]
  have h8 : (natToBits 2 8).size = 8 := by simp only [natToBits, Array.size_ofFn]
  have hbits : (libraryCell C).bits = natToBits 2 8 ++ bytesToBits C.hashBytes := rfl
  have he : (libraryCell C).bits.extract 8 (8 + 256) = bytesToBits C.hashBytes := by
    rw [hbits, Array.extract_append, h8]
    rw [show (natToBits 2 8).extract 8 (8 + 256) = #[] by decide, Nat.sub_self,
      show 8 + 256 - 8 = (bytesToBits C.hashBytes).size by rw [hsize], Array.extract_size, Array.empty_append]
  have h0 : ((libraryCell C).bits.extract 0 8) = natToBits 2 8 := by
    rw [hbits, Array.extract_append, h8, show (natToBits 2 8).extract 0 8 = natToBits 2 8 by decide,
      show (bytesToBits C.hashBytes).extract (0 - 8) (8 - 8) = #[] by simp, Array.append_empty]
  unfold libraryResolveLoads at h
  rw [show libraryChainBound = 1022 + 1 + 1 from rfl, libraryResolveLoadsAux] at h
  have hs : (libraryCell C).special = true := rfl
  have hc : ((libraryCell C).bits.size != 8 + 256 || bitsToNat ((libraryCell C).bits.extract 0 8) != 2) = false := by
    rw [h0, hbits, Array.size_append, h8, hsize]
    decide
  rw [hs, hc] at h
  simp only [Bool.not_true, Bool.false_eq_true, if_false, he] at h
  split at h
  · cases h
  · rw [← Array.foldl_toList] at h
    generalize hf : List.foldl _ _ _ = x at h
    obtain ⟨ls, found⟩ := x
    cases found with
    | none => cases h
    | some r =>
      have hmem := found_mem libs.toList _ none r (congrArg Prod.snd hf)
      rcases hmem with hn | ⟨lib, hlib, hr⟩
      · cases hn
      · obtain rfl : r = C := hl lib (by simpa using hlib) r hr
        dsimp only at h
        split at h
        · unfold Cell.rejectSpecial at h
          rw [hC] at h
          cases h
          rfl
        · rw [libraryResolveLoadsAux, hC] at h
          cases h
          rfl

/-- Whatever libraries a step refuses (`max_library_loads`), from version 5 on a cell loads as it does when none is
refused, or not at all. -/
theorem resolves_of_refused {libs : Array Cell} {gv : Nat} (hv : 5 ≤ gv) {c root : Cell} {R : Array BitString}
    (h : (libraryResolveLoads libs gv c R).2 = .ok root) : (libraryResolveLoads libs gv c).2 = .ok root := by
  unfold libraryResolveLoads at h ⊢
  rw [show libraryChainBound = 1023 + 1 from rfl, libraryResolveLoadsAux] at h ⊢
  split
  · rename_i hs; rw [if_pos hs] at h; exact h
  · rename_i hs
    rw [if_neg hs] at h
    split
    · rename_i hb; rw [if_pos hb] at h; exact h
    · rename_i hb
      rw [if_neg hb] at h
      dsimp only at h ⊢
      rw [if_neg (by simp)]
      split at h
      · cases h
      · revert h
        generalize Array.foldl _ _ _ = x
        obtain ⟨ls, found⟩ := x
        cases found with
        | none => exact id
        | some r => dsimp only; exact id

/-- The code cell `L` of an account runs the ordinary code `C`, in transactions that satisfy `Lib`: it is `C`, or the
library cell of `C` and `Lib` says what `keptInLibrary C` does. -/
def RunsCode (Lib : LibCond) (L C : Cell) : Prop :=
  C.special = false ∧ (L = C ∨ (L = libraryCell C ∧ (∀ l, Lib.lib l → LibHolds C l) ∧ ∀ v, Lib.ver v → 9 ≤ v))

/-- An ordinary code runs itself, whatever the libraries. -/
theorem RunsCode.self {Lib : LibCond} {C : Cell} (h : C.special = false) : RunsCode Lib C C := ⟨h, Or.inl rfl⟩

/-- A code kept in a library, with the assumption `keptInLibrary`. -/
theorem RunsCode.library {C L : Cell} (h : C.special = false) (hL : L = libraryCell C) : RunsCode (keptInLibrary C) L C :=
  ⟨h, Or.inr ⟨hL, fun _ h => h, fun _ h => h⟩⟩

end TvmLean.Tx
