import TvmLean.Proofs.Exec.FramedDictOptRef
import TvmLean.Proofs.Exec.Spec.DictDel
import TvmLean.Proofs.Exec.Spec.DictSetGet
import TvmLean.Proofs.Exec.Spec.DictDelGet

/-!
# The exceptions of an update of a dictionary

A set on a dictionary the run knows nothing of fails with an exception the run does not know. C++ `dict_set`
(crypto/vm/dict.cpp) fails with three: `dict_err` (a node that is no node), `cell_und` (a cell that cannot be loaded, a label
cut short) and `cell_ov` (a node too large for the new value). `Dict.setRes_exceptions` says so of the model's
(`Dict.setRes`), by the parts it is made of, as `dictSetGenAuxWithCells_real` (FramedDictSet.lean) says that the number is 2
or more. That the number is 2 or more, so that the exception ends the run (`excQuit`), is said of every update the
specifications name: `Dict.setRes_real`, `Dict.setSetRes_real`, `Dict.setGetRes_real`, `Dict.delRes_real`,
`Dict.delGetRes_real`.
-/

namespace TvmLean

open TvmLean.Framed

/-- Every exception of `r` satisfies `P`. -/
def ErrIn (P : Excno → Prop) {α : Type} (r : Except Excno α) : Prop := ∀ e, r = .error e → P e

namespace ErrIn

variable {P : Excno → Prop} {α β : Type}

theorem ok (a : α) : ErrIn P (.ok a : Except Excno α) := by intro e h; cases h

theorem pure (a : α) : ErrIn P (Pure.pure a : Except Excno α) := by intro e h; cases h

theorem throw {e : Excno} (he : P e) : ErrIn P (MonadExcept.throw e : Except Excno α) := by intro e' h; cases h; exact he

theorem bind {x : Except Excno α} {f : α → Except Excno β} (hx : ErrIn P x) (hf : ∀ a, ErrIn P (f a)) : ErrIn P (x >>= f) := by
  intro e h
  cases x with
  | error e' => cases h; exact hx _ rfl
  | ok a => exact hf a e h

theorem ite {c : Prop} [Decidable c] {x y : Except Excno α} (hx : ErrIn P x) (hy : ErrIn P y) : ErrIn P (if c then x else y) := by
  split
  · exact hx
  · exact hy

theorem dite {c : Prop} [Decidable c] {x : c → Except Excno α} {y : ¬c → Except Excno α} (hx : ∀ h, ErrIn P (x h))
    (hy : ∀ h, ErrIn P (y h)) : ErrIn P (if h : c then x h else y h) := by
  split
  · exact hx _
  · exact hy _

end ErrIn

/-- The exceptions of a set on a dictionary: `cell_ov` (8), `cell_und` (9), `dict_err` (10). -/
def DictSetErr (e : Excno) : Prop := e = .cellOv ∨ e = .cellUnd ∨ e = .dictErr

theorem DictSetErr.real {e : Excno} (h : DictSetErr e) : 2 ≤ e.toInt := by
  rcases h with rfl | rfl | rfl <;> decide

theorem Framed.ErrDict.errIn {α : Type} {r : Except Excno α} (h : ErrDict r) : ErrIn DictSetErr r := fun e he => Or.inr (h e he)

theorem builderStoreBitsChecked_errIn (b : Builder) (bs : BitString) : ErrIn DictSetErr (builderStoreBitsChecked b bs) := by
  unfold builderStoreBitsChecked
  split
  · exact .ok _
  · exact .throw (Or.inl rfl)

theorem builderAppendCellChecked_errIn (b : Builder) (c : Cell) : ErrIn DictSetErr (builderAppendCellChecked b c) := by
  unfold builderAppendCellChecked
  split
  · exact .ok _
  · exact .throw (Or.inl rfl)

theorem builderStoreRefChecked_errIn (b : Builder) (c : Cell) : ErrIn DictSetErr (builderStoreRefChecked b c) := by
  unfold builderStoreRefChecked
  split
  · exact .ok _
  · exact .throw (Or.inl rfl)

theorem builderAppendBuilderChecked_errIn (b v : Builder) : ErrIn DictSetErr (builderAppendBuilderChecked b v) := by
  unfold builderAppendBuilderChecked
  split
  · exact .ok _
  · exact .throw (Or.inl rfl)

set_option maxHeartbeats 4000000 in
/-- **The set of the model fails only with `cell_ov`, `cell_und` or `dict_err`**, if the store of the value does (by
induction on the key's length). -/
theorem dictSetGenAuxWithCells_errIn (r : Cell → Except Excno Cell) (hr : ResolverCellUnd r)
    (storeVal : Builder → Except Excno Builder) (hs : ∀ b, ErrIn DictSetErr (storeVal b)) (mode : DictSetMode) (k : Nat) :
    ∀ (root : Option Cell) (key : BitString), key.size = k →
      ErrIn DictSetErr (dictSetGenAuxWithCells root key storeVal mode r) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro root key hk
    unfold dictSetGenAuxWithCells
    repeat' (first
      | exact ErrIn.ok _ | exact ErrIn.pure _
      | exact ErrIn.throw (Or.inl rfl) | exact ErrIn.throw (Or.inr (Or.inl rfl)) | exact ErrIn.throw (Or.inr (Or.inr rfl))
      | exact hs _
      | exact (parseDictLabel_err _ _ r hr).errIn
      | exact (dictValidateNodeExtLe_err _ _).errIn
      | exact builderStoreBitsChecked_errIn _ _ | exact builderAppendCellChecked_errIn _ _
      | exact builderStoreRefChecked_errIn _ _
      | exact ih _ (by simp only [Array.size_extract]; omega) _ _ rfl
      | (refine ErrIn.bind ?_ (fun _ => ?_)) | (refine ErrIn.dite (fun _ => ?_) (fun _ => ?_))
      | (refine ErrIn.ite ?_ ?_) | split | (dsimp only))

theorem resolverCellUnd_rejectSpecial : ResolverCellUnd Cell.rejectSpecial := by
  intro c e h
  unfold Cell.rejectSpecial at h
  split at h <;> cases h
  exact Or.inl rfl

/-- **A set on any dictionary fails only with the exceptions of C++ `dict_set`.** -/
theorem Dict.setRes_exceptions {root : Option Cell} {key : BitString} {vb : Builder} {mode : DictSetMode} {e : Excno}
    (h : Dict.setRes root key vb mode = .error e) : DictSetErr e := by
  unfold Dict.setRes at h
  split at h
  · cases h
  · rename_i e' h'
    cases h
    unfold Dict.setResRaw at h'
    exact dictSetGenAuxWithCells_errIn _ resolverCellUnd_rejectSpecial _ (fun b => builderAppendBuilderChecked_errIn b vb) mode _
      root key rfl _ h'

theorem Dict.setRes_real {root : Option Cell} {key : BitString} {vb : Builder} {mode : DictSetMode} {e : Excno}
    (h : Dict.setRes root key vb mode = .error e) : 2 ≤ e.toInt := (Dict.setRes_exceptions h).real

/-- `DICTSET` (mode `.set`), as `Dict.setRes_real`. -/
theorem Dict.setSetRes_real {root : Option Cell} {key : BitString} {vb : Builder} {e : Excno}
    (h : Dict.setSetRes root key vb = .error e) : 2 ≤ e.toInt := by
  unfold Dict.setSetRes at h
  split at h
  · cases h
  · cases h; decide
  · rename_i e' h'
    cases h
    unfold Dict.setResRaw at h'
    exact (dictSetGenAuxWithCells_errIn _ resolverCellUnd_rejectSpecial _ (fun b => builderAppendBuilderChecked_errIn b vb) .set _
      root key rfl _ h').real

/-- A delete, as `Dict.setRes_real`. -/
theorem Dict.delRes_real {root : Option Cell} {key : BitString} {e : Excno} {l : List Cell}
    (h : Dict.delRes root key = .error (e, l)) : 2 ≤ e.toInt := by
  unfold Dict.delRes at h
  split at h
  · cases h
  · rename_i e' l' h'
    cases h
    exact dictDeleteWithLoads_err _ _ _ resolverCellUnd_rejectSpecial _ _ h'

/-- A delete that gives the old value too, as `Dict.setRes_real`. -/
theorem Dict.delGetRes_real {root : Option Cell} {key : BitString} {e : Excno} {l : List Cell}
    (h : Dict.delGetRes root key = .error (e, l)) : 2 ≤ e.toInt := by
  unfold Dict.delGetRes at h
  split at h
  · cases h
  · rename_i e' l' h'
    cases h
    exact dictDeleteWithLoads_err _ _ _ resolverCellUnd_rejectSpecial _ _ h'

/-- A set that gives the old value too, as `Dict.setRes_real`. -/
theorem Dict.setGetRes_real {root : Option Cell} {key : BitString} {vb : Builder} {mode : DictSetMode} {e : Excno}
    (h : Dict.setGetRes root key vb mode = .error e) : 2 ≤ e.toInt := by
  unfold Dict.setGetRes at h
  split at h
  · cases h
  · rename_i e' h'
    cases h
    exact dictLookupSetGenAuxWithCells_real _ resolverCellUnd_rejectSpecial _ (fun b => builderAppendBuilderChecked_real b vb) mode _
      root key rfl _ h'

end TvmLean
