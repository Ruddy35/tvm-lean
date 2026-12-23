import TvmLean.Proofs.Exec.Spec.DictDelGet

/-!
# The exceptions of a set and of a delete on a well-formed dictionary

Both fail with a cell overflow (`Excno.cellOv`, 8) only: the value that does not fit in the cell of its leaf, or, at
a delete, the surviving child of a fork that does not fit in the edge it is merged into. No node on their way is
ill-formed (cell underflow, a dictionary error), and a set below a fork leaves a root there.
(`Dict.setRes_codes`, `Dict.setSetRes_codes`, `Dict.delRes_codes`.)
-/

namespace TvmLean

namespace DictMap

/-- `r` fails with a cell overflow only. -/
def OnlyOv {α : Type} (r : Except Excno α) : Prop := ∀ e, r = .error e → e = .cellOv

theorem OnlyOv.ok {α : Type} (a : α) : OnlyOv (.ok a : Except Excno α) := by
  intro e h; cases h

theorem OnlyOv.pure {α : Type} (a : α) : OnlyOv (Pure.pure a : Except Excno α) := by
  intro e h; cases h

theorem OnlyOv.bind {α β : Type} {x : Except Excno α} {f : α → Except Excno β} (hx : OnlyOv x)
    (hf : ∀ a, x = .ok a → OnlyOv (f a)) : OnlyOv (x >>= f) := by
  intro e h
  cases x with
  | error e' => cases h; exact hx _ rfl
  | ok a => exact hf a rfl e h

theorem onlyOv_storeBits (b : Builder) (bs : BitString) : OnlyOv (builderStoreBitsChecked b bs) := by
  intro e h
  unfold builderStoreBitsChecked at h
  split at h
  · cases h
  · cases h; rfl

theorem onlyOv_storeRef (b : Builder) (c : Cell) : OnlyOv (builderStoreRefChecked b c) := by
  intro e h
  unfold builderStoreRefChecked at h
  split at h
  · cases h
  · cases h; rfl

theorem onlyOv_appendCell (b : Builder) (c : Cell) : OnlyOv (builderAppendCellChecked b c) := by
  intro e h
  unfold builderAppendCellChecked at h
  split at h
  · cases h
  · cases h; rfl

/-- The node of a label that a lookup accepts is accepted by the writes. -/
theorem validateLe_ok {lbl : DictLabel} {n : Nat}
    (h : n - lbl.len > 0 → lbl.remainder.bitsRemaining = lbl.storedBits ∧ lbl.remainder.refsRemaining = 2) :
    dictValidateNodeExtLe lbl n = .ok ⟨n - lbl.len, Nat.sub_le n lbl.len⟩ := by
  unfold dictValidateNodeExtLe
  by_cases h0 : n - lbl.len > 0
  · obtain ⟨h1, h2⟩ := h h0
    simp [h0, h1, h2, bind, Except.bind, Pure.pure, Except.pure]
  · simp [h0, bind, Except.bind, Pure.pure, Except.pure]

/-- **A set on a well-formed dictionary fails with a cell overflow only**, if the value it stores does. -/
theorem set_codes {sv : Builder → Except Excno Builder} (hs : ∀ b, OnlyOv (sv b)) (mode : DictSetMode) :
    ∀ (n : Nat) (root : Option Cell) (key : BitString), key.size = n → Dict.WF root n →
      OnlyOv (dictSetGenAuxWithCells root key sv mode) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro root key hk hwf
  subst hk
  rw [dictSetGenAuxWithCells.eq_def]
  cases root with
  | none =>
    dsimp only
    repeat' (first
      | exact OnlyOv.pure _ | exact onlyOv_storeBits _ _ | exact hs _ | (refine OnlyOv.bind ?_ fun _ _ => ?_) | split)
  | some c =>
    obtain ⟨lbl, hp, hval⟩ := WF_parse hwf
    have hrec : ∀ b : Bool, 0 < key.size - lbl.len →
        OnlyOv (dictSetGenAuxWithCells (some lbl.remainder.cell.refs[if b then 1 else 0]!)
          (key.extract (lbl.len + 1) key.size) sv mode) := fun b h =>
      ih _ (by omega) _ _ (by simp; omega) (WF_child hwf hp h b)
    have h1 : 0 < key.size - lbl.len → _ := hrec true
    have h0 : 0 < key.size - lbl.len → _ := hrec false
    simp only [if_true, if_false, Bool.false_eq_true] at h1 h0
    dsimp only
    refine OnlyOv.bind (hp ▸ OnlyOv.ok _) fun lbl' hl => ?_
    rw [hp] at hl
    cases hl
    refine OnlyOv.bind (validateLe_ok hval ▸ OnlyOv.ok _) fun v hv => ?_
    rw [validateLe_ok hval] at hv
    cases hv
    dsimp only
    repeat' (first
      | exact OnlyOv.pure _ | exact onlyOv_storeBits _ _ | exact onlyOv_storeRef _ _ | exact onlyOv_appendCell _ _
      | exact hs _ | exact h1 (by omega) | exact h0 (by omega)
      | (refine OnlyOv.bind ?_ fun x hx => ?_) | split)
    all_goals
      -- (a set below a fork that changed its dictionary left a root)
      rename_i r hr hok _ hnone
      obtain ⟨r1, ok, created, loaded⟩ := r
      dsimp only at hok hnone
      cases ok with
      | false => exact absurd rfl hok
      | true =>
        obtain ⟨c', hc'⟩ := set_changed_root hr
        rw [hnone] at hc'
        cases hc'

/-- `r` fails with a cell overflow only, whatever it loaded. -/
def OnlyOvL {α : Type} (r : Except (Excno × Array Cell) α) : Prop := ∀ e l, r = .error (e, l) → e = .cellOv

theorem OnlyOvL.pure {α : Type} (a : α) : OnlyOvL (Pure.pure a : Except (Excno × Array Cell) α) := by
  intro e l h; cases h

theorem OnlyOvL.bind {α β : Type} {x : Except (Excno × Array Cell) α} {f : α → Except (Excno × Array Cell) β}
    (hx : OnlyOvL x) (hf : ∀ a, x = .ok a → OnlyOvL (f a)) : OnlyOvL (x >>= f) := by
  intro e l h
  cases x with
  | error e' => cases h; exact hx _ _ rfl
  | ok a => exact hf a rfl e l h

theorem OnlyOv.withLoads {α : Type} {x : Except Excno α} (hx : OnlyOv x) (l : Array Cell) : OnlyOvL (withLoads l x) := by
  intro e l' h
  cases x with
  | ok a => cases h
  | error e' => cases h; exact hx _ rfl

theorem OnlyOvL.underCell {α : Type} {x : Except (Excno × Array Cell) α} (hx : OnlyOvL x) (c : Cell) :
    OnlyOvL (underCell c x) := by
  intro e l' h
  cases x with
  | ok a => cases h
  | error e' => obtain ⟨e', l⟩ := e'; cases h; exact hx _ _ rfl

theorem validate_ok {lbl : DictLabel} {n : Nat}
    (h : n - lbl.len > 0 → lbl.remainder.bitsRemaining = lbl.storedBits ∧ lbl.remainder.refsRemaining = 2) :
    dictValidateNodeExt lbl n = .ok (n - lbl.len) := by
  rw [dictValidateNodeExt_eq, if_neg]
  rintro ⟨h0, h1⟩
  obtain ⟨h2, h3⟩ := h h0
  exact h1.elim (fun h1 => h1 h2) (fun h1 => h1 h3)

/-- **A delete on a well-formed dictionary fails with a cell overflow only.** -/
theorem delete_codes : ∀ (rem : Nat) (cell : Cell) (key : BitString) (pos : Nat), Dict.WF (some cell) rem →
    OnlyOvL (dictDeleteAuxWithLoads cell key pos rem) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | _ rem ih =>
  intro cell key pos hwf
  rw [dictDeleteAuxWithLoads.eq_def]
  obtain ⟨lbl, hp, hval⟩ := WF_parse hwf
  refine OnlyOvL.bind (OnlyOv.withLoads (hp ▸ OnlyOv.ok _) _) fun lbl' hl => ?_
  rw [hp] at hl
  cases hl
  refine OnlyOvL.bind (OnlyOv.withLoads (validateLe_ok hval ▸ OnlyOv.ok _) _) fun v hv => ?_
  rw [validateLe_ok hval] at hv
  cases hv
  dsimp only
  have hrec : ∀ b : Bool, 0 < rem - lbl.len → ∀ p,
      OnlyOvL (dictDeleteAuxWithLoads lbl.remainder.cell.refs[if b then 1 else 0]! key p (rem - lbl.len - 1)) := fun b h p =>
    ih _ (by omega) _ _ _ (WF_child hwf hp h b)
  have hpar : ∀ b : Bool, 0 < rem - lbl.len → OnlyOv (parseDictLabel lbl.remainder.cell.refs[if b then 1 else 0]! (rem - lbl.len - 1)) := by
    intro b h
    obtain ⟨l, h1, _⟩ := WF_parse (WF_child hwf hp h b)
    rw [h1]; exact OnlyOv.ok _
  have hvl : ∀ b : Bool, 0 < rem - lbl.len → ∀ l, parseDictLabel lbl.remainder.cell.refs[if b then 1 else 0]! (rem - lbl.len - 1) = .ok l →
      OnlyOv (dictValidateNodeExt l (rem - lbl.len - 1)) := by
    intro b h l hl
    obtain ⟨l', h1, h2⟩ := WF_parse (WF_child hwf hp h b)
    rw [h1] at hl; cases hl
    rw [validate_ok h2]; exact OnlyOv.ok _
  have r1 := hrec true
  have r0 := hrec false
  have p1 := hpar true
  have p0 := hpar false
  have v1 := hvl true
  have v0 := hvl false
  simp only [if_true, if_false, Bool.false_eq_true] at r1 r0 p1 p0 v1 v0
  split
  · exact OnlyOvL.pure _
  · split
    · exact OnlyOvL.pure _
    · rename_i h0
      have h0 : 0 < rem - lbl.len := Nat.pos_of_ne_zero h0
      cases key[pos + lbl.len]! <;> simp only [if_true, if_false, Bool.false_eq_true, Bool.not_true, Bool.not_false]
      all_goals
        repeat' (first
          | exact OnlyOvL.pure _ | exact OnlyOvL.underCell (r1 h0 _) _ | exact OnlyOvL.underCell (r0 h0 _) _
          | exact OnlyOv.withLoads (p1 h0) _ | exact OnlyOv.withLoads (p0 h0) _
          | exact OnlyOv.withLoads (onlyOv_storeBits _ _) _ | exact OnlyOv.withLoads (onlyOv_appendCell _ _) _
          | (refine OnlyOv.withLoads (v1 h0 _ (withLoads_ok (by assumption))) _)
          | (refine OnlyOv.withLoads (v0 h0 _ (withLoads_ok (by assumption))) _)
          | (refine OnlyOvL.bind ?_ fun x hx => ?_) | split)

theorem onlyOv_storeB (vb b : Builder) : OnlyOv (DictMap.storeB vb b) := by
  intro e h
  unfold DictMap.storeB builderAppendBuilderChecked at h
  split at h
  · cases h
  · cases h; rfl

end DictMap

/-- **A set on a well-formed dictionary fails with a cell overflow only.** -/
theorem Dict.setRes_codes {root : Option Cell} {key : BitString} {vb : Builder} {mode : DictSetMode} {e : Excno}
    (hwf : Dict.WF root key.size) (h : Dict.setRes root key vb mode = .error e) : e = .cellOv := by
  unfold Dict.setRes Dict.setResRaw at h
  split at h
  · cases h
  · rename_i e' h'
    cases h
    exact DictMap.set_codes (DictMap.onlyOv_storeB vb) mode _ root key rfl hwf _ h'

theorem Dict.setSetRes_codes {root : Option Cell} {key : BitString} {vb : Builder} {e : Excno}
    (hwf : Dict.WF root key.size) (h : Dict.setSetRes root key vb = .error e) : e = .cellOv := by
  unfold Dict.setSetRes Dict.setResRaw at h
  split at h
  · cases h
  · rename_i ok cr l h'
    have hok := DictMap.set_set_changed _ root key rfl _ h'
    dsimp only at hok
    subst hok
    obtain ⟨c, hc⟩ := DictMap.set_changed_root h'
    cases hc
  · rename_i e' h'
    cases h
    exact DictMap.set_codes (DictMap.onlyOv_storeB vb) .set _ root key rfl hwf _ h'

/-- **A delete on a well-formed dictionary fails with a cell overflow only.** -/
theorem Dict.delRes_codes {root : Option Cell} {key : BitString} {e : Excno} {l : List Cell}
    (hwf : Dict.WF root key.size) (h : Dict.delRes root key = .error (e, l)) : e = .cellOv := by
  unfold Dict.delRes dictDeleteWithLoads at h
  cases root with
  | none => cases h
  | some c =>
    dsimp only at h
    split at h
    · cases h
    · rename_i e' l' h'
      cases h
      exact DictMap.delete_codes _ c key 0 hwf _ _ h'

end TvmLean
