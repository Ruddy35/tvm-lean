import TvmLean.Proofs.Exec.Spec.DictSet
import TvmLean.Proofs.Exec.Spec.DictDel

/-!
# What every value of a dictionary satisfies

An invariant about a dictionary of the data: `Dict.Vals P root n`, every value found under an `n`-bit key
satisfies `P` (a predicate on the value's cell, `Dict.value`: e.g. `Layout.At · [.coins x]`). A set keeps it
if the value stored satisfies `P` (`Dict.Vals.setRes`, `Dict.Vals.setSetRes`), a delete always
(`Dict.Vals.delRes`), and the value a lookup finds satisfies `P` (`Dict.Vals.get`). With `Dict.WF`
(TvmLean/Proofs/Exec/Dict/Map.lean), which they need: facts `check_dict_facts` adds as a run goes.
-/

namespace TvmLean

/-- Every value of the dictionary `root` under an `n`-bit key satisfies `P`. -/
def Dict.Vals (P : Cell → Prop) (root : Option Cell) (n : Nat) : Prop :=
  ∀ key : BitString, key.size = n → ∀ v, Dict.value root key = some v → P v

/-- The empty dictionary has no value. -/
theorem Dict.Vals.empty (P : Cell → Prop) (n : Nat) : Dict.Vals P none n := by
  intro key _ v h; cases h

/-- The value a lookup finds. -/
theorem Dict.Vals.get {P : Cell → Prop} {root : Option Cell} {n : Nat} (h : Dict.Vals P root n)
    {key : BitString} (hk : key.size = n) {v : Cell} (hv : Dict.value root key = some v) : P v := h key hk v hv

/-- A set (`DICT*SET`, `ADD`, `REPLACE`) of a value that satisfies `P`. -/
theorem Dict.Vals.setRes {P : Cell → Prop} {root root' : Option Cell} {key : BitString} {vb : Builder}
    {mode : DictSetMode} {ok : Bool} {created : Nat} {rest : List Cell} {n : Nat}
    (h0 : Dict.Vals P root n) (hwf : Dict.WF root n) (hk : key.size = n) (hv : P vb.finalize)
    (h : Dict.setRes root key vb mode = .ok (root', ok, created, rest)) : Dict.Vals P root' n := by
  subst hk
  cases ok with
  | false => rw [Dict.setRes_unchanged h]; exact h0
  | true =>
    intro key' hk' v hv'
    rw [Dict.value_setRes hwf h key' hk'] at hv'
    split at hv'
    · cases hv'; exact hv
    · exact h0 key' hk' v hv'

/-- A set in mode `.set`. -/
theorem Dict.Vals.setSetRes {P : Cell → Prop} {root : Option Cell} {key : BitString} {vb : Builder} {c : Cell}
    {created : Nat} {rest : List Cell} {n : Nat} (h0 : Dict.Vals P root n) (hwf : Dict.WF root n)
    (hk : key.size = n) (hv : P vb.finalize) (h : Dict.setSetRes root key vb = .ok (c, created, rest)) :
    Dict.Vals P (some c) n := by
  subst hk
  intro key' hk' v hv'
  rw [Dict.value_setSet hwf h key' hk'] at hv'
  split at hv'
  · cases hv'; exact hv
  · exact h0 key' hk' v hv'

/-- A delete. -/
theorem Dict.Vals.delRes {P : Cell → Prop} {root root' : Option Cell} {key : BitString} {found : Bool}
    {created : Nat} {rest : List Cell} {n : Nat} (h0 : Dict.Vals P root n) (hwf : Dict.WF root n)
    (hk : key.size = n) (h : Dict.delRes root key = .ok (found, root', created, rest)) : Dict.Vals P root' n := by
  subst hk
  intro key' hk' v hv'
  rw [(Dict.value_delRes hwf h).2 key' hk'] at hv'
  split at hv'
  · cases hv'
  · exact h0 key' hk' v hv'

/-- A delete with the value found (`DICT*REMMIN`, `DICT*DELGET`). -/
theorem Dict.Vals.deleteWithLoads {P : Cell → Prop} {root root' : Option Cell} {key : BitString}
    {old : Option Slice} {created : Nat} {loaded : Array Cell} {n : Nat} (h0 : Dict.Vals P root n)
    (hwf : Dict.WF root n) (hk : key.size = n)
    (h : dictDeleteWithLoads root key = .ok (old, root', created, loaded)) : Dict.Vals P root' n := by
  subst hk
  intro key' hk' v hv'
  rw [(Dict.value_deleteAny hwf h).2 key' hk'] at hv'
  split at hv'
  · cases hv'
  · exact h0 key' hk' v hv'

/-- Such a delete keeps the dictionary well-formed. -/
theorem Dict.WF.deleteWithLoads {root root' : Option Cell} {key : BitString} {old : Option Slice} {created : Nat}
    {loaded : Array Cell} {n : Nat} (hwf : Dict.WF root n) (hk : key.size = n)
    (h : dictDeleteWithLoads root key = .ok (old, root', created, loaded)) : Dict.WF root' n := by
  subst hk; exact Dict.WF.delete hwf h

/-- **The value of a dictionary read by its layout**: the slice a lookup gives is somewhere in a cell; if the
bits it has left are `b`, not empty, the cell's bits are some bits before it, then `b`. -/
theorem Slice.view_bits {v : Slice} {b : BitString} (h : v.toCellRemaining.bits = b) (hb : 0 < b.size) :
    ∃ A : BitString, v.cell.bits = A ++ b ∧ A.size = v.bitPos := by
  have h' : v.cell.bits.extract v.bitPos v.cell.bits.size = b := h
  have hs : v.bitPos < v.cell.bits.size := by
    have := congrArg Array.size h'
    simp only [Array.size_extract, Nat.min_self] at this
    omega
  refine ⟨v.cell.bits.extract 0 v.bitPos, ?_, by simp; omega⟩
  rw [← h', Array.extract_append_extract]
  simp [Nat.max_eq_right (Nat.le_of_lt hs)]

/-- Its references, if it has some left. -/
theorem Slice.view_refs {v : Slice} {r : Array Cell} (h : v.toCellRemaining.refs = r) (hr : 0 < r.size) :
    ∃ B : Array Cell, v.cell.refs = B ++ r ∧ B.size = v.refPos := by
  have h' : v.cell.refs.extract v.refPos v.cell.refs.size = r := h
  have hs : v.refPos < v.cell.refs.size := by
    have := congrArg Array.size h'
    simp only [Array.size_extract, Nat.min_self] at this
    omega
  refine ⟨v.cell.refs.extract 0 v.refPos, ?_, by simp; omega⟩
  rw [← h', Array.extract_append_extract]
  simp [Nat.max_eq_right (Nat.le_of_lt hs)]

end TvmLean
