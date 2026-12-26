import TvmLean.Proofs.Exec.Spec.Dict
import TvmLean.Proofs.Exec.Spec.TypeErrors

/-!
# Specifications: `DICT{,I,U}GET{REF}` on the empty dictionary

A map of the data is empty or a cell, and a run splits on it (`LDDICT`): the lookup in the empty one ends at once, whatever
the key, not found or cell_und for a key too short (C++ `exec_dict_get`: the key is taken from the slice before the
lookup). `dictGetInt_empty` (TvmLean/Proofs/Exec/Spec/Dict.lean) is the same for an integer key.
-/

namespace TvmLean.Spec

set_option maxHeartbeats 4000000 in
@[vm_spec] theorem dictGetSlice_empty (st : VmState) (s : Stack) (k : Slice) (n : Int) (u r : Bool)
    (hs : st.stack = ((s.push (.slice k)).push .null).push (.int (.num n)))
    (hn : 0 ≤ n ∧ n ≤ 1023) :
    ExceptT.run (execInstr (.dictGet false u r)) st =
      if k.haveBits n.toNat = true then (.ok (), { st with stack := s.push (.int (.num 0)) })
      else (.error .cellUnd, { st with stack := s }) := by
  have hn1 : ¬ n < 0 := by omega
  have hn' : ¬ n.toNat > 1023 := by omega
  by_cases hk : k.haveBits n.toNat = true
  · rw [if_pos hk]
    vm_simp [hs, hk, hn1, hn', VM.popMaybeCell, dictLookupWithCells_none, VM.forIn_registerCellLoad]
    try rfl
  · rw [if_neg hk]
    vm_simp [hs, hk, hn1, hn', VM.popMaybeCell]

set_option maxHeartbeats 4000000 in
/-- `DICT{I,U}GETREF` on the empty dictionary: not found (`0`), as `dictGetInt_empty`. -/
@[vm_spec] theorem dictGetIntRef_empty (st : VmState) (s : Stack) (idx : Int) (n : Int) (unsigned : Bool)
    (hs : st.stack = ((s.push (.int (.num idx))).push .null).push (.int (.num n)))
    (hn : 0 ≤ n ∧ n ≤ 1023) :
    ExceptT.run (execInstr (.dictGet true unsigned true)) st =
      (.ok (), { st with stack := s.push (.int (.num 0)) }) := by
  have hn1 : ¬ n < 0 := by omega
  have hn' : ¬ n.toNat > 1023 := by omega
  cases hk : dictKeyBits? idx n.toNat unsigned <;>
    (vm_simp [hs, hk, hn1, hn', VM.popMaybeCell, dictLookupWithCells_none, VM.forIn_registerCellLoad]
     try rfl)

end TvmLean.Spec
