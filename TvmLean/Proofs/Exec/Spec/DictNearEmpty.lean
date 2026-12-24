import TvmLean.Proofs.Exec.Spec.Dict
import TvmLean.Proofs.Exec.FramedDictNear
import TvmLean.Proofs.Exec.FramedDictMinMax

/-!
# Specifications: `DICT{,I,U}GET{NEXT,PREV}{,EQ}`, `DICT{,I,U}{,REM}{MIN,MAX}{,REF}` on the empty dictionary

A walk over a dictionary of the data starts from null where the data have none: nothing is found (`0`), whatever the key (C++
`exec_dict_getnear`: a slice of too few bits is cell_und before the search). As `dictGetInt_empty`
(TvmLean/Proofs/Exec/Spec/Dict.lean). The conditions on the instruction are closed: decided as Booleans.
-/

namespace TvmLean.Spec

theorem dictNearestWithCells_none (hint : BitString) (a b c : Bool) (r : Cell → Except Excno Cell) :
    dictNearestWithCells none hint a b c r = .ok (none, #[]) := by
  unfold dictNearestWithCells
  rfl

theorem dictMinMaxWithCells_none (n : Nat) (a b : Bool) (r : Cell → Except Excno Cell) :
    dictMinMaxWithCells none n a b r = .ok (none, #[]) := by
  unfold dictMinMaxWithCells
  rfl

set_option maxHeartbeats 4000000 in
/-- `DICT{I,U}GET{NEXT,PREV}{,EQ}` on the empty dictionary: not found (`0`). -/
@[vm_spec] theorem dictGetNearInt_empty (st : VmState) (s : Stack) (idx : Int) (n : Int) (args4 : Nat)
    (hs : st.stack = ((s.push (.int (.num idx))).push .null).push (.int (.num n)))
    (ha : decide (args4 &&& 8 = 8) = true) (hn : decide (0 ≤ n ∧ n ≤ if args4 &&& 4 = 4 then 256 else 257) = true) :
    ExceptT.run (execInstr (.dictGetNear args4)) st = (.ok (), { st with stack := s.push (.int (.num 0)) }) := by
  have ha := of_decide_eq_true ha
  have hn := of_decide_eq_true hn
  rw [DictTail.nearHandler_eq]
  unfold DictTail.near
  have hn1 : ¬ n < 0 := by omega
  by_cases hu : args4 &&& 4 = 4
  · rw [if_pos hu] at hn
    have hn' : ¬ n.toNat > 256 := by omega
    cases hk : dictKeyBits? idx n.toNat true <;>
      (vm_simp [hs, ha, hu, hk, hn1, hn', VM.popMaybeCell, dictNearestWithCells_none, dictMinMaxWithCells_none, VM.forIn_registerCellLoad]
       try simp only [Bool.and_true, hk]
       first | rfl | (split <;> rfl))
  · rw [if_neg hu] at hn
    have hn' : ¬ n.toNat > 257 := by omega
    cases hk : dictKeyBits? idx n.toNat false <;>
      (vm_simp [hs, ha, hu, hk, hn1, hn', VM.popMaybeCell, dictNearestWithCells_none, dictMinMaxWithCells_none, VM.forIn_registerCellLoad]
       try simp only [Bool.and_false, hk]
       first | rfl | (split <;> rfl))

set_option maxHeartbeats 4000000 in
/-- `DICTGET{NEXT,PREV}{,EQ}` on the empty dictionary: not found (`0`), or cell_und for a key too short. -/
@[vm_spec] theorem dictGetNearSlice_empty (st : VmState) (s : Stack) (k : Slice) (n : Int) (args4 : Nat)
    (hs : st.stack = ((s.push (.slice k)).push .null).push (.int (.num n)))
    (ha : decide (¬ args4 &&& 8 = 8) = true) (hn : 0 ≤ n ∧ n ≤ 1023) :
    ExceptT.run (execInstr (.dictGetNear args4)) st =
      if k.haveBits n.toNat = true then (.ok (), { st with stack := s.push (.int (.num 0)) })
      else (.error .cellUnd, { st with stack := s }) := by
  have ha := of_decide_eq_true ha
  rw [DictTail.nearHandler_eq]
  unfold DictTail.near
  have hn1 : ¬ n < 0 := by omega
  have hn' : ¬ n.toNat > 1023 := by omega
  by_cases hk : k.haveBits n.toNat = true
  · rw [if_pos hk]
    vm_simp [hs, ha, hk, hn1, hn', VM.popMaybeCell, dictNearestWithCells_none, VM.forIn_registerCellLoad]
    try rfl
  · rw [if_neg hk]
    vm_simp [hs, ha, hk, hn1, hn', VM.popMaybeCell]
    try rfl

theorem minMaxTail_empty (st : VmState) (n : Nat) (fetchMax invertFirst remove byRef intKey : Bool) :
    ExceptT.run (DictTail.minMaxTail none n fetchMax invertFirst remove byRef intKey) st =
      (.ok (), { st with stack := if remove then (st.stack.push .null).push (.int (.num 0)) else st.stack.push (.int (.num 0)) }) := by
  cases remove <;> rfl

set_option maxHeartbeats 4000000 in
/-- `DICT{,I,U}{,REM}{MIN,MAX}{,REF}` on the empty dictionary: not found (`0`), with `REM` over the empty dictionary. -/
@[vm_spec] theorem dictGetMinMax_empty (st : VmState) (s : Stack) (n : Int) (args5 : Nat)
    (hs : st.stack = (s.push .null).push (.int (.num n)))
    (hn : decide (0 ≤ n ∧ n ≤ (if args5 &&& 4 = 4 then (if args5 &&& 2 = 2 then 256 else 257) else 1023)) = true) :
    ExceptT.run (execInstr (.dictGetMinMax args5)) st =
      (.ok (), { st with stack := if decide (args5 &&& 16 = 16) then (s.push .null).push (.int (.num 0)) else s.push (.int (.num 0)) }) := by
  have hn := of_decide_eq_true hn
  have h : ExceptT.run (execInstr (.dictGetMinMax args5)) st =
      ExceptT.run (DictTail.minMaxTail none n.toNat (decide ((args5 &&& 8) = 8)) (!decide ((args5 &&& 2) = 2))
        (decide ((args5 &&& 16) = 16)) (decide ((args5 &&& 1) = 1)) (decide ((args5 &&& 4) = 4))) { st with stack := s } := by
    rw [DictTail.minMaxHandler_eq]
    unfold DictTail.minMax
    have h2 : ¬ st.stack.size < 2 := by rw [hs]; simp
    have hn1 : ¬ n < 0 := by omega
    by_cases h4 : (args5 &&& 4) = 4 <;> by_cases h5 : (args5 &&& 2) = 2 <;> simp only [h4, h5, if_true, if_false] at hn ⊢ <;>
      (have hn' : ¬ n.toNat > _ := Nat.not_lt.mpr (Int.toNat_le.mpr hn.2)
       vm_simp [hs, hn1, hn', VM.popNatUpTo, VM.popMaybeCell, VM.checkUnderflow])
  rw [h, minMaxTail_empty]

end TvmLean.Spec
