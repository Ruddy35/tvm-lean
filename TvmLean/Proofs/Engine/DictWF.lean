import TvmLean.Proofs.Exec.FineDict
import TvmLean.Proofs.Exec.Spec.DictDel
import TvmLean.Proofs.Exec.Spec.DictSet

/-!
# The engine: writes to dictionaries keep them well-formed

`DICT{,I,U}DEL` and `DICT{,I,U}{SET,ADD,REPLACE}{,REF,B}` on a stack of the right types whose dictionary is well-formed
(`Dict.WF`): the root they leave is one of a well-formed dictionary.
-/

namespace TvmLean.Engine

open TvmLean Framed

/-- The type of a key. -/
def KeyVal (intKey : Bool) (k : Value) : Prop := match intKey with
  | true => ∃ i : Int, k = .int (.num i)
  | false => ∃ s : Slice, k = .slice s

theorem nat_bounds {m : Nat} (hm : m ≤ 1023) : 0 ≤ (m : Int) ∧ (m : Int) ≤ 1023 := by omega

/-- A delete that ends without an exception ran `Dict.delRun`. -/
theorem del_run {intKey unsigned : Bool} {st y : VmState} {s : Stack} {k : Value} {r : Option Cell} {m : Nat}
    (hs : st.stack = ((s.push k).push (rootValue r)).push (.int (.num m))) (hk : KeyVal intKey k) (hm : m ≤ 1023) (hwf : Dict.WF r m)
    (hrun : ExceptT.run (execInstr (.dictExt (.del intKey unsigned))) st = (.ok (), y)) :
    ∃ key : BitString, key.size = m ∧ ExceptT.run (Dict.delRun r key) { st with stack := s } = (.ok (), y) := by
  have hn := nat_bounds hm
  cases intKey with
  | true =>
    obtain ⟨idx, rfl⟩ := hk
    have e : ExceptT.run (execInstr (.dictExt (.del true unsigned))) st = match dictKeyBits? idx m unsigned with
        | none => (.error .rangeChk, { st with stack := s })
        | some key => ExceptT.run (Dict.delRun r key) { st with stack := s } := by
      cases r with
      | none => exact Spec.dictDelIntEmpty st s idx m unsigned hs hn
      | some c => exact Spec.dictDelInt st s idx c m unsigned hs hn hwf
    rw [e] at hrun
    split at hrun
    · cases hrun
    · rename_i key hkey
      exact ⟨key, dictKeyBits?_size hkey, hrun⟩
  | false =>
    obtain ⟨sl, rfl⟩ := hk
    have e : ExceptT.run (execInstr (.dictExt (.del false unsigned))) st =
        if sl.haveBits m then ExceptT.run (Dict.delRun r (sl.readBits m)) { st with stack := s }
        else (.error .cellUnd, { st with stack := s }) := by
      cases r with
      | none => exact Spec.dictDelSliceEmpty st s sl m unsigned hs hn
      | some c => exact Spec.dictDelSlice st s sl c m unsigned hs hn hwf
    rw [e] at hrun
    split at hrun
    · rename_i h
      exact ⟨_, Slice.readBits_size_of_haveBits h, hrun⟩
    · cases hrun

theorem del_wf {intKey unsigned : Bool} {st y : VmState} {s : Stack} {k : Value} {r : Option Cell} {m : Nat}
    (hs : st.stack = ((s.push k).push (rootValue r)).push (.int (.num m))) (hk : KeyVal intKey k) (hm : m ≤ 1023) (hwf : Dict.WF r m)
    (hrun : ExceptT.run (execInstr (.dictExt (.del intKey unsigned))) st = (.ok (), y)) :
    ∃ (o : Option Cell) (f : Int), y.stack = (s.push (rootValue o)).push (.int (.num f)) ∧ Dict.WF o m := by
  obtain ⟨key, hsz, h⟩ := del_run hs hk hm hwf hrun
  have := (Steps.delRun (root := r) (key := key) { st with stack := s }).2.1 () (by rw [h])
  rw [h] at this
  rcases this with ⟨c, created, rest, hres, e⟩ | ⟨created, rest, hres, e⟩ | ⟨created, rest, hres, e⟩
  · exact ⟨some c, -1, e, Dict.WF.delRes hwf hsz hres⟩
  · exact ⟨none, -1, e, Dict.WF.delRes hwf hsz hres⟩
  · exact ⟨r, 0, e, hwf⟩

/-- The kinds of the values a set takes. -/
inductive SetKind | slice | ref | builder

def SetKind.instr (vk : SetKind) (intKey unsigned : Bool) (mode : DictSetMode) : Instr := match vk with
  | .slice => .dictSet intKey unsigned false mode
  | .ref => .dictSet intKey unsigned true mode
  | .builder => .dictSetB intKey unsigned mode

/-- The type of the value. -/
def SetKind.Val (vk : SetKind) (v : Value) (vb : Builder) : Prop := match vk with
  | .slice => ∃ s : Slice, v = .slice s ∧ vb = DictMap.sliceB s
  | .ref => ∃ c : Cell, v = .cell c ∧ vb = DictMap.refB c
  | .builder => v = .builder vb

/-- A set of a well-formed dictionary that ends without an exception ran `Dict.setRun`. -/
theorem set_run {vk : SetKind} {intKey unsigned : Bool} {mode : DictSetMode} {st y : VmState} {s : Stack} {k v : Value} {vb : Builder}
    {r : Option Cell} {m : Nat} (hs : st.stack = (((s.push v).push k).push (rootValue r)).push (.int (.num m))) (hv : vk.Val v vb)
    (hk : KeyVal intKey k) (hm : m ≤ 1023) (hwf : Dict.WF r m)
    (hrun : ExceptT.run (execInstr (vk.instr intKey unsigned mode)) st = (.ok (), y)) :
    ∃ key : BitString, key.size = m ∧ ExceptT.run (Dict.setRun r key vb mode) { st with stack := s } = (.ok (), y) := by
  have hn := nat_bounds hm
  have hmode : mode = .set ∨ mode ≠ .set := by cases mode <;> first | exact Or.inl rfl | exact Or.inr (by decide)
  cases intKey with
  | true =>
    obtain ⟨idx, rfl⟩ := hk
    have e : ExceptT.run (execInstr (vk.instr true unsigned mode)) st = (.ok (), y) →
        ∃ key, dictKeyBits? idx m unsigned = some key ∧ ExceptT.run (Dict.setRun r key vb mode) { st with stack := s } = (.ok (), y) := by
      intro hrun
      unfold SetKind.instr at hrun
      unfold SetKind.Val at hv
      cases vk <;> cases r <;> rcases hmode with rfl | hmode <;> simp only at hrun hv <;>
        first
        | (obtain ⟨sl, rfl, rfl⟩ := hv
           first
           | rw [Spec.dictSetIntEmpty_set st s sl idx m unsigned hs hn] at hrun
           | rw [Spec.dictSetIntEmpty_flag st s sl idx m unsigned _ hs hn hmode] at hrun
           | rw [Spec.dictSetInt_set st s sl idx _ m unsigned hs hn hwf] at hrun
           | rw [Spec.dictSetInt_flag st s sl idx _ m unsigned _ hs hn hwf hmode] at hrun
           | rw [Spec.dictSetIntRefEmpty_set st s sl idx m unsigned hs hn] at hrun
           | rw [Spec.dictSetIntRefEmpty_flag st s sl idx m unsigned _ hs hn hmode] at hrun
           | rw [Spec.dictSetIntRef_set st s sl idx _ m unsigned hs hn hwf] at hrun
           | rw [Spec.dictSetIntRef_flag st s sl idx _ m unsigned _ hs hn hwf hmode] at hrun)
        | (obtain rfl := hv
           first
           | rw [Spec.dictSetIntBEmpty_set st s vb idx m unsigned hs hn] at hrun
           | rw [Spec.dictSetIntBEmpty_flag st s vb idx m unsigned _ hs hn hmode] at hrun
           | rw [Spec.dictSetIntB_set st s vb idx _ m unsigned hs hn hwf] at hrun
           | rw [Spec.dictSetIntB_flag st s vb idx _ m unsigned _ hs hn hwf hmode] at hrun)
      all_goals
        simp only [Int.toNat_natCast] at hrun
        split at hrun
        · cases hrun
        · rename_i key hkey
          exact ⟨key, hkey, by first | exact hrun | (rw [Dict.setRun_set]; exact hrun)⟩
    obtain ⟨key, hkey, h⟩ := e hrun
    exact ⟨key, dictKeyBits?_size hkey, h⟩
  | false =>
    obtain ⟨sk, rfl⟩ := hk
    have e : ExceptT.run (execInstr (vk.instr false unsigned mode)) st = (.ok (), y) →
        sk.haveBits m = true ∧ ExceptT.run (Dict.setRun r (sk.readBits m) vb mode) { st with stack := s } = (.ok (), y) := by
      intro hrun
      unfold SetKind.instr at hrun
      unfold SetKind.Val at hv
      cases vk <;> cases r <;> rcases hmode with rfl | hmode <;> simp only at hrun hv <;>
        first
        | (obtain ⟨sl, rfl, rfl⟩ := hv
           first
           | rw [Spec.dictSetSliceEmpty_set st s sl sk m unsigned hs hn] at hrun
           | rw [Spec.dictSetSliceEmpty_flag st s sl sk m unsigned _ hs hn hmode] at hrun
           | rw [Spec.dictSetSlice_set st s sl sk _ m unsigned hs hn hwf] at hrun
           | rw [Spec.dictSetSlice_flag st s sl sk _ m unsigned _ hs hn hwf hmode] at hrun
           | rw [Spec.dictSetSliceRefEmpty_set st s sl sk m unsigned hs hn] at hrun
           | rw [Spec.dictSetSliceRefEmpty_flag st s sl sk m unsigned _ hs hn hmode] at hrun
           | rw [Spec.dictSetSliceRef_set st s sl sk _ m unsigned hs hn hwf] at hrun
           | rw [Spec.dictSetSliceRef_flag st s sl sk _ m unsigned _ hs hn hwf hmode] at hrun)
        | (obtain rfl := hv
           first
           | rw [Spec.dictSetSliceBEmpty_set st s vb sk m unsigned hs hn] at hrun
           | rw [Spec.dictSetSliceBEmpty_flag st s vb sk m unsigned _ hs hn hmode] at hrun
           | rw [Spec.dictSetSliceB_set st s vb sk _ m unsigned hs hn hwf] at hrun
           | rw [Spec.dictSetSliceB_flag st s vb sk _ m unsigned _ hs hn hwf hmode] at hrun)
      all_goals
        simp only [Int.toNat_natCast] at hrun
        split at hrun
        · rename_i h
          exact ⟨h, by first | exact hrun | (rw [Dict.setRun_set]; exact hrun)⟩
        · cases hrun
    obtain ⟨h1, h2⟩ := e hrun
    exact ⟨_, Slice.readBits_size_of_haveBits h1, h2⟩

/-- **A set keeps a dictionary well-formed**, in the mode `set` (the new root), in the others (the root and a flag). -/
theorem set_wf {vk : SetKind} {intKey unsigned : Bool} {st y : VmState} {s : Stack} {k v : Value} {vb : Builder}
    {r : Option Cell} {m : Nat} (hs : st.stack = (((s.push v).push k).push (rootValue r)).push (.int (.num m))) (hv : vk.Val v vb)
    (hk : KeyVal intKey k) (hm : m ≤ 1023) (hwf : Dict.WF r m)
    (hrun : ExceptT.run (execInstr (vk.instr intKey unsigned .set)) st = (.ok (), y)) :
    ∃ o : Option Cell, y.stack = s.push (rootValue o) ∧ Dict.WF o m := by
  obtain ⟨key, hsz, h⟩ := set_run hs hv hk hm hwf hrun
  rw [Dict.setRun_set] at h
  have := (Steps.setRunSet (root := r) (key := key) (vb := vb) { st with stack := s }).2.1 () (by rw [h])
  rw [h] at this
  obtain ⟨c, created, rest, hres, e⟩ := this
  exact ⟨some c, e, Dict.WF.setSet hwf hsz hres⟩

theorem setFlag_wf {vk : SetKind} {intKey unsigned : Bool} {mode : DictSetMode} (hmode : mode ≠ .set) {st y : VmState} {s : Stack}
    {k v : Value} {vb : Builder} {r : Option Cell} {m : Nat}
    (hs : st.stack = (((s.push v).push k).push (rootValue r)).push (.int (.num m))) (hv : vk.Val v vb)
    (hk : KeyVal intKey k) (hm : m ≤ 1023) (hwf : Dict.WF r m)
    (hrun : ExceptT.run (execInstr (vk.instr intKey unsigned mode)) st = (.ok (), y)) :
    ∃ (o : Option Cell) (f : Int), y.stack = (s.push (rootValue o)).push (.int (.num f)) ∧ Dict.WF o m := by
  obtain ⟨key, hsz, h⟩ := set_run hs hv hk hm hwf hrun
  have := (Steps.setRun (root := r) (key := key) (vb := vb) hmode { st with stack := s }).2.1 () (by rw [h])
  rw [h] at this
  rcases this with ⟨c, created, rest, hres, e⟩ | ⟨created, rest, hres, e⟩
  · exact ⟨some c, -1, e, Dict.WF.setRes hwf hsz hres⟩
  · exact ⟨r, 0, e, hwf⟩

end TvmLean.Engine
