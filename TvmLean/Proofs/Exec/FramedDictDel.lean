import TvmLean.Proofs.Exec.FramedDictPfx

/-!
# `DICT{,I,U}DEL` on a dictionary the run does not know, framed

A delete whose dictionary no hypothesis says well formed: a new root, null or any cell, and a flag, or an exception, as
`PFXDICTDEL` (TvmLean/Proofs/Exec/FramedDictPfx.lean). Without it the run follows the walk of the dictionary: thousands
of paths for the `delete` of a map of the data.
-/

namespace TvmLean.Framed

open TvmLean

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Steps.dictDel (intKey unsigned : Bool) :
    Steps (DictTail.dictDel intKey unsigned) (fun _ s s' => RootFlagOk3 s s') := by
  unfold DictTail.dictDel DictTail.delTail DictTail.prechargeRootLoad DictTail.registerLoaded DictTail.pushDictRoot
    DictTail.pushBool
  simp only [VM.cellResolver, VM.pushSmallInt, bind_assoc, pure_bind]
  cases intKey <;> (try simp only [Bool.false_eq_true, if_true, if_false]) <;> steps_auto

/-- **`DICT{,I,U}DEL` on any dictionary is framed**: from a stack `s a b c`, `RootFlagOk s`, or an exception of code 2
or more. -/
theorem dictDel_framed (intKey unsigned : Bool) (s : Stack) (a b c : Value) (st : VmState)
    (hs : st.stack = ((s.push a).push b).push c) :
    ExecFramed (.dictExt (.del intKey unsigned)) (RootFlagOk s) st := by
  obtain ⟨h1, h2, h3, h4⟩ := Steps.dictDel intKey unsigned st
  rw [← DictTail.delHandler_eq] at h1 h2 h3 h4
  refine ⟨h1, fun h => ?_, h3, h4⟩
  obtain ⟨_, _, _, _, e, hx⟩ := h2 () h
  rw [hs] at e
  obtain ⟨_, e⟩ := Array.push_eq_push.mp e; obtain ⟨_, e⟩ := Array.push_eq_push.mp e
  obtain ⟨_, e⟩ := Array.push_eq_push.mp e
  rw [e]; exact hx

end TvmLean.Framed
