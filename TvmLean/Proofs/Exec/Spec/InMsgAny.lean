import TvmLean.Proofs.Exec.Eval
import TvmLean.Proofs.Exec.Spec.TonEnv

/-!
# `INMSG_*` whatever `c7` is

The entries of the inbound message's tuple `c7[0][17]` (`INMSG_BOUNCED`, `INMSG_SRC`, `INMSG_VALUE`, ...;
C++ `exec_get_in_msg_param`, tonops.cpp:165) of a `c7` a run does not know: every contract of Tolk
starts with one. `Spec.inMsgParam` (TvmLean/Proofs/Exec/Spec/TonEnv.lean) needs `c7` taken apart
first, which a run did by the cases of each of its five checks. Here one condition, `inMsgOk`, and the
value a function of `c7`, `inMsgValue`: the same value each time it is read.
-/

namespace TvmLean

/-- `c7[0][17][i]` is there: `c7[0]` a tuple of at most 255 entries (`as_tuple_range(255)`), its entry 17 a
tuple with an entry `i`. -/
def inMsgOk (c7 : Array Value) (i : Nat) : Bool :=
  decide (0 < c7.size) &&
    match c7[0]! with
    | .tuple params => !decide (255 < params.size) && (decide (17 < params.size) &&
        match params[17]! with
        | .tuple inMsg => decide (i < inMsg.size)
        | _ => false)
    | _ => false

/-- `c7[0][17][i]` (null if it is not there: `inMsgOk`). -/
def inMsgValue (c7 : Array Value) (i : Nat) : Value :=
  match c7[0]! with
  | .tuple params => match params[17]! with
    | .tuple inMsg => inMsg[i]!
    | _ => .null
  | _ => .null

/-- Whether reading `c7[0][17][i]` fails with range_chk (else type_chk). -/
def inMsgRange (c7 : Array Value) (_i : Nat) : Bool :=
  !decide (0 < c7.size) ||
    match c7[0]! with
    | .tuple params => !decide (255 < params.size) && (!decide (17 < params.size) ||
        match params[17]! with
        | .tuple _ => true
        | _ => false)
    | _ => false

namespace Spec

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- `INMSG_*` and `INMSGPARAM i` on any `c7`: the entry pushed, or range_chk or type_chk. -/
@[vm_spec] theorem inMsgParam_any (st : VmState) (i : Nat) :
    ExceptT.run (execInstr (.tonEnvOp (.inMsgParam i))) st =
      if inMsgOk st.regs.c7 i = true then (.ok (), { st with stack := st.stack.push (inMsgValue st.regs.c7 i) })
      else if inMsgRange st.regs.c7 i = true then (.error .rangeChk, st) else (.error .typeChk, st) := by
  unfold inMsgOk inMsgValue inMsgRange
  by_cases h0 : 0 < st.regs.c7.size
  · cases h7 : st.regs.c7[0]! with
    | tuple params =>
      by_cases h1 : 255 < params.size
      · (vm_simp [h0, h7, h1] <;> simp [h0, h7, h1])
      · by_cases h2 : 17 < params.size
        · cases h3 : params[17]! with
          | tuple m => by_cases h4 : i < m.size <;> (vm_simp [h0, h7, h1, h2, h3, h4] <;> simp [h0, h7, h1, h2, h3, h4])
          | _ => (vm_simp [h0, h7, h1, h2, h3] <;> simp [h0, h7, h1, h2, h3])
        · (vm_simp [h0, h7, h1, h2] <;> simp [h0, h7, h1, h2])
    | _ => (vm_simp [h0, h7] <;> simp [h0, h7])
  · (vm_simp [h0] <;> simp [h0])

end Spec

attribute [irreducible] inMsgOk inMsgValue inMsgRange

end TvmLean
