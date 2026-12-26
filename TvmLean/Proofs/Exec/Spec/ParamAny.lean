import TvmLean.Proofs.Exec.Eval
import TvmLean.Proofs.Exec.Spec.TonEnv

/-!
# `GETPARAM` and its aliases whatever `c7` is

`NOW`, `BALANCE`, `MYADDR`, `GETPARAM i`, ... (C++ `get_param`, tonops.cpp:121) of a `c7` a run does not
know, as TvmLean/Proofs/Exec/Spec/InMsgAny.lean does `INMSG_*`: one condition, `paramOk`, and the value a
function of `c7`, `paramValue`. The specifications of TvmLean/Proofs/Exec/Spec/TonEnv.lean need the
hypothesis `c7[0]! = .tuple params`.
-/

namespace TvmLean

/-- `c7[0][i]` is there: `c7[0]` a tuple of at most 255 entries (`as_tuple_range(255)`) with an entry `i`. -/
def paramOk (c7 : Array Value) (i : Nat) : Bool :=
  decide (0 < c7.size) &&
    match c7[0]! with
    | .tuple params => !decide (255 < params.size) && decide (i < params.size)
    | _ => false

/-- `c7[0][i]` (null if it is not there: `paramOk`). -/
def paramValue (c7 : Array Value) (i : Nat) : Value :=
  match c7[0]! with
  | .tuple params => params[i]!
  | _ => .null

/-- Whether reading `c7[0][i]` fails with range_chk (else type_chk). -/
def paramRange (c7 : Array Value) (_i : Nat) : Bool :=
  !decide (0 < c7.size) ||
    match c7[0]! with
    | .tuple params => !decide (255 < params.size)
    | _ => false

namespace Spec

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- `GETPARAM i` on any `c7`: the parameter pushed, or range_chk or type_chk. -/
@[vm_spec] theorem getParam_any (st : VmState) (i : Nat) :
    ExceptT.run (execInstr (.tonEnvOp (.getParam i))) st =
      if paramOk st.regs.c7 i = true then (.ok (), { st with stack := st.stack.push (paramValue st.regs.c7 i) })
      else if paramRange st.regs.c7 i = true then (.error .rangeChk, st) else (.error .typeChk, st) := by
  unfold paramOk paramValue paramRange
  by_cases h0 : 0 < st.regs.c7.size
  · cases h7 : st.regs.c7[0]! with
    | tuple params =>
      by_cases h1 : 255 < params.size
      · (vm_simp [h0, h7, h1] <;> simp [h0, h7, h1])
      · by_cases h2 : i < params.size <;> (vm_simp [h0, h7, h1, h2] <;> simp [h0, h7, h1, h2])
    | _ => (vm_simp [h0, h7] <;> simp [h0, h7])
  · (vm_simp [h0] <;> simp [h0])

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- `NOW` on any `c7`: the parameter pushed, or range_chk or type_chk. -/
@[vm_spec] theorem now_any (st : VmState) :
    ExceptT.run (execInstr (.tonEnvOp .now)) st =
      if paramOk st.regs.c7 3 = true then (.ok (), { st with stack := st.stack.push (paramValue st.regs.c7 3) })
      else if paramRange st.regs.c7 3 = true then (.error .rangeChk, st) else (.error .typeChk, st) := by
  unfold paramOk paramValue paramRange
  by_cases h0 : 0 < st.regs.c7.size
  · cases h7 : st.regs.c7[0]! with
    | tuple params =>
      by_cases h1 : 255 < params.size
      · (vm_simp [h0, h7, h1] <;> simp [h0, h7, h1])
      · by_cases h2 : 3 < params.size <;> (vm_simp [h0, h7, h1, h2] <;> simp [h0, h7, h1, h2])
    | _ => (vm_simp [h0, h7] <;> simp [h0, h7])
  · (vm_simp [h0] <;> simp [h0])

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- `BALANCE` on any `c7`: the parameter pushed, or range_chk or type_chk. -/
@[vm_spec] theorem balance_any (st : VmState) :
    ExceptT.run (execInstr (.tonEnvOp .balance)) st =
      if paramOk st.regs.c7 7 = true then (.ok (), { st with stack := st.stack.push (paramValue st.regs.c7 7) })
      else if paramRange st.regs.c7 7 = true then (.error .rangeChk, st) else (.error .typeChk, st) := by
  unfold paramOk paramValue paramRange
  by_cases h0 : 0 < st.regs.c7.size
  · cases h7 : st.regs.c7[0]! with
    | tuple params =>
      by_cases h1 : 255 < params.size
      · (vm_simp [h0, h7, h1] <;> simp [h0, h7, h1])
      · by_cases h2 : 7 < params.size <;> (vm_simp [h0, h7, h1, h2] <;> simp [h0, h7, h1, h2])
    | _ => (vm_simp [h0, h7] <;> simp [h0, h7])
  · (vm_simp [h0] <;> simp [h0])

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- `MYADDR` on any `c7`: the parameter pushed, or range_chk or type_chk. -/
@[vm_spec] theorem myAddr_any (st : VmState) :
    ExceptT.run (execInstr (.tonEnvOp .myAddr)) st =
      if paramOk st.regs.c7 8 = true then (.ok (), { st with stack := st.stack.push (paramValue st.regs.c7 8) })
      else if paramRange st.regs.c7 8 = true then (.error .rangeChk, st) else (.error .typeChk, st) := by
  unfold paramOk paramValue paramRange
  by_cases h0 : 0 < st.regs.c7.size
  · cases h7 : st.regs.c7[0]! with
    | tuple params =>
      by_cases h1 : 255 < params.size
      · (vm_simp [h0, h7, h1] <;> simp [h0, h7, h1])
      · by_cases h2 : 8 < params.size <;> (vm_simp [h0, h7, h1, h2] <;> simp [h0, h7, h1, h2])
    | _ => (vm_simp [h0, h7] <;> simp [h0, h7])
  · (vm_simp [h0] <;> simp [h0])

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- `BLOCKLT` on any `c7`: the parameter pushed, or range_chk or type_chk. -/
@[vm_spec] theorem blockLt_any (st : VmState) :
    ExceptT.run (execInstr (.tonEnvOp .blockLt)) st =
      if paramOk st.regs.c7 4 = true then (.ok (), { st with stack := st.stack.push (paramValue st.regs.c7 4) })
      else if paramRange st.regs.c7 4 = true then (.error .rangeChk, st) else (.error .typeChk, st) := by
  unfold paramOk paramValue paramRange
  by_cases h0 : 0 < st.regs.c7.size
  · cases h7 : st.regs.c7[0]! with
    | tuple params =>
      by_cases h1 : 255 < params.size
      · (vm_simp [h0, h7, h1] <;> simp [h0, h7, h1])
      · by_cases h2 : 4 < params.size <;> (vm_simp [h0, h7, h1, h2] <;> simp [h0, h7, h1, h2])
    | _ => (vm_simp [h0, h7] <;> simp [h0, h7])
  · (vm_simp [h0] <;> simp [h0])

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- `LTIME` on any `c7`: the parameter pushed, or range_chk or type_chk. -/
@[vm_spec] theorem lTime_any (st : VmState) :
    ExceptT.run (execInstr (.tonEnvOp .lTime)) st =
      if paramOk st.regs.c7 5 = true then (.ok (), { st with stack := st.stack.push (paramValue st.regs.c7 5) })
      else if paramRange st.regs.c7 5 = true then (.error .rangeChk, st) else (.error .typeChk, st) := by
  unfold paramOk paramValue paramRange
  by_cases h0 : 0 < st.regs.c7.size
  · cases h7 : st.regs.c7[0]! with
    | tuple params =>
      by_cases h1 : 255 < params.size
      · (vm_simp [h0, h7, h1] <;> simp [h0, h7, h1])
      · by_cases h2 : 5 < params.size <;> (vm_simp [h0, h7, h1, h2] <;> simp [h0, h7, h1, h2])
    | _ => (vm_simp [h0, h7] <;> simp [h0, h7])
  · (vm_simp [h0] <;> simp [h0])

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- `RANDSEED` on any `c7`: the parameter pushed, or range_chk or type_chk. -/
@[vm_spec] theorem randSeed_any (st : VmState) :
    ExceptT.run (execInstr (.tonEnvOp .randSeed)) st =
      if paramOk st.regs.c7 6 = true then (.ok (), { st with stack := st.stack.push (paramValue st.regs.c7 6) })
      else if paramRange st.regs.c7 6 = true then (.error .rangeChk, st) else (.error .typeChk, st) := by
  unfold paramOk paramValue paramRange
  by_cases h0 : 0 < st.regs.c7.size
  · cases h7 : st.regs.c7[0]! with
    | tuple params =>
      by_cases h1 : 255 < params.size
      · (vm_simp [h0, h7, h1] <;> simp [h0, h7, h1])
      · by_cases h2 : 6 < params.size <;> (vm_simp [h0, h7, h1, h2] <;> simp [h0, h7, h1, h2])
    | _ => (vm_simp [h0, h7] <;> simp [h0, h7])
  · (vm_simp [h0] <;> simp [h0])

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- `CONFIGROOT` on any `c7`: the parameter pushed, or range_chk or type_chk. -/
@[vm_spec] theorem configRoot_any (st : VmState) :
    ExceptT.run (execInstr (.tonEnvOp .configRoot)) st =
      if paramOk st.regs.c7 9 = true then (.ok (), { st with stack := st.stack.push (paramValue st.regs.c7 9) })
      else if paramRange st.regs.c7 9 = true then (.error .rangeChk, st) else (.error .typeChk, st) := by
  unfold paramOk paramValue paramRange
  by_cases h0 : 0 < st.regs.c7.size
  · cases h7 : st.regs.c7[0]! with
    | tuple params =>
      by_cases h1 : 255 < params.size
      · (vm_simp [h0, h7, h1] <;> simp [h0, h7, h1])
      · by_cases h2 : 9 < params.size <;> (vm_simp [h0, h7, h1, h2] <;> simp [h0, h7, h1, h2])
    | _ => (vm_simp [h0, h7] <;> simp [h0, h7])
  · (vm_simp [h0] <;> simp [h0])

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- `MYCODE` on any `c7`: the parameter pushed, or range_chk or type_chk. -/
@[vm_spec] theorem myCode_any (st : VmState) :
    ExceptT.run (execInstr (.tonEnvOp .myCode)) st =
      if paramOk st.regs.c7 10 = true then (.ok (), { st with stack := st.stack.push (paramValue st.regs.c7 10) })
      else if paramRange st.regs.c7 10 = true then (.error .rangeChk, st) else (.error .typeChk, st) := by
  unfold paramOk paramValue paramRange
  by_cases h0 : 0 < st.regs.c7.size
  · cases h7 : st.regs.c7[0]! with
    | tuple params =>
      by_cases h1 : 255 < params.size
      · (vm_simp [h0, h7, h1] <;> simp [h0, h7, h1])
      · by_cases h2 : 10 < params.size <;> (vm_simp [h0, h7, h1, h2] <;> simp [h0, h7, h1, h2])
    | _ => (vm_simp [h0, h7] <;> simp [h0, h7])
  · (vm_simp [h0] <;> simp [h0])

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- `INCOMINGVALUE` on any `c7`: the parameter pushed, or range_chk or type_chk. -/
@[vm_spec] theorem incomingValue_any (st : VmState) :
    ExceptT.run (execInstr (.tonEnvOp .incomingValue)) st =
      if paramOk st.regs.c7 11 = true then (.ok (), { st with stack := st.stack.push (paramValue st.regs.c7 11) })
      else if paramRange st.regs.c7 11 = true then (.error .rangeChk, st) else (.error .typeChk, st) := by
  unfold paramOk paramValue paramRange
  by_cases h0 : 0 < st.regs.c7.size
  · cases h7 : st.regs.c7[0]! with
    | tuple params =>
      by_cases h1 : 255 < params.size
      · (vm_simp [h0, h7, h1] <;> simp [h0, h7, h1])
      · by_cases h2 : 11 < params.size <;> (vm_simp [h0, h7, h1, h2] <;> simp [h0, h7, h1, h2])
    | _ => (vm_simp [h0, h7] <;> simp [h0, h7])
  · (vm_simp [h0] <;> simp [h0])

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- `STORAGEFEES` on any `c7`: the parameter pushed, or range_chk or type_chk. -/
@[vm_spec] theorem storageFees_any (st : VmState) :
    ExceptT.run (execInstr (.tonEnvOp .storageFees)) st =
      if paramOk st.regs.c7 12 = true then (.ok (), { st with stack := st.stack.push (paramValue st.regs.c7 12) })
      else if paramRange st.regs.c7 12 = true then (.error .rangeChk, st) else (.error .typeChk, st) := by
  unfold paramOk paramValue paramRange
  by_cases h0 : 0 < st.regs.c7.size
  · cases h7 : st.regs.c7[0]! with
    | tuple params =>
      by_cases h1 : 255 < params.size
      · (vm_simp [h0, h7, h1] <;> simp [h0, h7, h1])
      · by_cases h2 : 12 < params.size <;> (vm_simp [h0, h7, h1, h2] <;> simp [h0, h7, h1, h2])
    | _ => (vm_simp [h0, h7] <;> simp [h0, h7])
  · (vm_simp [h0] <;> simp [h0])

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- `PREVBLOCKSINFOTUPLE` on any `c7`: the parameter pushed, or range_chk or type_chk. -/
@[vm_spec] theorem prevBlocksInfoTuple_any (st : VmState) :
    ExceptT.run (execInstr (.tonEnvOp .prevBlocksInfoTuple)) st =
      if paramOk st.regs.c7 13 = true then (.ok (), { st with stack := st.stack.push (paramValue st.regs.c7 13) })
      else if paramRange st.regs.c7 13 = true then (.error .rangeChk, st) else (.error .typeChk, st) := by
  unfold paramOk paramValue paramRange
  by_cases h0 : 0 < st.regs.c7.size
  · cases h7 : st.regs.c7[0]! with
    | tuple params =>
      by_cases h1 : 255 < params.size
      · (vm_simp [h0, h7, h1] <;> simp [h0, h7, h1])
      · by_cases h2 : 13 < params.size <;> (vm_simp [h0, h7, h1, h2] <;> simp [h0, h7, h1, h2])
    | _ => (vm_simp [h0, h7] <;> simp [h0, h7])
  · (vm_simp [h0] <;> simp [h0])

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- `UNPACKEDCONFIGTUPLE` on any `c7`: the parameter pushed, or range_chk or type_chk. -/
@[vm_spec] theorem unpackedConfigTuple_any (st : VmState) :
    ExceptT.run (execInstr (.tonEnvOp .unpackedConfigTuple)) st =
      if paramOk st.regs.c7 14 = true then (.ok (), { st with stack := st.stack.push (paramValue st.regs.c7 14) })
      else if paramRange st.regs.c7 14 = true then (.error .rangeChk, st) else (.error .typeChk, st) := by
  unfold paramOk paramValue paramRange
  by_cases h0 : 0 < st.regs.c7.size
  · cases h7 : st.regs.c7[0]! with
    | tuple params =>
      by_cases h1 : 255 < params.size
      · (vm_simp [h0, h7, h1] <;> simp [h0, h7, h1])
      · by_cases h2 : 14 < params.size <;> (vm_simp [h0, h7, h1, h2] <;> simp [h0, h7, h1, h2])
    | _ => (vm_simp [h0, h7] <;> simp [h0, h7])
  · (vm_simp [h0] <;> simp [h0])

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- `DUEPAYMENT` on any `c7`: the parameter pushed, or range_chk or type_chk. -/
@[vm_spec] theorem duePayment_any (st : VmState) :
    ExceptT.run (execInstr (.tonEnvOp .duePayment)) st =
      if paramOk st.regs.c7 15 = true then (.ok (), { st with stack := st.stack.push (paramValue st.regs.c7 15) })
      else if paramRange st.regs.c7 15 = true then (.error .rangeChk, st) else (.error .typeChk, st) := by
  unfold paramOk paramValue paramRange
  by_cases h0 : 0 < st.regs.c7.size
  · cases h7 : st.regs.c7[0]! with
    | tuple params =>
      by_cases h1 : 255 < params.size
      · (vm_simp [h0, h7, h1] <;> simp [h0, h7, h1])
      · by_cases h2 : 15 < params.size <;> (vm_simp [h0, h7, h1, h2] <;> simp [h0, h7, h1, h2])
    | _ => (vm_simp [h0, h7] <;> simp [h0, h7])
  · (vm_simp [h0] <;> simp [h0])

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- `GETPRECOMPILEDGAS` on any `c7`: the parameter pushed, or range_chk or type_chk. -/
@[vm_spec] theorem getPrecompiledGas_any (st : VmState) :
    ExceptT.run (execInstr (.tonEnvOp .getPrecompiledGas)) st =
      if paramOk st.regs.c7 16 = true then (.ok (), { st with stack := st.stack.push (paramValue st.regs.c7 16) })
      else if paramRange st.regs.c7 16 = true then (.error .rangeChk, st) else (.error .typeChk, st) := by
  unfold paramOk paramValue paramRange
  by_cases h0 : 0 < st.regs.c7.size
  · cases h7 : st.regs.c7[0]! with
    | tuple params =>
      by_cases h1 : 255 < params.size
      · (vm_simp [h0, h7, h1] <;> simp [h0, h7, h1])
      · by_cases h2 : 16 < params.size <;> (vm_simp [h0, h7, h1, h2] <;> simp [h0, h7, h1, h2])
    | _ => (vm_simp [h0, h7] <;> simp [h0, h7])
  · (vm_simp [h0] <;> simp [h0])

end Spec

attribute [irreducible] paramOk paramValue paramRange

end TvmLean
