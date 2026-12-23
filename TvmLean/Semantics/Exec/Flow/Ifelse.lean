import TvmLean.Semantics.Exec.Common

namespace TvmLean

set_option maxHeartbeats 1000000 in
def execInstrFlowIfelse (i : Instr) (next : VM Unit) : VM Unit := do
  match i with
  | .ifelse =>
      VM.checkUnderflow 3
      let cont0 ← VM.popCont
      let cont1 ← VM.popCont
      -- C++ `exec_if_else` (contops.cpp:389-400) ends with `st->call(cont0)`, the call of `IF`: the
      -- callee's `nargs` and captured stack shape the stack, and the values under its arguments are
      -- saved in the return continuation
      if (← VM.popBool) then
        VM.call cont1
      else
        VM.call cont0
  | _ => next

end TvmLean
