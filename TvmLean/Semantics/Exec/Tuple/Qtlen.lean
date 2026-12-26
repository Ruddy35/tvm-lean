import TvmLean.Semantics.Exec.Common

namespace TvmLean

set_option maxHeartbeats 1000000 in
def execTupleOpQtlen (op : TupleInstr) (next : VM Unit) : VM Unit := do
  match op with
  | .qtlen =>
      let v ← VM.pop
      match v with
      | .tuple items =>
          -- C++ `pop_chk().as_tuple()`: a tuple of any length (tupleops.cpp:273-279)
          VM.pushSmallInt (Int.ofNat items.size)
      | _ =>
          VM.pushSmallInt (-1)
  | _ => next

end TvmLean
