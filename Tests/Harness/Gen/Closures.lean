import Tests.Harness.Registry
import Tests.Harness.Gen.Control

/-!
Oracle cases that enter a continuation with closure data (C++ `ControlData::nargs`, `stack` and
`save`) through every instruction that takes one from the stack: the calls (`EXECUTE`, `IF`, `IFNOT`,
`IFELSE`, `IFREFELSE`, `IFELSEREF`, `CALLXARGS`) and the jumps (`JMPX`, `IFJMP`, `IFNOTJMP`,
`JMPXARGS`). The suites' own cases pass plain continuations, for which a call that ignores the
closure data leaves the same state: `IFELSE` lost the values under the callee's arguments
(contops.cpp:389-400, `st->call(cont0)`; vm.cpp:129-213).

The callee pushes the depth of the stack it sees; after the instruction the program pushes the depth
again, so a stack that is not cut, not saved or not restored shows. The closures: `nargs` from 0 to
more than the stack holds (stk_und), one or two captured values with and without `nargs`, and a
saved `c0` (the call is a jump: `cont->has_c0()`).

`CALLCCVARARGS` and a gas limit: the values split off for the callee (`extract_cc`, vm.cpp:359) and
then the callee's own cut of the stack (`adjust_jump_cont`) are charged one after the other, each
charge checked at once.
-/

namespace Tests.Gen.Closures

open TvmLean

private def pi (n : Int) : Instr := .pushInt (.num n)

private def k (body : Array Instr) : Instr := .pushCont (Slice.ofCell (Tests.Gen.Control.codeOf body))

private def ref (body : Array Instr) : Slice := Slice.ofCell (Tests.Gen.Control.codeOf body)

/-- The callee: the depth of its stack. -/
private def callee : Instr := k #[.depth]

/-- Programs that leave the callee on the stack, with closure data. -/
private def closures : Array (String × Array Instr) :=
  #[("plain", #[callee])] ++
    ((#[0, 1, 2, 3, 4] : Array Nat).map fun n => (s!"nargs{n}", #[callee, .setContArgs 0 (Int.ofNat n)])) ++
    #[("capture1", #[pi 7, callee, .setContArgs 1 (-1)]),
      ("capture1-nargs0", #[pi 7, callee, .setContArgs 1 0]),
      ("capture1-nargs1", #[pi 7, callee, .setContArgs 1 1]),
      ("capture2-nargs2", #[pi 7, pi 8, callee, .setContArgs 2 2]),
      ("capture1-nargs5", #[pi 7, callee, .setContArgs 1 5]),
      ("c0", #[k #[pi 55], callee, .setContCtr 0]),
      ("c0-nargs1", #[k #[pi 55], callee, .setContArgs 0 1, .setContCtr 0])]

/-- `args` values, the flag (if any), the callee, the instruction, then the depth again. -/
private def progs (flags : Array Int) (enter : Array Instr → Array Instr) : Array (String × Array Instr) := Id.run do
  let mut out : Array (String × Array Instr) := #[]
  for (cl, c) in closures do
    for f in flags do
      -- the values captured are pushed after the flag, so they come from above it
      out := out.push (s!"{cl}/flag{f}", #[pi 11, pi 22, pi 33, pi f] ++ enter c ++ #[.depth])
  return out

private def noFlag (enter : Array Instr → Array Instr) : Array (String × Array Instr) :=
  closures.map fun (cl, c) => (cl, #[pi 11, pi 22, pi 33] ++ enter c ++ #[.depth])

private def mk (suite : String) (ps : Array (String × Array Instr)) : Array OracleCase :=
  ps.map fun (n, p) =>
    { name := s!"oracle/closures/{n}", instr := { name := suite },
      codeCell? := some (Tests.Gen.Control.codeOf p), initStack := #[] }

private def other : Instr := k #[pi 99]

/-- `CALLCCVARARGS` of a callee of `nargs` arguments with `params` of 60 values, under a gas limit
swept in steps of 3 over the two charges. -/
private def callccGas (params nargs : Int) : Array OracleCase :=
  (Array.range 40).map fun j =>
    let lim : Int := 130 + 3 * Int.ofNat j
    { name := s!"oracle/closures/gas/params{params}-nargs{nargs}/limit{lim}", instr := { name := "CALLCCVARARGS" },
      codeCell? := some (Tests.Gen.Control.codeOf #[pi lim, .tonEnvOp .setGasLimit, callee, pi nargs, .setNumVarArgs,
        pi params, pi (-1), .callccVarArgs, .depth]),
      initStack := (Array.range 60).map fun i => .int (.num (Int.ofNat i)) }

/-- The cases of the suite named `suite`. -/
def casesFor (suite : String) : Array OracleCase :=
  match suite with
  | "EXECUTE" => mk suite (noFlag fun c => c ++ #[.execute])
  | "JMPX" => mk suite (noFlag fun c => c ++ #[.jmpx])
  | "CALLXARGS" => mk suite (noFlag fun c => c ++ #[.callxArgs 2 1])
  | "JMPXARGS" => mk suite (noFlag fun c => c ++ #[.jmpxArgs 2])
  | "IF" => mk suite (progs #[-1, 0] fun c => c ++ #[.if_])
  | "IFNOT" => mk suite (progs #[-1, 0] fun c => c ++ #[.ifnot])
  | "IFJMP" => mk suite (progs #[-1, 0] fun c => c ++ #[.ifjmp])
  | "IFNOTJMP" => mk suite (progs #[-1, 0] fun c => c ++ #[.ifnotjmp])
  | "IFELSE" =>
      mk suite ((progs #[-1, 0] fun c => c ++ #[other, .ifelse]).map (fun (n, p) => (s!"then/{n}", p)) ++
        (progs #[-1, 0] fun c => #[other] ++ c ++ #[.ifelse]).map (fun (n, p) => (s!"else/{n}", p)))
  | "IFREFELSE" => mk suite (progs #[-1, 0] fun c => c ++ #[.ifrefElse (ref #[pi 99])])
  | "IFELSEREF" => mk suite (progs #[-1, 0] fun c => c ++ #[.ifelseRef (ref #[pi 99])])
  | "CALLCCVARARGS" => callccGas 50 40 ++ callccGas 50 (-1) ++ callccGas 40 45
  | _ => #[]

end Tests.Gen.Closures
