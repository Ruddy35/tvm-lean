import TvmLean.Proofs.Exec.Eval
import TvmLean.Proofs.Exec.Spec.Cell

/-!
# Specifications: type_chk of the instructions that take a value of the message or of `c7`

A value read from `c7` or from the message (`INMSG_SRC`, `INMSG_VALUE`, `NOW`, `BALANCE`, `MYADDR`) may be of any
kind for a run that does not know `c7`; the instruction that takes it asks for one kind and raises
type_chk for the others (C++ `pop_int`, `pop_cellslice`, `pop_maybe_cell`: `VmError{Excno::type_chk}`, the
value popped). A run that meets one splits on its kinds; with a specification of the wrong ones each is
closed as soon as it is met, instead of by unfolding the handler. One command, `type_error`, for each
instruction and place of the value: the entries above it, popped before, are of the right kind.
-/

namespace TvmLean

/-- The value is an integer (NaN too). -/
@[reducible] def Value.isIntKind : Value → Bool
  | .int _ => true
  | _ => false

/-- The value is a slice. -/
@[reducible] def Value.isSliceKind : Value → Bool
  | .slice _ => true
  | _ => false

/-- The value is a cell or null (an optional cell, a dictionary). -/
@[reducible] def Value.isMaybeCellKind : Value → Bool
  | .cell _ => true
  | .null => true
  | _ => false

namespace Spec

open Lean

/-- `type_error name binders : i on X needs k`: the instruction `i` on the stack `X` (terms in `s`, the rest of the
stack, and `v`) raises type_chk if `v` is not of the kind `k`, and leaves the stack `Y`. -/
local syntax "type_error " ident bracketedBinder* " : " term " on " term " leaves " term " needs " ident : command
macro_rules
  | `(type_error $n $bs* : $i on $X leaves $Y needs $k) => do
    let s := mkIdent `s
    let v := mkIdent `v
    `(set_option linter.unusedSimpArgs false in
      set_option maxHeartbeats 2000000 in
      @[vm_spec] theorem $n (st : VmState) ($s : Stack) ($v : Value) $bs* (hv : $k $v = false) (hs : st.stack = $X) :
        ExceptT.run (execInstr $i) st = (.error .typeChk, { st with stack := $Y }) := by
      cases $v:ident <;> first
        | (cases hv; done)
        | (vm_simp [hs]; done)
        | (vm_simp [hs] <;> simp))

type_error throwIf_type (e : Int) : (.throwIf e) on (s.push v) leaves s needs Value.isIntKind
type_error throwIfNot_type (e : Int) : (.throwIfNot e) on (s.push v) leaves s needs Value.isIntKind
type_error stGrams_type (x : Value) : (.tonEnvOp .stGrams) on ((s.push x).push v) leaves (s.push x) needs Value.isIntKind
type_error stu_type (n : Nat) (hn : 0 < n) (b : Builder) : (.stu n) on ((s.push v).push (.builder b)) leaves s needs Value.isIntKind
type_error sti_type (n : Nat) (hn : 0 < n) (b : Builder) : (.sti n) on ((s.push v).push (.builder b)) leaves s needs Value.isIntKind
type_error add_type (x : Value) : .add on ((s.push x).push v) leaves (s.push x) needs Value.isIntKind
type_error add_type1 (y : Int) : .add on ((s.push v).push (.int (.num y))) leaves s needs Value.isIntKind
type_error sub_type (x : Value) : .sub on ((s.push x).push v) leaves (s.push x) needs Value.isIntKind
type_error sub_type1 (y : Int) : .sub on ((s.push v).push (.int (.num y))) leaves s needs Value.isIntKind
type_error subr_type (x : Value) : .subr on ((s.push x).push v) leaves (s.push x) needs Value.isIntKind
type_error subr_type1 (y : Int) : .subr on ((s.push v).push (.int (.num y))) leaves s needs Value.isIntKind
type_error mul_type (x : Value) : .mul on ((s.push x).push v) leaves (s.push x) needs Value.isIntKind
type_error mul_type1 (y : Int) : .mul on ((s.push v).push (.int (.num y))) leaves s needs Value.isIntKind
type_error less_type (x : Value) : .less on ((s.push x).push v) leaves (s.push x) needs Value.isIntKind
type_error less_type1 (y : Int) : .less on ((s.push v).push (.int (.num y))) leaves s needs Value.isIntKind
type_error greater_type (x : Value) : .greater on ((s.push x).push v) leaves (s.push x) needs Value.isIntKind
type_error greater_type1 (y : Int) : .greater on ((s.push v).push (.int (.num y))) leaves s needs Value.isIntKind
type_error leq_type (x : Value) : .leq on ((s.push x).push v) leaves (s.push x) needs Value.isIntKind
type_error leq_type1 (y : Int) : .leq on ((s.push v).push (.int (.num y))) leaves s needs Value.isIntKind
type_error geq_type (x : Value) : .geq on ((s.push x).push v) leaves (s.push x) needs Value.isIntKind
type_error geq_type1 (y : Int) : .geq on ((s.push v).push (.int (.num y))) leaves s needs Value.isIntKind
type_error min_type (x : Value) : .min on ((s.push x).push v) leaves (s.push x) needs Value.isIntKind
type_error min_type1 (y : Int) : .min on ((s.push v).push (.int (.num y))) leaves s needs Value.isIntKind
type_error lessInt_type (n : Int) : (.lessInt n) on (s.push v) leaves s needs Value.isIntKind
type_error gtInt_type (n : Int) : (.gtInt n) on (s.push v) leaves s needs Value.isIntKind
type_error sdEq_type (x : Value) (a : Slice) : .sdEq on ((s.push x).push v) leaves (s.push x) needs Value.isSliceKind
type_error sdEq_type1 (a : Slice) : .sdEq on ((s.push v).push (.slice a)) leaves s needs Value.isSliceKind
type_error stSlice_type (b : Builder) : (.stSlice false false) on ((s.push v).push (.builder b)) leaves s needs Value.isSliceKind
type_error stStdAddr_type (b : Builder) : (.tonEnvOp (.stStdAddr false)) on ((s.push v).push (.builder b)) leaves s needs Value.isSliceKind
type_error rewriteStdAddr_type : (.tonEnvOp (.rewriteStdAddr false)) on (s.push v) leaves s needs Value.isSliceKind

end Spec

end TvmLean
