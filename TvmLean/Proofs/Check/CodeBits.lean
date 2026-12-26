import TvmLean.Proofs.Check.Tactic
import TvmLean.Proofs.Contracts.StorageData

/-!
# The constant bits of the code, written out; conditions the path has decided

What the code of Tolk 1.4 does everywhere: a chain of `x{...} SDBEGINSQ` over the operations of a
message, `STSLICECONST` of the constant parts of a message or of an opcode, addresses read and
compared again.

* `codeReadBits`, `codeSliceBits`, `codeSliceRefs`, `litSize`: the bits (references) that a slice of the
  code holds, a closed term (`pref.readBits pref.bitsRemaining`, `sl.toCellRemaining.bits`), as the
  literal array, by evaluation, proved by the kernel (`Exec.kernelEq`), and the size of a literal array
  as a numeral. The specifications of `SDBEGINS{Q}` and `STSLICECONST` give them unevaluated: the
  position after an opcode is then `min 32 #[...].size`, another term than the `32` of the next read,
  and each of these terms is taken apart by `simp` again at every later step.
-/

namespace TvmLean.Check

open Lean Meta Simp

/-- `e`, a closed term of bits of the code, as a literal array. -/
def groundBits (e : Expr) : SimpM Step := do
  let e ← instantiateMVars e
  unless Exec.isClosed e do return .continue
  let v := toExpr (← Exec.evalBits e)
  if e == v then return .continue
  return .done { expr := v, proof? := ← closedEq e v }

/-- A continuation of the code, closed: as the decoder's term has it, its bits read from the cell of the code
(`Exec.pushContExpr?`), the projections of structures in it reduced. Written out, up to 1016 bits, they were nine tenths of every state of the run that holds it, and
its place in the code was lost. -/
def closedCont (e : Expr) : SimpM Step := do
  let e ← instantiateMVars e
  unless Exec.isClosed e do return .continue
  -- (the cell of `⟨c, 0, 0⟩.cell`, as a jump to a reference leaves it, is `c`: a loop's head has one form)
  return .done { expr := (← reduceProjs? e).getD e }

simproc ↓ codeContValue (Value.cont _) := closedCont

simproc ↓ codeCont (Continuation.ordinary _ _ _ _) := closedCont

/-- The bits read from a slice of the code (`pref.readBits n`). -/
simproc ↓ codeReadBits (Slice.readBits _ _) := groundBits

/-- The bits a slice of the code holds (`sl.toCellRemaining.bits`). -/
simproc ↓ codeSliceBits (Cell.bits (Slice.toCellRemaining _)) := groundBits

/-- The references a slice of the code holds, if none (`sl.toCellRemaining.refs`). -/
simproc ↓ codeSliceRefs (Cell.refs (Slice.toCellRemaining _)) := fun e => do
  let e ← instantiateMVars e
  unless Exec.isClosed e do return .continue
  let n ← Exec.evalNat (← mkAppM ``Array.size #[e])
  unless n == 0 do return .continue
  let v := mkApp2 (mkConst ``List.toArray [0]) (mkConst ``Cell) (mkApp (mkConst ``List.nil [0]) (mkConst ``Cell))
  return .done { expr := v, proof? := ← closedEq e v }

/-- The size of an array written out, a numeral. -/
simproc ↓ litSize (Array.size _) := fun e => do
  let_expr Array.size α a := e | return .continue
  let some (_, xs) := (← instantiateMVars a).arrayLit? | return .continue
  unless α.isConstOf ``Bool do return .continue
  let v := mkNatLit xs.length
  unless ← withDefault (isDefEq e v) do return .continue
  return .done { expr := v, proof? := ← mkEqRefl v }

theorem append_eq_false {a x b : BitString} (h : (b.extract 0 a.size == a) = false) : (a ++ x = b) = False := by
  refine eq_false fun e => ?_
  subst e
  simp at h

/-- An equation of bits decided by the constant ones: both sides constant, or the constant bits the left
side begins with other than those of the constant right side (`#[true, false] = #[false, false]`: the tag
of an address the data has, compared with that of none). -/
simproc ↓ constBitsEq (@Eq (Array Bool) _ _) := fun e => do
  let e ← instantiateMVars e
  let some (α, l, r) := e.eq? | return .continue
  unless (← whnfR α).isAppOfArity ``Array 1 do return .continue
  let isLit (x : Expr) : Bool := match x.arrayLit? with
    | some (_, xs) => xs.all fun b => b.isConstOf ``Bool.true || b.isConstOf ``Bool.false
    | none => false
  unless isLit r do return .continue
  if isLit l then
    let same := (l.arrayLit?.map (·.2)) == (r.arrayLit?.map (·.2))
    if same then return .done { expr := mkConst ``True, proof? := ← mkEqTrue (← mkEqRefl l) }
    let pf ← mkDecideProof (mkNot e)
    return .done { expr := mkConst ``False, proof? := ← mkEqFalse (mkConst (← mkAuxLemma [] (mkNot e) pf)) }
  unless l.isAppOfArity ``HAppend.hAppend 6 && isLit (l.getArg! 4) do return .continue
  let a := l.getArg! 4
  let some (_, as) := a.arrayLit? | return .continue
  let some (_, bs) := r.arrayLit? | return .continue
  if as.isPrefixOf bs then return .continue
  let test ← mkAppM ``BEq.beq #[← mkAppM ``Array.extract #[r, mkNatLit 0, ← mkAppM ``Array.size #[a]], a]
  let ty ← mkEq test (mkConst ``Bool.false)
  let h := mkConst (← mkAuxLemma [] ty (← mkDecideProof ty))
  return .done { expr := mkConst ``False, proof? := ← mkAppOptM ``append_eq_false #[a, l.getArg! 5, r, h] }

/-- An amount read back from its `Coins` form (`LDGRAMS` of `STGRAMS`): the bytes written hold it. -/
@[check_run_simp, check_close] theorem mod_coins (x : Nat) : x % 2 ^ ((natLenBits x + 7) / 8 * 8) = x := by
  refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Contracts.Storage.lt_two_pow_natLenBits x) ?_)
  exact Nat.pow_le_pow_right (by decide) (by omega)

-- a position moved by nothing (`refs[p + 0]!`, the first reference left)
attribute [check_run_simp, check_close] Nat.add_zero

attribute [check_run_simp_proc ↓] codeContValue codeCont constBitsEq codeReadBits codeSliceBits codeSliceRefs litSize

end TvmLean.Check
