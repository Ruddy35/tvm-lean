import TvmLean.Proofs.Check.Tactic

/-!
# Checking an invariant over all transactions: global variables

FunC keeps its global variables in `c7`: `SETGLOB k` sets the entry `k` of `c7`, extended with nulls if it is shorter
(`tupleExtendSetIndex`), and `GETGLOB k` reads it. The run knows the entries of its `c7` one by one (at the start the
parameters alone), so the new `c7` is written out too (`globalsSet`, a simp procedure of every step): the entries, with the
new one in its place, and how many the instruction charges.
-/

namespace TvmLean

/-- The list `l` with `v` at the place `i`, extended with nulls if it is shorter. -/
def Value.setAt : List Value → Nat → Value → List Value
  | [], 0, v => [v]
  | [], i + 1, v => .null :: setAt [] i v
  | _ :: l, 0, v => v :: l
  | a :: l, i + 1, v => a :: setAt l i v

theorem Value.setAt_lt (v : Value) : ∀ (l : List Value) (i : Nat), i < l.length → setAt l i v = l.set i v
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | a :: l, i + 1, h => by
    rw [setAt, List.set_cons_succ, setAt_lt v l i (by simpa using h)]

theorem Value.setAt_ge (v : Value) : ∀ (l : List Value) (i : Nat), l.length ≤ i →
    setAt l i v = (l ++ List.replicate (i + 1 - l.length) Value.null).set i v ∧ (setAt l i v).length = i + 1
  | [], 0, _ => ⟨rfl, rfl⟩
  | [], i + 1, _ => by
    obtain ⟨h1, h2⟩ := setAt_ge v [] i (Nat.zero_le _)
    refine ⟨?_, by rw [setAt, List.length_cons, h2]⟩
    rw [setAt, h1]
    simp [List.replicate_succ]
  | a :: l, 0, h => absurd h (by simp)
  | a :: l, i + 1, h => by
    obtain ⟨h1, h2⟩ := setAt_ge v l i (by simpa using h)
    refine ⟨?_, by rw [setAt, List.length_cons, h2]⟩
    rw [setAt, h1]
    have e : i + 1 + 1 - (a :: l).length = i + 1 - l.length := by simp
    rw [e]
    rfl

/-- `SETGLOB i` of a value that is not null on entries known one by one. -/
theorem tupleExtendSetIndex_toArray (l : List Value) (i : Nat) (v : Value) (hv : (v == .null) = false) :
    tupleExtendSetIndex l.toArray i v = ((Value.setAt l i v).toArray, (Value.setAt l i v).length) := by
  unfold tupleExtendSetIndex
  by_cases h : i < l.length
  · have h' : i < l.toArray.size := by simpa using h
    rw [if_pos h', Value.setAt_lt v l i h]
    simp
  · have h' : ¬ i < l.toArray.size := by simpa using h
    obtain ⟨h1, h2⟩ := Value.setAt_ge v l i (by omega)
    rw [if_neg h', if_neg (by rw [hv]; decide), h2]
    simp only [h1, Prod.mk.injEq, and_true]
    apply Array.toList_inj.1
    simp

theorem tupleExtendSetIndex_null_lt (l : List Value) (i : Nat) (h : i < l.length) :
    tupleExtendSetIndex l.toArray i .null = ((Value.setAt l i .null).toArray, l.length) := by
  unfold tupleExtendSetIndex
  have h' : i < l.toArray.size := by simpa using h
  rw [if_pos h', Value.setAt_lt _ l i h]
  simp

theorem tupleExtendSetIndex_null_ge (l : List Value) (i : Nat) (h : ¬ i < l.length) :
    tupleExtendSetIndex l.toArray i .null = (l.toArray, 0) := by
  unfold tupleExtendSetIndex
  have h' : ¬ i < l.toArray.size := by simpa using h
  have hn : (Value.null == Value.null) = true := by
    show Value.beq _ _ = true
    simp [Value.beq]
  rw [if_neg h', if_pos hn]

theorem Value.int_beq_null (x : IntVal) : (Value.int x == .null) = false := by
  show Value.beq _ _ = false
  simp [Value.beq]
theorem Value.cell_beq_null (x : Cell) : (Value.cell x == .null) = false := by
  show Value.beq _ _ = false
  simp [Value.beq]
theorem Value.slice_beq_null (x : Slice) : (Value.slice x == .null) = false := by
  show Value.beq _ _ = false
  simp [Value.beq]
theorem Value.builder_beq_null (x : Builder) : (Value.builder x == .null) = false := by
  show Value.beq _ _ = false
  simp [Value.beq]
theorem Value.tuple_beq_null (x : Array Value) : (Value.tuple x == .null) = false := by
  show Value.beq _ _ = false
  simp [Value.beq]
theorem Value.cont_beq_null (x : Continuation) : (Value.cont x == .null) = false := by
  show Value.beq _ _ = false
  simp [Value.beq]

end TvmLean

namespace TvmLean.Check

open Lean Meta

/-- The entries of an array written out: a literal, or pushes on one. -/
def arrayEntries? (e : Expr) : (fuel : Nat := 256) → Option (List Expr)
  | 0 => none
  | fuel + 1 => do
    let e := e.consumeMData
    if e.isAppOfArity ``Array.push 3 then return (← arrayEntries? (e.getArg! 1) fuel) ++ [e.getArg! 2]
    if e.isAppOfArity ``Array.empty 1 || e.isAppOfArity ``Array.mkEmpty 2 || e.isAppOfArity ``Array.emptyWithCapacity 2 then return []
    guard (e.isAppOfArity ``List.toArray 2)
    return (← e.appArg!.listLit?).2

/-- The kinds of values that are not null, with what says so. -/
def notNull : List (Name × Name) :=
  [(``Value.int, ``Value.int_beq_null), (``Value.cell, ``Value.cell_beq_null), (``Value.slice, ``Value.slice_beq_null),
   (``Value.builder, ``Value.builder_beq_null), (``Value.tuple, ``Value.tuple_beq_null), (``Value.cont, ``Value.cont_beq_null)]

/-- `tupleExtendSetIndex t i v` for entries known one by one and a value of a known kind: the entries written out, how
many are charged, as a pair, and the proof. -/
def setIndex? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let some l := arrayEntries? (← reduceProjCtors (← instantiateMVars (e.getArg! 0))) | return none
  let some i := (e.getArg! 1).nat? <|> (e.getArg! 1).rawNatLit? | return none
  if i > 255 then return none
  let v := (← whnfR (← instantiateMVars (e.getArg! 2))).consumeMData
  let ty := mkConst ``Value
  let null := mkConst ``Value.null
  let lE ← mkListLit ty l
  let l' := if i < l.length then l.set i v else l ++ List.replicate (i - l.length) null ++ [v]
  let mk (l : List Expr) (n : Nat) : MetaM Expr := do mkAppM ``Prod.mk #[← mkArrayLit ty l, mkNatLit n]
  let out (r pf : Expr) : MetaM (Option (Expr × Expr)) := return some (r, ← mkExpectedTypeHint pf (← mkEq e r))
  if v.isConstOf ``Value.null then
    let lt ← mkAppM ``LT.lt #[mkNatLit i, mkNatLit l.length]
    if i < l.length then
      return ← out (← mk l' l.length) (mkApp3 (mkConst ``tupleExtendSetIndex_null_lt) lE (mkNatLit i) (← mkDecideProof lt))
    return ← out (← mk l 0) (mkApp3 (mkConst ``tupleExtendSetIndex_null_ge) lE (mkNatLit i) (← mkDecideProof (mkNot lt)))
  let some (_, lem) := notNull.find? fun (c, _) => v.isAppOfArity c 1 | return none
  out (← mk l' l'.length) (mkApp4 (mkConst ``tupleExtendSetIndex_toArray) lE (mkNatLit i) v (mkApp (mkConst lem) v.appArg!))

/-- `tupleExtendSetIndex` of entries known one by one (`setIndex?`). -/
simproc [check_run_simp, check_close] globalsSet (tupleExtendSetIndex _ _ _) := fun e => do
  let some (r, pf) ← setIndex? e | return .continue
  return .visit { expr := r, proof? := pf }

/-- The outcome `(.ok (), if 0 < (tupleExtendSetIndex c7 i v).2 then A else B)` of `SETGLOB` (`Spec.setGlob`) with the entries
of `c7` known one by one: the state it leaves, the new `c7` written out, and the proof. -/
def setGlobOutcome? (x : Expr) : MetaM (Option (Expr × Expr)) := do
  unless x.isAppOfArity ``Prod.mk 4 && (x.getArg! 3).isAppOfArity ``ite 5 do return none
  let some e := ((x.getArg! 3).getArg! 1).find? (·.isAppOfArity ``tupleExtendSetIndex 3) | return none
  let some (r, h) ← setIndex? e | return none
  let f := Expr.lam `r (← inferType e) (← kabstract (x.getArg! 3) e) .default
  let y := f.beta #[r]
  let c7 := r.getArg! 2
  let n := r.getArg! 3
  let some k := n.nat? <|> n.rawNatLit? | return none
  let pick := if k > 0 then y.getArg! 3 else y.getArg! 4
  let state := pick.replace fun t =>
    if t.isAppOfArity ``Prod.fst 3 && t.appArg! == r then some c7
    else if t.isAppOfArity ``Prod.snd 3 && t.appArg! == r then some n else none
  let lt ← mkAppM ``LT.lt #[mkNatLit 0, n]
  let h2 ← if k > 0 then mkAppOptM ``if_pos #[y.getArg! 1, y.getArg! 2, ← mkExpectedTypeHint (← mkDecideProof lt) (y.getArg! 1), none, y.getArg! 3, y.getArg! 4]
    else mkAppOptM ``if_neg #[y.getArg! 1, y.getArg! 2, ← mkExpectedTypeHint (← mkDecideProof (mkNot lt)) (mkNot (y.getArg! 1)), none, y.getArg! 3, y.getArg! 4]
  let h1 ← mkEqTrans (← mkExpectedTypeHint (← mkCongrArg f h) (← mkEq (x.getArg! 3) y)) h2
  let z := mkApp x.appFn! state
  return some (z, ← mkExpectedTypeHint (← mkCongrArg x.appFn! h1) (← mkEq x z))

end TvmLean.Check
