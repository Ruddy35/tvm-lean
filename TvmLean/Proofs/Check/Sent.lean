import TvmLean.Proofs.Check.Layout
import TvmLean.Proofs.Tx.Sent

/-!
# Checking rules on the messages a contract sends

A rule on the messages sent is one on `o : Tx.OutMsg` with `Tx.Sent e actions o` (TvmLean/Proofs/Tx/OutMsg.lean): "every
message goes to X" is `∀ o, Tx.Sent e actions o → o.dest = X`. At the end of a path the run knows the action list, action
by action, and the bits of each message as the contract wrote them. `sentCases` takes such a hypothesis apart: the empty
list sends nothing, a list with a `SENDRAWMSG` added sends that message (`Sent.cases_send`) or one of the list, and of a
message with the header contracts write (an internal one without a source, to a standard address) the destination, the
`bounce` flag and the amount are read from its bits (`SentAs.read`). A message with another header keeps `SentAs` as it is.
-/

namespace TvmLean.Check

open Lean Meta Elab Tactic
open TvmLean.Tx

/-- The entries of a closed array `e`, by evaluation (`fuel` of them at most). -/
def closedEntries (e : Expr) : (fuel : Nat := 1100) → MetaM (Option (List Expr)) := fun fuel => do
  let rec go : Nat → Expr → MetaM (Option (List Expr))
    | 0, _ => return none
    | n + 1, l => do
      let l ← whnfD l
      if l.isAppOfArity ``List.nil 1 then return some []
      unless l.isAppOfArity ``List.cons 3 do return none
      let some rest ← go n (l.getArg! 2) | return none
      return some ((← whnfD (l.getArg! 1)) :: rest)
  go fuel (← mkAppM ``Array.toList #[e])

/-- The bits left in a slice written out in the code (`PUSHSLICE`, `STSLICECONST`), stored in a builder: a literal. -/
simproc ↓ [check_close] closedRestBits (Cell.bits (Slice.toCellRemaining _)) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  let some xs ← closedEntries e | return .continue
  let r ← mkArrayLit (mkConst ``Bool) xs
  return .done { expr := r, proof? := some (← mkExpectedTypeHint (← mkEqRefl r) (← mkEq e r)) }

/-- A number written out in the code, of so many bits written out (`STZEROES`, `STU` of a constant: what comes after the destination of a message with no
amount): a literal. -/
simproc_decl closedNatBits (natToBits _ _) := fun e => do
  let some k := (e.getArg! 1).nat? | return .continue
  if k > 1100 || e.hasFVar || e.hasMVar then return .continue
  let some xs ← closedEntries e | return .continue
  let r ← mkArrayLit (mkConst ``Bool) xs
  return .done { expr := r, proof? := some (← mkExpectedTypeHint (← mkEqRefl r) (← mkEq e r)) }

/-- `check_sent_simp [hints] (at h)?`: bits of a message the contract built, in one form (`closeData`,
TvmLean/Proofs/Check/Tactic.lean). -/
syntax "check_sent_simp" " [" Lean.Parser.Tactic.simpArg,* "]" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| check_sent_simp [$args,*] $[$loc]?) => `(tactic| simp only [Builder.finalize, Builder.storeBits, Builder.empty,
    Array.empty_append, Array.append_empty, Array.append_assoc, Array.push_empty, Int.toNat_natCast,
    List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ,
    natToBits_size, twosBits_size, Nat.reducePow, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, Nat.reduceMul,
    List.size_toArray, List.length_cons, List.length_nil, Nat.reduceLeDiff, Nat.reduceLT, closedNatBits, check_close, $args,*] $[$loc]?)

/-- The amount `STGRAMS` stored, read. -/
theorem bits_coins (x : Nat) : bitsToNat (natToBits x ((natLenBits x + 7) / 8 * 8)) = x := by
  refine bitsToNat_natToBits_of_lt (Nat.lt_of_lt_of_le (Contracts.Storage.lt_two_pow_natLenBits x) ?_)
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A hypothesis `hs : SentAs e mode msg o` read: the header of `msg` proved to be as `SentAs.read` asks, and what it says of
`o` in place of `hs`. Fails if the header is another one. -/
syntax (name := sentRead) "check_sent_read " ident " [" Lean.Parser.Tactic.simpArg,* "]" : tactic
macro_rules
  | `(tactic| check_sent_read $hs [$args,*]) => do
    let hx := mkIdent `hexternal
    let hb := mkIdent `hbounce
    let hd := mkIdent `hdest
    let v := mkIdent `amount
    let len := mkIdent `len
    let hl := mkIdent `hlen
    let hv := mkIdent `hamount
    let hval := mkIdent `hvalue
    `(tactic| (
      -- (bits of numbers written in the code, the tag of an address `store_uint(4, 3)`: decided)
      have hr := SentAs.read $hs (by first | (check_sent_simp [$args,*] <;> decide) | rfl)
        (by first | (check_sent_simp [$args,*] <;> decide) | rfl)
        (by first | (check_sent_simp [$args,*] <;> first | with_reducible assumption | decide) | rfl)
      clear $hs
      obtain ⟨$hx, $hb, $hd, $len, $v, $hl, $hv, $hval⟩ := hr
      try check_sent_simp [$args,*] at $hb:ident
      try check_sent_simp [$args,*] at $hd:ident
      try check_sent_simp [$args,*] at $hl:ident
      -- the length of the amount is one of 4 bits, the amount one of that length
      try rw [bitsToNat_natToBits_of_lt (by first | with_reducible assumption | decide | check_omega_rel | omega)] at $hl:ident
      try subst $hl:ident
      try check_sent_simp [$args,*] at $hv:ident
      try rw [bits_coins] at $hv:ident
      try simp only [ValueAs, Nat.reduceMod, Nat.reduceAnd, Nat.zero_and, ne_eq, not_true_eq_false, not_false_eq_true,
        true_implies, false_implies, reduceCtorEq, true_and, and_true] at $hval:ident))

/-- Bits the code stored as a standard address: their number and their tag. -/
theorem stdBits_of {b : BitString} (h : isValidStdMsgAddr (Slice.ofCell (Cell.mkOrdinary b #[])) = true) :
    b.size = 267 ∧ b.extract 0 3 = #[true, false, false] := by
  rw [TvmLean.Spec.isValidStdMsgAddr_ofCell] at h
  exact ⟨h.1, h.2⟩

/-- What the path knows of an address given by a variable (the sender, a destination read from the message) that the code
stored as a standard one: its size and its tag as hypotheses, so that a message with it in its header is read. -/
def addrFacts (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  let mut seen : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
    unless b.isConstOf ``Bool.true && a.isAppOfArity ``isValidStdMsgAddr 1 do continue
    let some x := a.find? fun x => x.isAppOfArity ``Cell.mkOrdinary 2 && (x.getArg! 0).isFVar | continue
    let v := x.getArg! 0
    if seen.contains v then continue
    seen := seen.push v
    let pf ← try mkAppM ``stdBits_of #[d.toExpr] catch _ => continue
    let some (n, t) := (← instantiateMVars (← inferType pf)).and? | continue
    let gs ← g.assertHypotheses #[{ userName := `haddrSize, type := n, value := ← mkAppM ``And.left #[pf] },
      { userName := `haddrTag, type := t, value := ← mkAppM ``And.right #[pf] }]
    g := gs.2
  return g

/-- The hypothesis `h : Sent e c5 o` of the goal `g`, `c5` an action list the run knows, by the action that sends `o`. -/
partial def sentCases (g : MVarId) (h : FVarId) (args : Array Syntax) : TacticM (List MVarId) := g.withContext do
  let ty ← instantiateMVars (← h.getType)
  unless ty.isAppOfArity ``Tx.Sent 3 do return [g]
  let c5 ← whnfR (← projTerm (ty.getArg! 1))
  if c5.isConstOf ``Cell.empty then
    let ty' := mkApp3 (mkConst ``Tx.Sent) (ty.getArg! 0) (mkConst ``Cell.empty) (ty.getArg! 2)
    let no ← mkAppOptM ``Tx.not_sent_empty #[ty.getArg! 0, ty.getArg! 2]
    g.assign (← mkAppOptM ``absurd #[ty', ← g.getType, ← mkExpectedTypeHint (mkFVar h) ty', no])
    return []
  let args' : Syntax.TSepArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase,
    `Lean.Parser.Tactic.simpLemma] "," := ⟨args⟩
  let list (lem : Name) : TacticM (MVarId × FVarId) := do
    let ty' := mkApp3 (mkConst ``Tx.Sent) (ty.getArg! 0) c5 (ty.getArg! 2)
    let pf ← mkAppM lem #[← mkExpectedTypeHint (mkFVar h) ty']
    let (h', g') ← (← g.assert `hsent (← instantiateMVars (← inferType pf)) pf).intro1P
    return (← g'.tryClear h, h')
  if c5.isAppOfArity ``TvmLean.OutAction.reserve 3 then
    let (g', h') ← list ``Tx.Sent.cases_reserve
    return ← sentCases g' h' args
  if c5.isAppOfArity ``TvmLean.OutAction.reserveExtra 4 then
    let (g', h') ← list ``Tx.Sent.cases_reserveExtra
    return ← sentCases g' h' args
  if c5.isAppOfArity ``TvmLean.OutAction.setCode 2 then
    let (g', h') ← list ``Tx.Sent.cases_setCode
    return ← sentCases g' h' args
  if c5.isAppOfArity ``TvmLean.OutAction.sendMsg 3 then
    let (g', h') ← list ``Tx.Sent.cases_send
    let mut out := []
    let cs ← g'.cases h' #[{ varNames := [`hsent] }, { varNames := [`hsent] }]
    let some first := cs[0]? | return [g']
    let some rest := cs[1]? | return [g']
    let hs := mkIdent `hsent
    out := out ++ (← match ← tryTac first.mvarId (← `(tactic| check_sent_read $hs [$args',*])) 200000 with
      | some gs => pure gs
      | none => do
        -- with `check.progress`: the message whose header is not read
        first.mvarId.withContext do
          let msg := (c5.getArg! 2)
          progressLine s!"  a message sent whose header is not read: {(toString (← ppExpr msg)).take 2000}"
        pure [first.mvarId])
    return out ++ (← sentCases rest.mvarId rest.fields[0]!.fvarId! args)
  return [g]

end TvmLean.Check
