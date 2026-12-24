import TvmLean.Proofs.Check.Rules
import TvmLean.Proofs.Check.StandardAttr
import TvmLean.Proofs.Layout.MsgAddr
import TvmLean.Proofs.Check.MapReport
import TvmLean.Proofs.Tx.Standard
import TvmLean.Proofs.Tx.OneSend

/-!
# Checking the rules for any contract

The rules of TvmLean/Proofs/Tx/Standard.lean at the end of a path: `check_standard` writes one out for its literal lists of
places in the data (`standardRules`), then it is proved as any other (`proveRule`, TvmLean/Proofs/Check/Rules.lean).

`Probe` is the rule that holds of everything: at the end of a path it prints, for `contract-check --standard` to read, a
line `[probe] JSON` with what the path is (its conditions and actions in words, TvmLean/Proofs/Check/MapReport.lean) and
which rules hold of it with which places: the fields of the data it knows and those it keeps, the keys the message is
signed with, the counters it carries that grow, the addresses of the data the sender is, where its messages go. A place is
tried by proving the rule for it, so what the line says holds is true of its path; what it does not say was not tried or not
shown. The rules chosen from these lines are proved apart: nothing rests on the probe.
-/

namespace TvmLean.Check

open Lean Meta Elab Tactic
open TvmLean.Tx

deriving instance ToExpr for Tx.Part
deriving instance ToExpr for Tx.Place
deriving instance ToExpr for Tx.SigPlace
deriving instance ToExpr for Tx.InitPart
deriving instance ToExpr for Tx.Who

/-- The half of `CounterGuard` that the probe tries first: the message carries the counter. -/
def _root_.TvmLean.Tx.CounterSeen (s : Place) (w q : Nat) (e : Env) (old _new _actions : Cell) : Prop :=
  bitsToNat ((e.body.advanceBits q).readBits w) = s.num old

/-- The rules `check_standard` writes out. -/
def standardRules : Array Name := #[``Tx.ExternalSigned, ``Tx.CounterGuard, ``Tx.FieldKept, ``Tx.RestKept, ``Tx.DataKept,
  ``Tx.SendsBy, ``Tx.SendsTo, ``Tx.SendsBack, ``Tx.SendsWithin, ``Tx.SendsOnce, ``Tx.CodeBy, ``Tx.Authorised, ``Tx.CounterSeen, ``Tx.Counted, ``Tx.InsideGuard]

theorem natLenBits_le {n k : Nat} (h : n < 2 ^ k) : natLenBits n ≤ k := by
  unfold natLenBits
  split
  · exact Nat.zero_le _
  · rename_i h0
    exact (Nat.log2_lt (by simpa using h0)).2 h

theorem readBits_size_le (s : Slice) (n : Nat) : (s.readBits n).size ≤ n := by
  simp only [Slice.readBits, Array.size_extract]
  omega

theorem bitsToNat_readBits_lt (s : Slice) (n : Nat) : bitsToNat (s.readBits n) < 2 ^ n :=
  Nat.lt_of_lt_of_le (bitsToNat_lt_pow _) (Nat.pow_le_pow_right (by decide) (readBits_size_le s n))

/-- The length in bytes of an amount read by `LDGRAMS` fits its 4 bits when it is stored again. -/
theorem coinsLen_lt (s s2 : Slice) :
    (natLenBits (bitsToNat (s.readBits (bitsToNat (s2.readBits 4) * 8))) + 7) / 8 < 2 ^ 4 := by
  have h1 := bitsToNat_readBits_lt s2 4
  have h2 := natLenBits_le (bitsToNat_readBits_lt s (bitsToNat (s2.readBits 4) * 8))
  omega

/-- A bound `x < m` of the context with `m ≤ 2 ^ n`, both literals: the proof of `x < 2 ^ n`. -/
def boundOf? (x : Expr) (n : Nat) : MetaM (Option Expr) := do
  if let some k := x.nat? then
    unless k < 2 ^ n do return none
    return some (← mkDecideProof (← mkAppM ``LT.lt #[x, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit n]]))
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``LT.lt 4 && ty.getArg! 2 == x do continue
    let some m := (ty.getArg! 3).nat? | continue
    unless m ≤ 2 ^ n do continue
    let goal ← mkAppM ``LT.lt #[x, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit n]]
    let le ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit m, mkNatLit (2 ^ n)])
    let lt ← mkAppM ``Nat.lt_of_lt_of_le #[d.toExpr, le]
    return some (← mkExpectedTypeHint lt goal)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    -- `¬m ≤ x`, as a failed check of the code leaves it
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Not 1 && ty.appArg!.isAppOfArity ``LE.le 4 && ty.appArg!.getArg! 3 == x do continue
    let some m := (ty.appArg!.getArg! 2).nat? | continue
    unless m ≤ 2 ^ n do continue
    let goal ← mkAppM ``LT.lt #[x, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit n]]
    let le ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit m, mkNatLit (2 ^ n)])
    let lt ← mkAppM ``Nat.lt_of_lt_of_le #[← mkAppM ``Nat.lt_of_not_le #[d.toExpr], le]
    return some (← mkExpectedTypeHint lt goal)
  -- the length of an amount read from bits
  if n == 4 && x.isAppOfArity ``HDiv.hDiv 6 then
    if let some y := x.find? fun y => y.isAppOfArity ``natLenBits 1 && y.appArg!.isAppOfArity ``bitsToNat 1 then
      let r := y.appArg!.appArg!
      if r.isAppOfArity ``Slice.readBits 2 then
        if let some r2 := (r.getArg! 1).find? (·.isAppOfArity ``Slice.readBits 2) then
          let pf ← mkAppM ``coinsLen_lt #[r.getArg! 0, r2.getArg! 0]
          let goal ← mkAppM ``LT.lt #[x, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit n]]
          if ← withReducible (isDefEq (← inferType pf) goal) then return some pf
  return none

/-- The number a field of the data holds, read: `bitsToNat (natToBits x n)` is `x` when the path knows `x` fits. -/
simproc fieldNumber (bitsToNat (natToBits _ _)) := fun e => do
  let x := e.appArg!.appFn!.appArg!
  let some n := e.appArg!.appArg!.nat? | return .continue
  let some h ← boundOf? x n | return .continue
  return .done { expr := x, proof? := some (← mkAppM ``bitsToNat_natToBits_of_lt #[h]) }

section

/-! The definitions that go by cases, case by case (by their equations `simp` makes the splitters of the matches anew in every
module and at every use). -/

variable {n q i : Nat} {c a b : Cell} {p : Nat} {k : Part} {l : List Part} {body : Slice} {e : Env} {old : Cell} {s key : Place} {sig : SigPlace}

@[standard_rule] theorem size_bits : Part.size c p (.bits n) = n := rfl
@[standard_rule] theorem size_coins : Part.size c p .coins = 4 + 8 * bitsToNat (c.bits.extract p (p + 4)) := rfl
@[standard_rule] theorem size_optAddr : Part.size c p .optAddr = if c.bits.extract p (p + 2) = #[false, false] then 2 else 267 := rfl
@[standard_rule] theorem size_msgAddr : Part.size c p .msgAddr = msgAddrSize c p := rfl
@[standard_rule] theorem endOf_nil : endOf c [] p = p := rfl
@[standard_rule] theorem endOf_cons : endOf c (k :: l) p = endOf c l (p + k.size c p) := rfl
@[standard_rule] theorem same_bits : Place.Same ⟨l, .bits n⟩ a b = (Place.get ⟨l, .bits n⟩ a = Place.get ⟨l, .bits n⟩ b) := rfl
@[standard_rule] theorem same_coins : Place.Same ⟨l, .coins⟩ a b = (Place.amount ⟨l, .coins⟩ a = Place.amount ⟨l, .coins⟩ b) := rfl
@[standard_rule] theorem same_optAddr : Place.Same ⟨l, .optAddr⟩ a b = (Place.get ⟨l, .optAddr⟩ a = Place.get ⟨l, .optAddr⟩ b) := rfl
@[standard_rule] theorem same_msgAddr : Place.Same ⟨l, .msgAddr⟩ a b = (Place.get ⟨l, .msgAddr⟩ a = Place.get ⟨l, .msgAddr⟩ b) := rfl
@[standard_rule] theorem sigBits_after : SigPlace.bits body (.after q) = (body.advanceBits q).readBits 512 := rfl
@[standard_rule] theorem sigBits_ref : SigPlace.bits body (.ref q i) = (body.advanceBits q).readBits 512 := rfl
@[standard_rule] theorem sigBits_last : SigPlace.bits body .last = (body.advanceBits (body.bitsRemaining - 512)).readBits 512 := rfl
@[standard_rule] theorem sigCell_after : SigPlace.cell body (.after q) = (body.advanceBits (q + 512)).toCellRemaining := rfl
@[standard_rule] theorem sigCell_ref : SigPlace.cell body (.ref q i) = body.cell.refs[body.refPos + i]! := rfl
@[standard_rule] theorem sigCell_last : SigPlace.cell body .last = Cell.mkOrdinary (body.readBits (body.bitsRemaining - 512))
    (body.cell.refs.extract body.refPos body.cell.refs.size) := rfl
@[standard_rule] theorem is_signer : Who.Is e old (.signer key sig) = ((e.kind = .external ∨ e.kind = .internal) ∧
    chkSignU e.gv (cellHash (sig.cell e.body)) (key.num old) (sig.bits e.body) = true) := rfl
@[standard_rule] theorem is_sender : Who.Is e old (.sender s) = (e.kind = .internal ∧ e.sender = s.get old) := rfl
end

attribute [standard_rule] Tx.ExternalSigned Tx.CounterGuard Tx.CounterSeen Tx.FieldKept Tx.RestKept Tx.DataKept Tx.SendsBy Tx.Counted
  Tx.SendsTo Tx.SendsBack Tx.SendsWithin Tx.CodeBy Tx.Authorised Tx.initCell Tx.Place.num Tx.Place.get Tx.Place.amount
  Tx.Env.sender List.mem_cons List.not_mem_nil or_false false_or exists_eq_left exists_eq_or_imp forall_eq_or_imp forall_eq
  false_and and_false exists_false eq_self not_false_eq_true not_or and_imp Nat.zero_add Nat.add_zero true_and and_true
  or_true true_or

/-! ### Addresses of any form -/

theorem skipMaybeAnycast_mono {s t : Slice} {gv : Nat} (h : s.skipMaybeAnycast gv = .ok t) : s.skipMaybeAnycast 0 = .ok t := by
  unfold Slice.skipMaybeAnycast at h ⊢
  cases hb : s.takeBitsAsNatCellUnd 1 with
  | error e => rw [hb] at h; cases h
  | ok x =>
    rw [hb] at h
    by_cases h0 : x.1 = 0
    · simp only [bind, Except.bind, h0, if_true] at h ⊢; exact h
    · by_cases h1 : gv ≥ 10
      · simp only [bind, Except.bind, h0, h1, if_true, if_false] at h; cases h
      · simp only [bind, Except.bind, h0, h1, if_false] at h ⊢; exact h

theorem skipMessageAddr_mono {s t : Slice} {gv : Nat} (h : s.skipMessageAddr gv = .ok t) : s.skipMessageAddr 0 = .ok t := by
  rw [Layout.skipMessageAddr_eq] at h ⊢
  cases hb : s.takeBitsAsNatCellUnd 2 with
  | error e => rw [hb] at h; cases h
  | ok x =>
    rw [hb] at h
    simp only [bind, Except.bind] at h ⊢
    by_cases h0 : x.1 = 0
    · simpa only [h0, if_true] using h
    by_cases h1 : x.1 = 1
    · simpa only [h0, h1, if_true, if_false] using h
    have any {k : Slice → Except Excno Slice} (h : (x.2.skipMaybeAnycast gv).bind k = .ok t) :
        (x.2.skipMaybeAnycast 0).bind k = .ok t := by
      cases ha : x.2.skipMaybeAnycast gv with
      | error e => rw [ha] at h; cases h
      | ok u => rw [ha] at h; rw [skipMaybeAnycast_mono ha]; exact h
    by_cases h2 : x.1 = 2
    · simp only [h2, if_true] at h ⊢
      exact any h
    by_cases h3 : x.1 = 3
    · by_cases hv : gv ≥ 10
      · simp only [h3, hv, if_true] at h; cases h
      · simp only [h3, hv, if_true, if_false] at h ⊢
        exact any h
    · simp only [h0, h1, h2, h3, if_false] at h; cases h

/-- The size of an address the run knows, where it is. -/
theorem msgAddrSize_at {c : Cell} {before a rest : BitString} {gv p : Nat} (hc : c.bits = before ++ (a ++ rest))
    (hp : p = before.size) (h : Layout.MsgAddrOk gv a) : msgAddrSize c p = a.size := by
  subst hp
  have h1 := h c before.size 0 (by rw [hc]; simp) (by rw [hc]; simp)
  unfold msgAddrSize
  rw [skipMessageAddr_mono h1]
  simp

/-- What says that the bits `a` are an address: a fact of the path, or their form. -/
def msgAddrFact? (a : Expr) : MetaM (Option Expr) := do
  if a.isAppOfArity ``Layout.Addr.bits 1 then return some (← mkAppM ``Layout.Addr.msgAddrOk #[a.appArg!, mkNatLit 0])
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Layout.MsgAddrOk 2 && t.appArg! == a then return some d.toExpr
    -- (a field of the form of the data)
    if t.isAppOfArity ``Contracts.Storage.MsgAddr.Valid 1 && t.appArg! == a then
      return some (← mkAppM ``Layout.MsgAddrOk.of_valid #[d.toExpr, mkNatLit 0])
  return none

/-- The parts of a concatenation, in order. -/
def flatParts (e : Expr) : (fuel : Nat := 256) → Array Expr
  | 0 => #[e]
  | n + 1 =>
    if e.isAppOfArity ``HAppend.hAppend 6 then flatParts (e.getArg! 4) n ++ flatParts (e.getArg! 5) n else #[e]

theorem split_leaf (a : BitString) : a = #[] ++ (a ++ #[]) := by simp
theorem split_left {l b a t : BitString} (r : BitString) (h : l = b ++ (a ++ t)) : l ++ r = b ++ (a ++ (t ++ r)) := by
  subst h; simp only [Array.append_assoc]
theorem split_right {r b a t : BitString} (l : BitString) (h : r = b ++ (a ++ t)) : l ++ r = (l ++ b) ++ (a ++ t) := by
  subst h; simp only [Array.append_assoc]

/-- The concatenation `e` as `before ++ (a ++ rest)`, `a` its part `i` (`flatParts`): `before` and the proof. -/
def splitPart (e : Expr) (i : Nat) : (fuel : Nat := 256) → MetaM (Expr × Expr)
  | 0 => throwError "splitPart"
  | n + 1 => do
    if e.isAppOfArity ``HAppend.hAppend 6 then
      let l := e.getArg! 4
      let r := e.getArg! 5
      let k := (flatParts l n).size
      if i < k then
        let (b, h) ← splitPart l i n
        return (b, ← mkAppM ``split_left #[r, h])
      let (b, h) ← splitPart r (i - k) n
      return (← mkAppM ``HAppend.hAppend #[l, b], ← mkAppM ``split_right #[l, h])
    return (← mkArrayLit (mkConst ``Bool) [], ← mkAppM ``split_leaf #[e])

/-- `msgAddrSize c p` where the run knows the bits of `c` as parts, one of them, at the bit `p`, an address. -/
simproc_decl msgAddrKnown (msgAddrSize _ _) := fun e => do
  let c := e.appFn!.appArg!
  let p := e.appArg!
  let some (bits, pf) ← partsOf? c false | return .continue
  let ps := flatParts bits
  let at' ← linOf p
  let mut n : Lin := {}
  for i in [0:ps.size] do
    if n.beq at' then
      let some h ← msgAddrFact? ps[i]! | return .continue
      let (before, hc) ← splitPart bits i
      let (size, hsize) ← sizeOf before
      let hp ← mkEqTrans (← linEq p size) (← mkEqSymm hsize)
      let r ← mkAppM ``msgAddrSize_at #[← mkEqTrans pf hc, hp, h]
      return .done { expr := ← mkAppM ``Array.size #[ps[i]!], proof? := some r }
    n := n.add (← linOf (← sizeOf ps[i]!).1)
  return .continue

/-- A rule of `standardRules` written out: the places one by one, what is at them in the data the run knows. -/
macro "check_standard" : tactic => `(tactic| simp only [standard_rule, reduceIte, Nat.reduceAdd, Nat.reduceSub, reduceCtorEq, msgAddrKnown, fieldNumber, check_close])

/-- What is left of a slice, stored in an empty builder. -/
@[check_close] theorem mkOrdinary_toCellRemaining (s : Slice) :
    Cell.mkOrdinary s.toCellRemaining.bits s.toCellRemaining.refs = s.toCellRemaining := rfl

/-- The amount `STGRAMS` stored, read as `Place.amount` does. -/
@[check_close] theorem amount_stored (x : Nat) :
    bitsToNat (natToBits x ((natLenBits x + 7) / 8 * 8)) = x := bits_coins x

/-- An action list of messages and reserves installs no code. -/
theorem _root_.TvmLean.Tx.codeBy_of_safe {who : List Who} {e : Env} {old new acts : Cell} (h : SafeActs acts) :
    CodeBy who e old new acts := fun ⟨c, hc⟩ => (h.noSetCode c hc).elim

theorem _root_.TvmLean.Tx.codeBy_of_authorised {who : List Who} {e : Env} {old new acts : Cell}
    (h : Authorised who e old) : CodeBy who e old new acts := fun _ => h

theorem tail_of {src l r : BitString} (hr : r.size = 256) (h : src = l ++ r) (hl : l.size = 11) : src.extract 11 267 = r := by
  subst h
  exact Layout.cut_drop (i' := 0) (j' := 256) hl rfl rfl (Layout.cut_all hr (Nat.le_refl _))

theorem account_of {src l : BitString} {H : Nat} (h : src = l ++ natToBits H 256) (hl : l.size = 11) :
    src.extract 11 267 = natToBits H 256 := tail_of (natToBits_size H 256) h hl

/-- The entries of an array written with `#[...]` and `push`. -/
def arrayEntries? : (fuel : Nat) → Expr → Option (List Expr)
  | 0, _ => none
  | n + 1, e =>
    if e.isAppOfArity ``Array.push 3 then do return (← arrayEntries? n (e.getArg! 1)) ++ [e.getArg! 2]
    else if e.isAppOfArity ``List.toArray 2 then e.appArg!.listLit?.map (·.2)
    else if e.isAppOfArity ``Array.empty 1 then some [] else none

/-! ### The sender in the message cell -/

/-- The address after the four flags of an internal message is the sender of the environment. -/
theorem sender_is {msg : Cell} {info : IntMsgInfo} {before a rest : BitString} {gv : Nat} (h : IntHeader msg info)
    (hb : msg.bits = before ++ (a ++ rest)) (h4 : before.size = 4) (ha : Layout.MsgAddrOk gv a) : info.src = a := by
  obtain ⟨_, _, h1, h2⟩ := h.read
  have hx : msg.bits.extract 4 (4 + a.size) = a := by rw [hb, ← h4]; simp
  have hs := ha msg 4 0 hx (by rw [hb]; simp; omega)
  have hn : info.src.size = a.size := by
    rcases h2 gv with h | h <;> rw [hs] at h
    · simp only [Except.ok.injEq, Slice.mk.injEq] at h; omega
    · cases h
  rw [← h1, hn, hx]

/-- The sender of the environment written as the run read it in the message cell, if it did: one variable for both. -/
def headerSender (g : MVarId) : MetaM MVarId := g.withContext do
  if (← getLCtx).any fun d => d.userName.eraseMacroScopes == `hsender then return g
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``IntHeader 2 do continue
    let src ← projTerm (mkApp (mkConst ``IntMsgInfo.src) (ty.getArg! 1))
    unless src.isFVar do return g
    let some (bits, pf) ← partsOf? (ty.getArg! 0) false | return g
    let ps := flatParts bits
    let mut n : Lin := {}
    for i in [0:ps.size] do
      if n.beq { const := 4 } then
        let a := ps[i]!
        if a == src then return g
        let some ha ← msgAddrFact? a | return g
        let (before, hc) ← splitPart bits i
        let (size, hsize) ← sizeOf before
        let h4 ← mkEqTrans hsize (← linEq size (mkNatLit 4))
        let pf ← mkExpectedTypeHint (← mkAppM ``sender_is #[d.toExpr, ← mkEqTrans pf hc, h4, ha]) (← mkEq src a)
        let (h, g') ← (← g.assert `hsender (← mkEq src a) pf).intro1P
        return ← try subst g' h catch _ => pure g'
      n := n.add (← linOf (← sizeOf ps[i]!).1)
    return g
  return g

/-! ### A contract deployed with a code of the data -/

theorem isAddr_of {gv : Nat} {a : BitString} (h : Layout.MsgAddrOk gv a) :
    ∃ gv, Slice.skipMessageAddr ⟨Cell.mkOrdinary a #[], 0, 0⟩ gv = .ok ⟨Cell.mkOrdinary a #[], a.size, 0⟩ :=
  ⟨gv, by simpa using h (Cell.mkOrdinary a #[]) 0 0 (by simp [Cell.mkOrdinary]) (by simp [Cell.mkOrdinary])⟩

theorem ofCell_rest_bits (c : Cell) : (Slice.ofCell c).toCellRemaining.bits = c.bits := by
  simp [Slice.ofCell, Slice.toCellRemaining, Cell.mkOrdinary]

theorem initBits_nil {e : Env} {old : Cell} : InitBits e old [] #[] := rfl
theorem initBits_cons {e : Env} {old : Cell} {p : InitPart} {l : List InitPart} {x r : BitString} (h : p.Is e old x)
    (hr : InitBits e old l r) : InitBits e old (p :: l) (x ++ r) := ⟨x, r, rfl, h, hr⟩

theorem initCell_eq {b : BitString} {r : Array Cell} {code code' : Cell} {bits bits' : BitString} {refs : Array Cell}
    (hb : b = #[false, false, true, true, false]) (hr : r = #[code, Cell.mkOrdinary bits refs]) (hc : code = code') (h : bits = bits') :
    natToBits (cellHash (Cell.mkOrdinary b r)) 256 = natToBits (cellHash (Tx.initCell code' (Cell.mkOrdinary bits' refs))) 256 := by
  subst hb hr hc h; rfl

theorem sibling_of {e : Env} {old data : Cell} {i : Nat} {parts : List InitPart} {refs : List (Option Nat)} {X : BitString}
    (hk : e.kind = .internal) (h1 : e.sender.extract 11 267 = X) (h2 : X = natToBits (cellHash (Tx.initCell old.refs[i]! data)) 256)
    (h3 : InitBits e old parts data.bits) (h4 : InitRefs old refs data.refs.toList) : Who.Is e old (.sibling i parts refs) :=
  ⟨hk, data, h3, h4, h1.trans h2⟩

theorem bits_assoc (a b c : BitString) : (a ++ b) ++ c = a ++ (b ++ c) := Array.append_assoc
theorem bits_empty (a : BitString) : a ++ #[] = a := Array.append_empty

/-- `e ++ tail` with its parts joined from the right: the term and the proof. -/
def rightAssoc (e tail : Expr) : (fuel : Nat := 256) → MetaM (Expr × Expr)
  | 0 => throwError "rightAssoc"
  | n + 1 => do
    if e.isAppOfArity ``HAppend.hAppend 6 then
      let l := e.getArg! 4
      let r := e.getArg! 5
      let (r', hr) ← rightAssoc r tail n
      let (l', hl) ← rightAssoc l r' n
      let f ← withLocalDeclD `x (← inferType tail) fun x => do mkLambdaFVars #[x] (← mkAppM ``HAppend.hAppend #[l, x])
      return (l', ← mkEqTrans (mkAppN (mkConst ``bits_assoc) #[l, r, tail]) (← mkEqTrans (← mkCongrArg f hr) hl))
    let t ← mkAppM ``HAppend.hAppend #[e, tail]
    return (t, ← mkEqRefl t)

/-- The cell `StateInit` of the address the contract compared the sender `src` with: the proof of `src.extract 11 267 =
natToBits (cellHash C) 256`, `C`, its code and its data. -/
def initOf? (src : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
    let (t, flip) ← if a == src then pure (b, false) else if b == src then pure (a, true) else continue
    unless t.isAppOfArity ``HAppend.hAppend 6 && (t.getArg! 5).isAppOfArity ``natToBits 2 do continue
    let some H := (t.getArg! 5).find? (·.isAppOfArity ``cellHash 1) | continue
    let C := H.appArg!
    unless C.isAppOfArity ``Cell.mkOrdinary 2 do continue
    let some bs ← closedEntries (C.getArg! 0) 8 | continue
    unless bs.map (·.isConstOf ``Bool.true) == [false, false, true, true, false] do continue
    let some [code, data] := arrayEntries? 8 (C.getArg! 1) | continue
    let pf ← try
        let h ← if flip then mkEqSymm d.toExpr else pure d.toExpr
        let hl ← mkDecideProof (← mkEq (← mkAppM ``Array.size #[t.getArg! 4]) (mkNatLit 11))
        mkAppM ``account_of #[h, hl]
      catch _ => continue
    return some (pf, C, code, data)
  return none

/-- What the part `f` of the data of a contract to deploy is, by the environment `e` and the fields of the data here (each its
place and its bits). -/
def initPart? (e : Expr) (fields : Array (Tx.Place × Expr)) (f : Expr) : MetaM (Option Tx.InitPart) := do
  unless f.hasFVar || f.hasMVar do
    let some bs ← closedEntries f 300 | return none
    return some (.lit (bs.map (·.isConstOf ``Bool.true)))
  let me ← envReduce (← mkAppM ``Env.myAddr #[e])
  if f == mkApp (mkConst ``Cell.bits) me || f == (← mkAppM ``Cell.bits #[← mkAppM ``Slice.toCellRemaining #[← mkAppM ``Slice.ofCell #[me]]]) then
    return some .me
  if let some (s, _) := fields.find? (·.2 == f) then return some (.field s)
  if (← msgAddrFact? f).isSome then return some .addr
  let n ← linOf (← sizeOf f).1
  return if n.terms.isEmpty then some (.any n.const) else none

/-- A proof that the message is of `w`, a `.sibling i parts refs`, by the data `old`, from what the path knows. -/
def proveSibling (e old w : Expr) (args : Array Syntax) : TacticM (Option Expr) := do
  let src ← envReduce (← mkAppM ``Env.sender #[e])
  let some (pf, C, code, data) ← initOf? src | return none
  unless data.isAppOfArity ``Cell.mkOrdinary 2 do return none
  let s ← saveState
  try
    let some (_, ps) := (w.getArg! 1).listLit? | throwError "the parts"
    let some (_, rs) := (w.getArg! 2).listLit? | throwError "the references"
    let bits := data.getArg! 0
    let fs := (flatParts bits).toList
    unless fs.length == ps.length do throwError "another number of parts"
    let none' ← mkArrayLit (mkConst ``Bool) []
    let (_, hassoc) ← rightAssoc bits none'
    let hassoc ← mkEqTrans (← mkEqSymm (mkApp (mkConst ``bits_empty) bits)) hassoc
    let me ← envReduce (← mkAppM ``Env.myAddr #[e])
    let piece (p f : Expr) : TacticM Expr := do
      let is := mkApp4 (mkConst ``InitPart.Is) e old p f
      if p.isAppOfArity ``InitPart.lit 1 then
        return ← mkExpectedTypeHint (← mkDecideProof (← mkEq f (← mkAppM ``List.toArray #[p.appArg!]))) is
      if p.isConstOf ``InitPart.me then
        if f == mkApp (mkConst ``Cell.bits) me then return ← mkExpectedTypeHint (← mkEqRefl f) is
        return ← mkExpectedTypeHint (← mkAppM ``ofCell_rest_bits #[me]) is
      if p.isConstOf ``InitPart.addr then
        let some h ← msgAddrFact? f | throwError "not known an address: {f}"
        return ← mkExpectedTypeHint (← mkAppM ``isAddr_of #[h]) is
      if p.isAppOfArity ``InitPart.any 1 then
        let (n, h) ← sizeOf f
        return ← mkExpectedTypeHint (← mkEqTrans h (← linEq n p.appArg!)) is
      -- a field of the data here
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq f (mkApp2 (mkConst ``Place.get) p.appArg! old))
      let some gs ← tryTac m.mvarId! (← `(tactic| check_standard)) 200000 | throwError "not known a field: {f}"
      for g in gs do unless (← proveRule args #[] 8 g).isEmpty do throwError "not the field: {f}"
      mkExpectedTypeHint (← instantiateMVars m) is
    let mut hbits := mkApp2 (mkConst ``initBits_nil) e old
    for (p, f) in (ps.zip fs).reverse do hbits ← mkAppM ``initBits_cons #[← piece p f, hbits]
    -- the references, by those the run knows of the data here
    let known ← partsOf? old true
    let oldRef (j : Expr) : MetaM Expr := do mkAppM ``GetElem?.getElem! #[mkApp (mkConst ``Cell.refs) old, j]
    let refIs (c j : Expr) : MetaM Expr := do
      let want ← mkEq c (← oldRef j)
      let some (_, h) := known | mkExpectedTypeHint (← mkEqRefl c) want
      let f ← withLocalDeclD `x (← mkAppM ``Array #[mkConst ``Cell]) fun x => do mkLambdaFVars #[x] (← mkAppM ``GetElem?.getElem! #[x, j])
      mkExpectedTypeHint (← mkEqSymm (← mkCongrArg f h)) want
    let some entries := arrayEntries? 8 data.appArg! | throwError "the references of the data"
    unless entries.length == rs.length do throwError "another number of references"
    let mut hrefs ← mkEqRefl (← mkListLit (mkConst ``Cell) [])
    for (r, c) in (rs.zip entries).reverse do
      if r.isAppOfArity ``Option.some 2 then hrefs ← mkAppM ``And.intro #[← refIs c r.appArg!, hrefs]
    -- the address
    let hb ← mkDecideProof (← mkEq (C.getArg! 0) (← mkArrayLit (mkConst ``Bool) ([false, false, true, true, false].map toExpr)))
    let hr ← mkExpectedTypeHint (← mkEqRefl (C.getArg! 1)) (← mkEq (C.getArg! 1) (← mkArrayLit (mkConst ``Cell) [code, data]))
    let h2 ← mkAppM ``initCell_eq #[hb, hr, ← refIs code (w.getArg! 0), hassoc]
    let hk ← mkExpectedTypeHint (← mkEqRefl (mkConst ``MsgKind.internal)) (← mkEq (mkApp (mkConst ``Env.kind) e) (mkConst ``MsgKind.internal))
    let pf ← mkExpectedTypeHint pf (← mkEq (← mkAppM ``Array.extract #[← mkAppM ``Env.sender #[e], mkNatLit 11, mkNatLit 267]) (← inferType pf).appArg!)
    let r ← mkAppOptM ``sibling_of #[none, none, none, none, some (w.getArg! 1), some (w.getArg! 2), none, hk, pf, h2, hbits, hrefs]
    let r ← instantiateMVars r
    if r.hasExprMVar then throwError "a part left"
    -- (checked at once, by the kernel)
    let c ← withOptions (Elab.async.set · false) (mkAuxTheorem (mkApp3 (mkConst ``Tx.Who.Is) e old w) r (zetaDelta := true))
    return some c
  catch ex =>
    progressLine s!"  a contract of a code of the data: {(← ex.toMessageData.toString).take 600}"
    s.restore
    return none

/-- What the path knows of the sender in a list of the data: the proof of `Slice.stdAddr (sender) gv = some (wc, account)`, and
that of `Dict.value (some r) key = some v` for a key made of them, `r`, whether the workchain is in the key. -/
def listFacts (src : Expr) : MetaM (Array (Expr × Expr × Expr × Nat)) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
    unless a.isAppOfArity ``Slice.stdAddr 2 && b.isAppOfArity ``Option.some 2 && (a.find? (· == src)).isSome do continue
    let pair := b.appArg!
    unless pair.isAppOfArity ``Prod.mk 4 do continue
    let acc ← mkAppM ``natToBits #[pair.getArg! 3, mkNatLit 256]
    for d' in ← getLCtx do
      if d'.isImplementationDetail then continue
      let some (_, a', b') := (← instantiateMVars d'.type).eq? | continue
      unless a'.isAppOfArity ``Dict.value 2 && b'.isAppOfArity ``Option.some 2 do continue
      let r := a'.getArg! 0
      let key := a'.getArg! 1
      unless r.isAppOfArity ``Option.some 2 do continue
      if key == acc then out := out.push (d.toExpr, d'.toExpr, r.appArg!, 256)
      else if key.isAppOfArity ``HAppend.hAppend 6 && key.getArg! 5 == acc && (key.getArg! 4).isAppOfArity ``twosBits 2 then
        out := out.push (d.toExpr, d'.toExpr, r.appArg!, 264)
  return out

theorem ne_none_of {α : Type} {o : Option α} {v : α} (h : o = some v) : o ≠ none := by rw [h]; exact fun h => nomatch h

theorem refs_append_left {a b : Array Cell} {i : Nat} (h : i < a.size) : (a ++ b)[i]! = a[i]! := by
  rw [getElem!_pos (a ++ b) i (by simp; omega), getElem!_pos a i h]
  exact Array.getElem_append_left h

theorem listed_of {e : Env} {old : Cell} {s : Place} {i n : Nat} {wc : Int} {account : Nat} (hk : e.kind = .internal) (hs : s.get old = #[true])
    (h1 : (Slice.ofCell (Cell.mkOrdinary e.sender #[])).stdAddr e.gv = some (wc, account))
    (h2 : Dict.value (some old.refs[i]!) (if n = 264 then twosBits wc 8 ++ natToBits account 256 else natToBits account 256) ≠ none) :
    Who.Is e old (.listed s i n) := ⟨hk, hs, wc, account, h1, h2⟩

/-- A proof that the message is of `w`, a `.listed s i n`, by the data `old`, from what the path knows. -/
def proveListed (e old w : Expr) (args : Array Syntax) : TacticM (Option Expr) := do
  let src ← envReduce (← mkAppM ``Env.sender #[e])
  let some n ← getNatValue? (w.getArg! 2) | return none
  let s ← saveState
  try
    let some (_, h) ← partsOf? old true | throwError "the references"
    let i := w.getArg! 1
    let there ← mkAppM ``GetElem?.getElem! #[mkApp (mkConst ``Cell.refs) old, i]
    for (hAddr, hVal, r, n') in ← listFacts src do
      unless n' == n do continue
      -- the reference there is the dictionary the sender was found in
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq there r)
      let (hR, g) ← (← m.mvarId!.assert `hrefsOld (← inferType h) h).intro1P
      let hId := mkIdent `hrefsOld
      let g ← g.rename hR `hrefsOld
      let some [] ← tryTac g (← `(tactic| first
        | (rw [$hId:ident]; done) | (rw [$hId:ident, refs_append_left (by simp)]; rfl) | (rw [$hId:ident, refs_append_left (by simp)]; done))) 200000 | continue
      let hr ← mkEqSymm (← instantiateMVars m)
      -- the bit that says there is a list
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq (mkApp2 (mkConst ``Place.get) (w.getArg! 0) old) (← mkArrayLit (mkConst ``Bool) [mkConst ``Bool.true]))
      let some gs ← tryTac m.mvarId! (← `(tactic| check_standard)) 200000 | throwError "the bit of the list"
      for g in gs do unless (← proveRule args #[] 8 g).isEmpty do throwError "the bit of the list"
      let val := (← instantiateMVars (← inferType hVal)).appFn!.appArg!
      let motive ← withLocalDeclD `x (mkConst ``Cell) fun x => do
        mkLambdaFVars #[x] (← mkAppM ``Ne #[← mkAppM ``Dict.value #[← mkAppM ``Option.some #[x], val.appArg!], ← mkAppOptM ``Option.none #[mkConst ``Cell]])
      let ne ← mkEqMP (← mkCongrArg motive hr) (← mkAppM ``ne_none_of #[hVal])
      let hk ← mkExpectedTypeHint (← mkEqRefl (mkConst ``MsgKind.internal)) (← mkEq (mkApp (mkConst ``Env.kind) e) (mkConst ``MsgKind.internal))
      let some (_, _, pair) := (← instantiateMVars (← inferType hAddr)).eq? | continue
      let pair := pair.appArg!
      let r ← mkAppOptM ``listed_of #[e, old, w.getArg! 0, i, w.getArg! 2, pair.getArg! 2, pair.getArg! 3, hk, ← instantiateMVars m, hAddr, ne]
      let c ← withOptions (Elab.async.set · false) (mkAuxTheorem (mkApp3 (mkConst ``Tx.Who.Is) e old w) (← instantiateMVars r) (zetaDelta := true))
      return some c
    s.restore
    return none
  catch ex =>
    progressLine s!"  an address of a list: {(← ex.toMessageData.toString).take 600}"
    s.restore
    return none

/-- Every rule of `standardRules` that names who may holds of an authorised message. -/
syntax "check_authorised " ident : tactic
macro_rules
  | `(tactic| check_authorised $h) => `(tactic| first
      | exact $h | exact fun _ => $h | exact Or.inr $h | exact fun _ _ => $h | exact fun _ _ => Or.inl $h)

/-- The rule that holds of everything, for the probe. -/
def _root_.TvmLean.Tx.Probe (_e : Env) (_old _new _actions : Cell) : Prop := True

/-- A field of the data as a path knows it. -/
structure KnownField where
  place : Tx.Place
  /-- its bits as the run knows them -/
  term : Expr
  /-- `num`, `int`, `addr`, `none` (no address), `coins`, `bits`, or the bits of a literal -/
  kind : String

/-- The fields of the data the run knows, `c.bits = f₁ ++ (f₂ ++ ...)`, up to the first whose width is not known: an
address by its bits or by their three parts, an amount by its length and its bytes. -/
def knownFields (c : Expr) : MetaM (Array KnownField) := do
  let some (bits, _) ← partsOf? c false | return #[]
  let ps := flatParts bits
  let mut out : Array KnownField := #[]
  let mut before : Array Tx.Part := #[]
  let mut i := 0
  for _ in [0:ps.size] do
    let some f := ps[i]? | break
    let width (j : Nat) : MetaM Lin := do
      match ps[j]? with
      | some g => linOf (← sizeOf g).1
      | none => return { const := 0 }
    if f.isFVar then
      if (← msgAddrFact? f).isSome then
        out := out.push { place := { after := before.toList, part := .msgAddr }, kind := "addr", term := f }
        before := before.push .msgAddr
        i := i + 1
        continue
    let n ← width i
    unless n.terms.isEmpty do break
    let mut used := 1
    let mut term := f
    let mut part : Tx.Part := .bits n.const
    let mut kind := if f.isAppOfArity ``natToBits 2 then "num" else if f.isAppOfArity ``twosBits 2 then "int" else "bits"
    let lit := Report.bitsLit? f
    if f.isAppOfArity ``Layout.Addr.bits 1 then
      kind := "addr"
    else if lit == some [true, false, false] && (← width (i + 1)).beq { const := 8 } && (← width (i + 2)).beq { const := 256 } then
      part := .bits 267; kind := "addr"; used := 3
      term := ← mkAppM ``HAppend.hAppend #[ps[i + 1]!, ps[i + 2]!]
    else if lit == some [false, false] then
      part := .optAddr; kind := "none"
    else if f.isAppOfArity ``natToBits 2 && n.const == 4 then
      let x := f.getArg! 0
      if (← width (i + 1)).beq ((← linOf x).scale 8) then
        part := .coins; kind := "coins"; used := 2
      -- an amount read whole, its bytes not told apart from what follows
      else if (← getLCtx).any fun d => !d.isImplementationDetail && (d.type.find? fun y =>
          y.isAppOfArity ``HMul.hMul 6 && ((y.getArg! 4 == x && (y.getArg! 5).nat? == some 8) ||
            (y.getArg! 5 == x && (y.getArg! 4).nat? == some 8))).isSome then
        part := .coins; kind := "coins"; used := ps.size
    else if let some bs := lit then kind := String.mk (bs.map fun b => if b then '1' else '0')
    out := out.push { place := { after := before.toList, part }, kind, term }
    before := before.push part
    i := i + used
  return out

/-- Closes a part of a rule at once or not at all: the same on both sides, a fact of the path. -/
def closeQuick : (fuel : Nat) → MVarId → TacticM Bool
  | 0, _ => return false
  | fuel + 1, g => g.withContext do
    let ty ← whnfR (← instantiateMVars (← g.getType))
    if ty.isConstOf ``True then return true
    if ty.isAppOfArity ``And 2 then
      for p in #[ty.getArg! 0, ty.getArg! 1] do
        unless ← closeQuick fuel (← mkFreshExprSyntheticOpaqueMVar p).mvarId! do return false
      return true
    if ty.isAppOfArity ``Or 2 then
      for p in #[ty.getArg! 0, ty.getArg! 1] do
        if ← closeQuick fuel (← mkFreshExprSyntheticOpaqueMVar p).mvarId! then return true
      return false
    for c in #[← `(tactic| with_reducible rfl), ← `(tactic| with_reducible assumption),
        ← `(tactic| (symm; with_reducible assumption))] do
      if ← closeChecked g c 20000 then return true
    return false

/-- Closes an equation of numbers by one of the conditions of the path that speak of a variable of `a` and of `b`, each
written as the rules write slices first. -/
def closeByLinked (g : MVarId) (a b : Expr) : TacticM Bool := g.withContext do
  let vs := (collectFVars {} a).fvarIds
  let bs := (collectFVars {} b).fvarIds.filter fun f => !vs.contains f
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Eq 3 && vs.any ty.containsFVar && ((ty.find? (· == b)).isSome || bs.any ty.containsFVar) do continue
    let (h, g') ← (← g.assert `hlinked ty d.toExpr).intro1P
    let id := mkIdent (← g'.withContext h.getUserName)
    let c ← `(tactic| (
      try simp only [Slice.advanceBits, readBits_eq, nestedExtract, Nat.add_assoc, Nat.reduceAdd, Int.natCast_inj, Int.ofNat_inj,
        beq_iff_eq] at $id:ident ⊢
      first | exact $id | exact Eq.symm $id))
    if ← closeChecked g' c 100000 then return true
  return false

/-- `CounterSeen` for the field `a` of the data and the bits `b` of the message. -/
def closeCounter (a b : Expr) (g : MVarId) : TacticM Bool := do
  if ← closeQuick 8 g then return true
  closeByLinked g a b

/-- Closes what `CounterGuard` says of a path, for the field `a` of the data and the bits `b` of the message: the orders of
numbers by the data's closers, first (the facts of the path take longer to try), the equations by `closeCounter`. -/
def closeGuard (args : Array Syntax) (a b : Expr) : (fuel : Nat) → MVarId → TacticM Bool
  | 0, _ => return false
  | fuel + 1, g => g.withContext do
    let ty ← foldOrder (← whnfR (← instantiateMVars (← g.getType)))
    if ty.isAppOfArity ``And 2 then
      for p in #[ty.getArg! 0, ty.getArg! 1] do
        unless ← closeGuard args a b fuel (← mkFreshExprSyntheticOpaqueMVar p).mvarId! do return false
      return true
    if ty.isForall then
      let (h, g) ← g.intro1P
      if ← closeByAbsurd g h then return true
      return ← closeGuard args a b fuel g
    if ty.isAppOfArity ``Or 2 then
      for p in #[ty.getArg! 1, ty.getArg! 0] do
        let s ← saveState
        if ← closeGuard args a b fuel (← mkFreshExprSyntheticOpaqueMVar p).mvarId! then return true
        s.restore
      return false
    let s ← saveState
    if ty.isAppOf ``LE.le || ty.isAppOf ``LT.lt then
      if (← closeData (← g.replaceTargetDefEq ty) args (deep := false)).isEmpty then return true
    else if ← closeCounter a b g then return true
    s.restore
    return (← proveRule args #[] 32 g).isEmpty

/-- Whether the rule `R e old new actions` (`R` an expression) is shown at the end of the path `g`; with `quick` only if it
is by `closeQuick`: most tries fail, and the closers of `proveRule` take long to. -/
def tryRule (g : MVarId) (R : Expr) (args : Array Syntax) (e old new actions : Expr) (quick : Bool := false)
    (closer? : Option (MVarId → TacticM Bool) := none) : TacticM Bool := g.withContext do
  let s ← saveState
  let t0 ← IO.monoMsNow
  let m ← mkFreshExprSyntheticOpaqueMVar (mkAppN R #[e, old, new, actions]).headBeta
  let close (g : MVarId) : TacticM Bool := do
    if let some c := closer? then c g else if quick then closeQuick 8 g else return (← proveRule args #[] 32 g).isEmpty
  let written ← IO.mkRef t0
  let ok ← withOptions (fun o => check.ruleDeadline.set o (t0 + 15000)) <| try
      let gs? ← tryTac m.mvarId! (← `(tactic| check_rule_prep [])) 200000
      written.set (← IO.monoMsNow)
      match gs? with
      | some gs => gs.allM close
      | none => close m.mvarId!
    catch _ => pure false
  s.restore
  progressLine s!"  tried {((toString (← ppExpr R)).take 90).replace "\n" " "}: {ok} in {(← IO.monoMsNow) - t0} ms, written out in {(← written.get) - t0} ms"
  return ok

/-- Whether a condition of the path speaks of a variable of `a` and of a term that satisfies `b`. -/
def linked (a : Expr) (b : Expr → Bool) : MetaM Bool := do
  let vs := (collectFVars {} a).fvarIds
  if vs.isEmpty then return false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ← isProp ty do continue
    if vs.any ty.containsFVar && (ty.find? b).isSome then return true
  return false

/-- Whether the action list `c5` has a message by its form: `some false` if it has none, `none` if it is not all known. -/
def hasSend? (c5 : Expr) : (fuel : Nat := 300) → MetaM (Option Bool)
  | 0 => return none
  | fuel + 1 => do
    let c5 ← whnfR (← projTerm c5)
    if c5.isConstOf ``Cell.empty then return some false
    if c5.isAppOfArity ``TvmLean.OutAction.sendMsg 3 then return some true
    if c5.isAppOfArity ``TvmLean.OutAction.reserve 3 then return ← hasSend? (c5.getArg! 2) fuel
    if c5.isAppOfArity ``TvmLean.OutAction.reserveExtra 4 then return ← hasSend? (c5.getArg! 2) fuel
    if c5.isAppOfArity ``TvmLean.OutAction.setCode 2 then return ← hasSend? (c5.getArg! 0) fuel
    return none

/-- What the path knows of the bits of the message's body: `(q, w, term)`, `w` bits from the bit `q`: the fields of the
layout the run found (`body = ⟨cell, position, _⟩`, `cell.bits = ... ++ field ++ ...`), or the reads of `body` and of slices
moved forward from it among the conditions. -/
def bodyReads (body : Expr) : MetaM (Array (Nat × Nat × Expr)) := do
  let base ← linOf (← projTerm (mkApp (mkConst ``Slice.bitPos) body))
  let mut out : Array (Nat × Nat × Expr) := #[]
  if body.isAppOfArity ``Slice.mk 3 then
    if let some (bits, _) ← partsOf? (body.getArg! 0) false then
      let mut p : Lin := {}
      for f in flatParts bits do
        let n ← linOf (← sizeOf f).1
        if let some d := p.sub? base then
          unless d.terms.isEmpty && n.terms.isEmpty do break
          out := out.push (d.const, n.const, f)
        p := p.add n
  let reads ← IO.mkRef out
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    ty.forEach fun x => do
      -- bits of a slice cut off from the front of the body
      if x.isAppOfArity ``Array.extract 4 && !x.hasLooseBVars then
        if let (some i, some j) := ((x.getArg! 2).nat?, (x.getArg! 3).nat?) then
          let a := x.getArg! 1
          if a.isAppOfArity ``Array.extract 4 && (← linOf (a.getArg! 2)).beq base && i < j then
            reads.modify fun a => if a.any fun (q', w', _) => q' == i && w' == j - i then a else a.push (i, j - i, x)
      unless x.isAppOfArity ``Slice.readBits 2 && !x.hasLooseBVars do return
      let some w := (x.getArg! 1).nat? | return
      let s := x.getArg! 0
      let q? ← if s == body then pure (some 0) else if s.isAppOfArity ``Slice.mk 3 then do
          match (← linOf (s.getArg! 1)).sub? base with
          | some d => pure (if d.terms.isEmpty then some d.const else none)
          | none => pure none
        else pure none
      if let some q := q? then
        reads.modify fun a => if a.any fun (q', w', _) => q' == q && w' == w then a else a.push (q, w, x)
  reads.get

/-- A hypothesis that says nothing of the path: what the header and the parameters are, the action list. -/
def isPlumbing (ty : Expr) : MetaM Bool := do
  if [``Env.Params, ``Env.WF, ``SafeActs, ``Acts].any ty.isAppOf ||
      (ty.getAppFn.constName?.any fun n => ["IntHeader", "ExtHeader"].contains n.getString!) then return true
  if let some (_, a, b) := ty.eq? then
    if b.isAppOf ``Env.mk || a.isAppOf ``Env.mk then return true
  let lctx ← getLCtx
  return (collectFVars {} ty).fvarIds.any fun f => (lctx.find? f).any fun d => d.userName.eraseMacroScopes == `fuel

/-- The path as `tools/contract-map` reads one (`Report.pathJson`, TvmLean/Proofs/Check/MapReport.lean): its conditions, the
layouts of its cells, the data and the actions it leaves, as trees. -/
def pathTree (id : String) (body old new actions : Expr) : MetaM Json := do
  let mut inputs : Array Expr := #[]
  let mut xs : Array Expr := #[]
  let mut tys : Array Expr := #[]
  let mut c0 : Report.Ctx := {}
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ← isProp ty then
      unless (← isNoise ty) || (← isPlumbing ty) do tys := tys.push ty
      continue
    let n := d.userName.eraseMacroScopes
    if let some (_, j) := Report.envNames.find? (·.1 == n) then
      c0 := { c0 with names := c0.names.insert d.toExpr j }
      inputs := inputs.push d.toExpr
    else if n == `body || n == `msg then inputs := inputs.push d.toExpr
    else xs := xs.push d.toExpr
  let cell := mkConst ``Cell
  -- the data and the body as inputs, each given by an equation
  withLocalDeclsDND #[(`data, mkApp (mkConst ``Option [.zero]) cell), (`body, mkConst ``Slice)] fun ds => do
    let isBody ← mkEq ds[1]! body
    let given := #[← mkEq ds[0]! (← mkAppM ``Option.some #[old])] ++ (if body.isFVar then #[] else #[isBody])
    let inputs := inputs ++ (if body.isFVar then #[ds[0]!] else ds)
    let v ← Report.viewPath inputs xs (given ++ tys) (← mkAppM ``Prod.mk #[new, actions]) c0
    let mut c := v.ctx
    let mut trail : Array Json := #[]
    for ty? in v.conds do
      let some ty := ty? | continue
      if let some (_, a, b) := ty.eq? then
        if let some (x, t) := (Report.defines? c 8 a b).orElse fun _ => Report.defines? c 8 b a then
          c := { c with names := c.names.insert x (Report.nameParams 200 (← Report.term c 64 t)) }
          continue
      trail := trail.push (Json.mkObj [("cond", ← Report.cond c 64 ty), ("raw", toJson (← Report.plain ty 400))])
    for (f, e) in c.written do
      c := { c with same := c.same.push (Report.arr "=" #[f, ← Report.term { c with addrs := #[] } 64 e]) }
    trail := (c.same.map fun s => Json.mkObj [("cond", s), ("raw", toJson "the layouts of the cells")]) ++ trail
    let (new, actions) := if v.body.isAppOfArity ``Prod.mk 4 then (v.body.getArg! 2, v.body.getArg! 3) else (new, actions)
    let outcome := Json.mkObj [("exit", Report.arr "n" #[toJson (0 : Nat)]), ("data", ← Report.cellTree c 64 new),
      ("actions", Json.arr (← Report.actions c 300 actions))]
    return Report.nameParams 200 <| Json.mkObj [("constructor", toJson id), ("kind", toJson "commit"),
      ("pos", toJson ""), ("trail", Json.arr trail), ("layouts", Json.arr v.layouts), ("outcome", outcome)]

def placeJson (s : Tx.Place) : Json :=
  let part : Tx.Part → Json
    | .bits n => toJson n
    | .coins => "coins"
    | .optAddr => "optAddr"
    | .msgAddr => "msgAddr"
  Json.mkObj [("after", Json.arr (s.after.map part).toArray), ("part", part s.part)]

def initPartJson : Tx.InitPart → Json
  | .lit b => Json.mkObj [("lit", toJson (String.mk (b.map fun x => if x then '1' else '0')))]
  | .me => "me"
  | .field s => Json.mkObj [("field", placeJson s)]
  | .addr => "addr"
  | .any n => toJson n

def sigJson : Tx.SigPlace → Json
  | .after q => Json.arr #["after", toJson q]
  | .ref q i => Json.arr #["ref", toJson q, toJson i]
  | .last => Json.arr #["last"]

/-- The paths the probe has asked: by what they leave (the environment, the data before and after, the actions), the
hypotheses of each. -/
initialize probed : IO.Ref (Std.HashMap UInt64 (Array (Std.HashSet UInt64))) ← IO.mkRef {}

/-- Whether a path that leaves the same (`ty`, the goal of the probe) was asked with no hypothesis this one does not have:
whatever held of it holds here. After a `COMMIT` every step that may run out of gas ends such a path. Two hypotheses are not
compared: that the invariant holds of the data left, and the fields read of a cell so far (`c.bits = f₁ ++ (f₂ ++ rest)`),
which a later path has more of. (Nothing rests on it: a path left out is one the rules are chosen without, not proved without.) -/
def askedBefore (ty : Expr) : MetaM Bool := do
  let new := ty.getArg! 2
  let mut facts : Std.HashSet UInt64 := {}
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isApp && t.appArg!.isAppOfArity ``some 2 && t.appArg!.appArg! == new && !t.isAppOf ``Eq then continue
    if let some (_, a, b) := t.eq? then
      if a.isAppOf ``Cell.bits && b.isAppOf ``HAppend.hAppend then continue
    facts := facts.insert t.hash
  let before := (← probed.get).getD ty.hash #[]
  if before.any fun f => f.all facts.contains then return true
  probed.modify (·.insert ty.hash (before.push facts))
  return false

/-- The probe at the end of the path `g`, whose goal is `Probe e old new actions`. -/
def probe (g : MVarId) (args : Array Syntax) : TacticM Unit := do
  let g ← try headerSender g catch ex => do
    progressLine s!"  the sender in the message: {(← ex.toMessageData.toString).take 300}"
    pure g
  g.withContext do
  let ty ← instantiateMVars (← g.getType)
  if ← askedBefore ty then
    progressLine "[probe] again: a path that leaves the same, with all the conditions of one asked"
    return
  let e := ty.getArg! 0
  let old := ty.getArg! 1
  let new := ty.getArg! 2
  let actions := ty.getArg! 3
  let kind ← whnf (← envReduce (← mkAppM ``Env.kind #[e]))
  let body ← envReduce (← mkAppM ``Env.body #[e])
  let fields ← knownFields old
  let noOne := toExpr ([] : List Tx.Who)
  let holds (R : Expr) : TacticM Bool := tryRule g R args e old new actions
  let quick (R : Expr) : TacticM Bool := tryRule g R args e old new actions true
  let auth (who : Tx.Who) : MetaM Expr := do
    let sub := mkApp (mkConst ``Tx.Authorised) (toExpr [who])
    withLocalDeclsD #[(`e, fun _ => pure (mkConst ``Tx.Env)), (`old, fun _ => pure (mkConst ``Cell)),
      (`new, fun _ => pure (mkConst ``Cell)), (`acts, fun _ => pure (mkConst ``Cell))] fun xs =>
      mkLambdaFVars xs (mkApp2 sub xs[0]! xs[1]!)
  let mut o : List (String × Json) := [("kind", toJson (kind.constName?.getD .anonymous |>.getString!))]
  o := o ++ [("fields", Json.arr (fields.map fun f => Json.mkObj [("place", placeJson f.place), ("kind", toJson f.kind)]))]
  -- the data: kept, or which fields of it
  let kept ← quick (mkApp (mkConst ``Tx.DataKept) noOne)
  o := o ++ [("dataKept", toJson kept)]
  let mut keptFields : Array Tx.Place := #[]
  unless kept do
    let mut ks : Array Json := #[]
    for f in fields do
      if ← quick (mkApp2 (mkConst ``Tx.FieldKept) (toExpr f.place) noOne) then
        ks := ks.push (placeJson f.place)
        keptFields := keptFields.push f.place
    let all := match fields.back? with
      | some f => f.place.after ++ [f.place.part]
      | none => []
    let rest ← quick (mkApp2 (mkConst ``Tx.RestKept) (toExpr all) noOne)
    o := o ++ [("kept", Json.arr ks), ("restKept", toJson rest)]
  -- who sent the message
  if kind.isConstOf ``MsgKind.internal then
    let src ← envReduce (← mkAppM ``Env.sender #[e])
    let mut from' : Array Json := #[]
    for f in fields do
      unless f.kind == "addr" do continue
      unless src.hasFVar && (src == f.term || (← linked f.term fun x => x == src)) do continue
      if ← holds (← auth (.sender f.place)) then from' := from'.push (placeJson f.place)
    o := o ++ [("from", Json.arr from')]
    -- an address of a list of the data
    let facts ← listFacts src
    unless facts.isEmpty do
      let mut lists : Array Json := #[]
      if let some (R, _) ← partsOf? old true then
        let known := (flatParts R).toList.map fun x => (arrayEntries? 8 x).getD []
        let refAt (i : Nat) : Option Expr := (known.takeWhile (!·.isEmpty)).flatten[i]?
        for f in fields do
          unless f.place.part == .bits 1 do continue
          for (_, _, r, n) in facts do
            for i in [0:4] do
              -- (a reference the run knows by itself, or as that of the data)
              unless refAt i == some r || (← withReducible (isDefEq (← mkAppM ``GetElem?.getElem! #[R, mkNatLit i]) r)) do continue
              if ← holds (← auth (.listed f.place i n)) then
                lists := lists.push (Json.mkObj [("place", placeJson f.place), ("ref", toJson i), ("bits", toJson n)])
      o := o ++ [("lists", Json.arr lists)]
    -- a contract of a code of the data: the sender compared with the hash of a cell built there
    if ← linked src fun x => x.isAppOf ``cellHash then
      let mut sibs : Array Json := #[]
      if let some (_, _, code, data) ← initOf? src then
        let old' ← match ← partsOf? old true with
          | some (r, _) => pure r
          | none => mkAppM ``Cell.refs #[old]
        let refAt (c : Expr) : TacticM (Option Nat) := do
          for j in [0:4] do
            let r ← mkAppOptM ``GetElem?.getElem! #[none, none, none, none, none, none, old', mkNatLit j]
            if ← withReducible (isDefEq r c) then return some j
          return none
        if data.isAppOfArity ``Cell.mkOrdinary 2 then
          let fs := fields.map fun f => (f.place, f.term)
          let parts ← (flatParts (data.getArg! 0)).mapM fun f => liftMetaM (initPart? e fs f)
          if let (some i, some refs, true) := (← refAt code, arrayEntries? 8 data.appArg!, parts.all (·.isSome)) then
            let refs ← refs.mapM refAt
            let parts := (parts.filterMap id).toList
            if ← holds (← auth (.sibling i parts refs)) then
              sibs := sibs.push (Json.mkObj [("code", toJson i), ("parts", Json.arr (parts.map initPartJson).toArray),
                ("refs", Json.arr (refs.map fun r => match r with | some j => toJson j | none => Json.null).toArray)])
            else progressLine "  a contract of a code of the data: not shown"
          else progressLine s!"  a contract of a code of the data: its data not known: {(toString (← ppExpr data)).take 400}"
      o := o ++ [("siblings", Json.arr sibs)]
  if kind.isConstOf ``MsgKind.external || kind.isConstOf ``MsgKind.internal then
    let reads ← bodyReads body
    let signed := (← getLCtx).any fun d => !d.isImplementationDetail && (d.type.find? (·.isAppOf ``chkSignU)).isSome
    if signed then
      let mut places : Array Tx.SigPlace := #[]
      for (q, w, _) in reads do
        if w == 512 then places := places ++ #[.after q, .ref q 0]
      places := places.push .last
      let mut sigs : Array Json := #[]
      for f in fields do
        unless f.place.part == .bits 256 do continue
        unless ← linked f.term (·.isAppOf ``chkSignU) do continue
        for s in places do
          if ← holds (← auth (.signer f.place s)) then
            sigs := sigs.push (Json.mkObj [("key", placeJson f.place), ("sig", sigJson s)])
            break
      o := o ++ [("signature", toJson true), ("sigs", Json.arr sigs)]
    let external := kind.isConstOf ``MsgKind.external
    if external || o.any (·.1 == "signature") then
      let mut counters : Array Json := #[]
      for f in fields do
        let .bits w := f.place.part | continue
        if w > 64 || w < 8 || keptFields.contains f.place then continue
        for (q, w', x) in reads do
          if w' != w then continue
          let vs := (collectFVars {} x).fvarIds
          unless x == f.term || (← linked f.term fun y => y == x || y.isFVar && vs.contains y.fvarId!) do continue
          let seen := mkApp3 (mkConst ``Tx.CounterSeen) (toExpr f.place) (toExpr w) (toExpr q)
          if external then unless ← tryRule g seen args e old new actions (closer? := some (closeCounter f.term x)) do continue
          let guard := mkApp3 (mkConst (if external then ``Tx.CounterGuard else ``Tx.InsideGuard)) (toExpr f.place) (toExpr w) (toExpr q)
          if ← tryRule g (if external then guard else mkApp guard noOne) args e old new actions
              (closer? := some (closeGuard args f.term x 8)) then
            counters := counters.push (Json.mkObj [("place", placeJson f.place), ("w", toJson w), ("q", toJson q)])
      o := o ++ [("counters", Json.arr counters)]
  -- what it sends
  let quiet ← if (← hasSend? actions) == some false then holds (mkApp (mkConst ``Tx.SendsBy) noOne) else pure false
  o := o ++ [("quiet", toJson quiet)]
  unless quiet do
    let addrs := fields.filter fun f => f.kind == "addr"
    let mut to' : Array Json := #[]
    let known := (← hasSend? actions).isSome
    let toKnown ← if known && !addrs.isEmpty then holds (mkApp (mkConst ``Tx.SendsTo) (toExpr (addrs.map (·.place)).toList)) else pure false
    if toKnown then
      for f in addrs do
        if ← holds (mkApp (mkConst ``Tx.SendsTo) (toExpr [f.place])) then to' := to'.push (placeJson f.place)
      if to'.isEmpty then to' := addrs.map fun f => placeJson f.place
    let back ← if known && kind.isConstOf ``MsgKind.internal then holds (mkApp (mkConst ``Tx.SendsBack) noOne) else pure false
    let within ← if known && kind.isConstOf ``MsgKind.internal then holds (mkApp (mkConst ``Tx.SendsWithin) noOne) else pure false
    let once ← if known then holds (mkApp (mkConst ``Tx.SendsOnce) noOne) else pure false
    o := o ++ [("to", Json.arr to'), ("back", toJson back), ("within", toJson within), ("once", toJson once)]
  o := o ++ [("codeKept", toJson (← holds (mkApp (mkConst ``Tx.CodeBy) noOne)))]
  -- the path itself
  let tree ← try pathTree "" body old new actions catch ex => pure (Json.mkObj [("error", toJson (← ex.toMessageData.toString))])
  o := o ++ [("path", tree)]
  let line := s!"[probe] {(Json.mkObj o).compress}"
  progressLine line
  logInfo line

@[tactic checkRulePrep] def evalCheckStandardPrep : Tactic := fun stx => withMainContext do
  let args := stx[2].getArgs
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).headBeta
  if ty.isAppOfArity ``Tx.Probe 4 then
    probe (← g.replaceTargetDefEq ty) args
    g.assign (mkConst ``True.intro)
    replaceMainGoal []
    return
  -- a rule of `standardRules`, or a name given to one, written out first
  let known (ty : Expr) : Bool := match ty.getAppFn.constName? with
    | some n => standardRules.contains n
    | none => false
  let ty ← if known ty then pure ty else match ← unfoldDefinition? ty with
    | some ty' => pure ty'.headBeta
    | none => throwUnsupportedSyntax
  unless known ty do throwUnsupportedSyntax
  -- the sender as the run read it
  let g' ← try headerSender g catch _ => pure g
  if g' != g then
    replaceMainGoal [g']
    evalTactic stx
    return
  let mut g := g
  -- a contract of a code of the data: the message authorised by it, and then the rule, or not
  let apart (x : Expr) : Bool := x.isAppOf ``Tx.Who.sibling || x.isAppOf ``Tx.Who.listed
  if (ty.find? apart).isSome then
    let args' := ty.getAppArgs
    let isTy (n : Name) (x : Expr) : TacticM Bool := return (← whnfR (← inferType x)).isConstOf n
    if let some e ← args'.findM? (isTy ``Tx.Env) then
      if let some old ← args'.findM? (isTy ``Cell) then
        if let some who := args'.find? fun x => (x.find? apart).isSome then
          if let some (_, ws) := who.listLit? then
            for w in ws do
              unless apart w do continue
              let some hw ← g.withContext (if w.isAppOf ``Tx.Who.listed then proveListed e old w args else proveSibling e old w args) | continue
              let auth := mkApp3 (mkConst ``Tx.Authorised) who e old
              let mem ← mkDecideProof (← mkAppM ``Membership.mem #[who, w])
              let ex ← whnfD auth
              let pf ← mkExpectedTypeHint (← mkAppOptM ``Exists.intro #[none, some ex.appArg!, w, ← mkAppM ``And.intro #[mem, hw]]) auth
              let (_, g') ← (← g.assert `hauthorised auth pf).intro1P
              if ty.isAppOfArity ``Tx.InsideGuard 8 then
                let some [g''] ← tryTac g' (← `(tactic| refine Tx.insideGuard_of_authorised $(mkIdent `hauthorised) ?_)) | continue
                replaceMainGoal [g'']
                evalTactic (← `(tactic| check_standard))
                return
              if let some [] ← tryTac g' (← `(tactic| check_authorised $(mkIdent `hauthorised))) then
                replaceMainGoal []
                return
  -- no code installed: by the form of the action list, else whoever may
  if ty.isAppOfArity ``Tx.CodeBy 5 then
    let acts ← whnfR (← projTerm (ty.getArg! 4))
    g ← g.replaceTargetDefEq (mkAppN ty.getAppFn (ty.getAppArgs.set! 4 acts))
    if let some [] ← tryTac g (← `(tactic| (refine Tx.codeBy_of_safe ?_; safe_acts_close))) then
      replaceMainGoal []
      return
    let [g'] ← g.apply (mkConst ``Tx.codeBy_of_authorised) | throwUnsupportedSyntax
    replaceMainGoal [g']
    evalTactic (← `(tactic| check_standard))
    return
  if ty.isAppOfArity ``Tx.InsideGuard 8 then
    let [g'] ← g.apply (mkConst ``Tx.insideGuard_of) | throwUnsupportedSyntax
    replaceMainGoal [g']
    evalTactic (← `(tactic| check_standard))
    return
  -- one message at most: by the form of the action list, else told by an authorised message
  if ty.isAppOfArity ``Tx.SendsOnce 5 then
    let acts ← whnfR (← projTerm (ty.getArg! 4))
    g ← g.replaceTargetDefEq (mkAppN ty.getAppFn (ty.getAppArgs.set! 4 acts))
    if let some [] ← tryTac g (← `(tactic| (refine Tx.sendsOnce_of_one ?_; one_send_close))) then
      replaceMainGoal []
      return
    let [g'] ← g.apply (mkConst ``Tx.sendsOnce_of_authorised) | throwUnsupportedSyntax
    replaceMainGoal [g']
    evalTactic (← `(tactic| check_standard))
    return
  replaceMainGoal [← g.replaceTargetDefEq ty]
  evalTactic (← `(tactic| check_standard))

end TvmLean.Check
