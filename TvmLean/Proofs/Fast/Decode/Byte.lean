import TvmLean.Proofs.Fast.Bits

/-!
# The decoder by the first byte of an instruction

`decodeCp0WithBits` compares the first bits of the code with the opcodes one after the other, some 440 comparisons and
as many binds for one instruction: 0.1-0.3 s of the kernel for each place of a code. `decode_by_byte b` states and proves
once, for every slice of at least 24 bits whose first byte is `b` (and for one of 16 or of 8 bits, the end of a cell),
what the decoder gives: the few comparisons left for that byte. The comparisons are refuted by the first byte
(`byteTest`), the rest is the decoder itself, simplified.
-/

namespace TvmLean.Fast.Decode

open TvmLean

/-- `l.drop n`, by the recursors: some four steps of the kernel for an element. -/
noncomputable def dropF {α : Type} (l : List α) : Nat → List α :=
  List.rec (motive := fun _ => Nat → List α) (fun _ => [])
    (fun a l ih n => Nat.rec (motive := fun _ => List α) (a :: l) (fun m _ => ih m) n) l

theorem dropF_eq {α : Type} (l : List α) (n : Nat) : dropF l n = l.drop n := by
  induction l generalizing n with
  | nil => simp [dropF]
  | cons a l ih => cases n with
    | zero => rfl
    | succ n => exact ih n

/-- The first `n` bits of a list as a number, after the bits `acc`. -/
noncomputable def headL (l : List Bool) : Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ acc => acc)
    (fun b _ ih n acc => Nat.rec (motive := fun _ => Nat) acc (fun m _ => ih m (acc + acc + Bool.rec 0 1 b)) n) l

theorem headL_eq (l : List Bool) (n acc : Nat) :
    headL l n acc = (l.take n).foldl (fun acc b => (acc <<< 1) + (if b then 1 else 0)) acc := by
  induction l generalizing n acc with
  | nil => simp [headL]
  | cons b l ih => cases n with
    | zero => rfl
    | succ n =>
      rw [List.take_succ_cons, List.foldl_cons, ← ih]
      show headL l n (acc + acc + Bool.rec 0 1 b) = _
      congr 1
      rw [Nat.shiftLeft_eq]
      cases b <;> simp <;> omega

/-- The first `n` bits of a slice as a number, in a form the kernel evaluates fast. -/
@[irreducible] noncomputable def head (s : Slice) (n : Nat) : Nat := headL (dropF s.cell.bits.toList s.bitPos) n 0

theorem head_eq (s : Slice) (n : Nat) : bitsToNat (s.readBits n) = head s n := by
  unfold head
  rw [headL_eq, dropF_eq, bitsToNat_eq_fast, Slice.readBits_eq_fast]
  rfl

theorem have_mono {s : Slice} {n m : Nat} (h : s.haveBits m = true) (hn : n ≤ m) : s.haveBits n = true := by
  simp only [Slice.haveBits, decide_eq_true_eq] at *; omega

theorem have_adv {s : Slice} {a n : Nat} (h : s.haveBits (a + n) = true) : (s.advanceBits a).haveBits n = true := by
  simp only [Slice.haveBits, Slice.advanceBits, decide_eq_true_eq] at *; omega

theorem peek_of {s : Slice} {n : Nat} (h : s.haveBits n = true) : s.peekBitsAsNat n = .ok (head s n) := by
  rw [Slice.peekBitsAsNat, if_pos h, head_eq]; rfl

theorem take_of {s : Slice} {n : Nat} (h : s.haveBits n = true) : s.takeBitsAsNat n = .ok (head s n, s.advanceBits n) := by
  rw [Slice.takeBitsAsNat, if_pos h, ← head_eq]; rfl

theorem peek_no {s : Slice} {n : Nat} (h : s.haveBits n = false) : s.peekBitsAsNat n = .error .invOpcode := by
  rw [Slice.peekBitsAsNat, h]; rfl

theorem take_no {s : Slice} {n : Nat} (h : s.haveBits n = false) : s.takeBitsAsNat n = .error .invOpcode := by
  rw [Slice.takeBitsAsNat, h]; rfl

theorem foldl_bits (l : List Bool) (a : Nat) :
    l.foldl (fun acc b => (acc <<< 1) + (if b then 1 else 0)) a =
      a * 2 ^ l.length + l.foldl (fun acc b => (acc <<< 1) + (if b then 1 else 0)) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, ih (0 <<< 1 + _)]
    simp only [Nat.shiftLeft_eq, List.length_cons, Nat.pow_succ]
    generalize 2 ^ l.length = p
    generalize List.foldl _ 0 l = q
    cases x <;> simp <;> grind

theorem foldl_bits_lt (l : List Bool) : l.foldl (fun acc b => (acc <<< 1) + (if b then 1 else 0)) 0 < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, foldl_bits]
    revert ih
    generalize List.foldl _ 0 l = q
    rw [List.length_cons, Nat.pow_succ]
    generalize 2 ^ l.length = p
    intro ih
    cases x <;> simp <;> omega

/-- The first `m` bits from the first `n`. -/
theorem head_shift {s : Slice} {m n : Nat} (hm : m ≤ n) (h : s.haveBits n = true) : head s n / 2 ^ (n - m) = head s m := by
  rw [← head_eq, ← head_eq]
  rw [Slice.readBits_eq_fast, Slice.readBits_eq_fast, bitsToNat_eq_fast, bitsToNat_eq_fast]
  simp only [Slice.readBitsFast, bitsToNatFast]
  have hn : (s.cell.bits.toList.drop s.bitPos).length ≥ n := by
    simp only [Slice.haveBits, decide_eq_true_eq] at h
    simp only [List.length_drop, Array.length_toList]; omega
  generalize s.cell.bits.toList.drop s.bitPos = l at hn
  have e : l.take n = l.take m ++ (l.drop m).take (n - m) := by
    rw [← List.take_append_drop m (l.take n), List.take_take, Nat.min_eq_left hm, List.drop_take]
  rw [e, List.foldl_append, foldl_bits]
  have hl : ((l.drop m).take (n - m)).length = n - m := by
    rw [List.length_take, List.length_drop]; omega
  have hlt := foldl_bits_lt ((l.drop m).take (n - m))
  rw [hl] at hlt ⊢
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.add_zero]

theorem head_shr {s : Slice} {n k m : Nat} (h : s.haveBits n = true) (hk : k ≤ n) (hm : n - k = m) : head s n >>> k = head s m := by
  subst hm
  rw [Nat.shiftRight_eq_div_pow, ← head_shift (Nat.sub_le n k) h, Nat.sub_sub_self hk]

section
variable {s : Slice} {b n : Nat}

theorem head_small (hb : head s 8 = b) (h : s.haveBits 8 = true) (hn : n ≤ 8) {v : Nat} (hv : b / 2 ^ (8 - n) = v) : head s n = v := by
  rw [← head_shift hn h, hb, hv]

theorem head_ne (hb : head s 8 = b) (h : s.haveBits n = true) (hn : 8 ≤ n) {c : Nat} (hc : Nat.beq (c / 2 ^ (n - 8)) b = false) :
    (head s n = c) = False := by
  apply eq_false; intro e
  have := head_shift hn h
  rw [e, hb] at this
  rw [this] at hc
  simp at hc

theorem head_and_ne (hb : head s 8 = b) (h : s.haveBits n = true) (hn : 8 ≤ n) {m c : Nat}
    (hc : Nat.beq (b &&& (m / 2 ^ (n - 8))) (c / 2 ^ (n - 8)) = false) : (head s n &&& m = c) = False := by
  apply eq_false; intro e
  have := head_shift hn h
  rw [hb] at this
  rw [← e, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow (head s n), this] at hc
  simp at hc

theorem head_nle (hb : head s 8 = b) (h : s.haveBits n = true) (hn : 8 ≤ n) {c : Nat} (hc : Nat.blt b (c / 2 ^ (n - 8)) = true) :
    (c ≤ head s n) = False := by
  apply eq_false; intro e
  have h1 := head_shift hn h
  rw [hb] at h1
  have h2 := Nat.div_le_div_right (c := 2 ^ (n - 8)) e
  rw [h1] at h2
  have h3 := Nat.le_of_ble_eq_true hc
  omega

theorem head_nlt (hb : head s 8 = b) (h : s.haveBits n = true) (hn : 8 ≤ n) {c : Nat} (hc : Nat.ble c (b * 2 ^ (n - 8)) = true) :
    (head s n < c) = False := by
  apply eq_false; intro e
  have h1 := head_shift hn h
  rw [hb] at h1
  have h2 := Nat.div_mul_le_self (head s n) (2 ^ (n - 8))
  rw [h1] at h2
  have h3 := Nat.le_of_ble_eq_true hc
  omega

theorem head_ngt (hb : head s 8 = b) (h : s.haveBits n = true) (hn : 8 ≤ n) {c : Nat} (hc : Nat.blt c (b * 2 ^ (n - 8)) = true) :
    (head s n ≤ c) = False := by
  apply eq_false; intro e
  have h1 := head_shift hn h
  rw [hb] at h1
  have h2 := Nat.div_mul_le_self (head s n) (2 ^ (n - 8))
  rw [h1] at h2
  have h3 := Nat.le_of_ble_eq_true hc
  omega

/-- So many bits are left: those that are there. -/
theorem have_of_rem {m k : Nat} (hr : s.bitsRemaining = m + 1) : s.haveBits k = Nat.ble k (m + 1) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq]
  simp only [Slice.haveBits, Slice.bitsRemaining, decide_eq_true_eq] at *
  omega

end

open Lean Meta Simp

/-- `s`, `n` of `head s n`. -/
def headParts? (e : Expr) : Option (Expr × Nat) := do
  guard (e.isAppOfArity ``head 2)
  return (e.getArg! 0, ← (e.getArg! 1).nat?)

/-- A hypothesis whose type satisfies `p`. -/
def findHyp? (p : Expr → Bool) : MetaM (Option Expr) := do
  for d in ← getLCtx do
    if !d.isImplementationDetail && p d.type then return some d.toExpr
  return none

/-- `head s 8 = b`: the proof and `b`. -/
def byteHyp? (s : Expr) : MetaM (Option (Expr × Nat)) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    match d.type.eq? with
    | some (_, l, r) =>
      if let some (s', 8) := headParts? l then if s' == s then if let some b := r.nat? then return some (d.toExpr, b)
    | none => pure ()
  return none

/-- `s.bitsRemaining = m`: the proof and `m`. -/
def remHyp? (s : Expr) : MetaM (Option (Expr × Nat)) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    match d.type.eq? with
    | some (_, l, r) => if l.isAppOfArity ``Slice.bitsRemaining 1 && l.appArg! == s then if let some m := r.nat? then return some (d.toExpr, m)
    | none => pure ()
  return none

/-- A proof of `s.haveBits n = b` (`b` the answer) from the number of bits left. -/
def haveOfRem? (s : Expr) (n : Nat) : MetaM (Option (Bool × Expr)) := do
  let some (h, m) ← remHyp? s | return none
  let b := decide (n ≤ m)
  let pf := mkAppN (mkConst ``have_of_rem) #[s, mkNatLit (m - 1), mkNatLit n, h]
  return some (b, mkExpectedPropHint pf (← mkEq (mkApp2 (mkConst ``Slice.haveBits) s (mkNatLit n)) (toExpr b)))

/-- A proof of `s.haveBits n = true` from a hypothesis for more bits (`fuel`: so many `advanceBits` at most). -/
def haveProof? (s : Expr) (n : Nat) (fuel : Nat := 1000) : MetaM (Option Expr) := do
  let fuel + 1 := fuel | return none
  if s.isAppOfArity ``Slice.advanceBits 2 then
    let some a := (s.getArg! 1).nat? | return none
    let some h ← haveProof? (s.getArg! 0) (a + n) fuel | return none
    return some (mkAppN (mkConst ``have_adv) #[s.getArg! 0, mkNatLit a, mkNatLit n, h])
  if let some (true, h) ← haveOfRem? s n then return some h
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    match d.type.eq? with
    | some (_, l, r) =>
      if r.isConstOf ``true && l.isAppOfArity ``Slice.haveBits 2 && l.getArg! 0 == s then
        if let some m := (l.getArg! 1).nat? then
          if n == m then return some d.toExpr
          if n < m then return some (← mkAppM ``have_mono #[d.toExpr, ← mkDecideProof (← mkLe (mkNatLit n) (mkNatLit m))])
    | none => pure ()
  return none

def leProof (a b : Nat) : MetaM Expr := do mkDecideProof (← mkLe (mkNatLit a) (mkNatLit b))
def refl (b : Bool) : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (toExpr b)

/-- The bits are there: `s.haveBits n`. -/
simproc ↓haveTest (Slice.haveBits _ _) := fun e => do
  let some n := (e.getArg! 1).nat? | return .continue
  if let some (b, h) ← haveOfRem? (e.getArg! 0) n then return .done { expr := toExpr b, proof? := h }
  let some h ← haveProof? (e.getArg! 0) n | return .continue
  return .done { expr := mkConst ``true, proof? := h }

/-- `head s n >>> k`, and `head s n` for less than a byte. -/
simproc headShr (HShiftRight.hShiftRight (head _ _) _) := fun e => do
  let some (s, n) := headParts? (e.getArg! 4) | return .continue
  let some k := (e.getArg! 5).nat? | return .continue
  unless k ≤ n do return .continue
  let some h ← haveProof? s n | return .continue
  let m := mkNatLit (n - k)
  let pf ← mkAppM ``head_shr #[h, ← leProof k n, ← mkExpectedTypeHint (← mkEqRefl m) (← mkEq (← mkAppM ``HSub.hSub #[mkNatLit n, mkNatLit k]) m)]
  return .visit { expr := mkApp2 (mkConst ``head) s m, proof? := pf }

simproc headSmall (head _ _) := fun e => do
  let some (s, n) := headParts? e | return .continue
  unless n ≤ 8 do return .continue
  let some (hb, b) ← byteHyp? s | return .continue
  if n == 8 then return .done { expr := mkNatLit b, proof? := hb }
  let some h ← haveProof? s 8 | return .continue
  let v := mkNatLit (b / 2 ^ (8 - n))
  let q ← mkEq (← mkAppM ``HDiv.hDiv #[mkNatLit b, ← mkAppM ``HPow.hPow #[mkNatLit 2, ← mkAppM ``HSub.hSub #[mkNatLit 8, mkNatLit n]]]) v
  return .done { expr := v, proof? := ← mkAppM ``head_small #[hb, h, ← leProof n 8, ← mkExpectedTypeHint (← mkEqRefl v) q] }

/-- A comparison of the first bits with an opcode, refuted by the first byte. -/
simproc headNe (@Eq Nat _ _) := fun e => do
  let some (_, l, r) := e.eq? | return .continue
  let some c := r.nat? | return .continue
  if let some (s, n) := headParts? l then
    unless 8 < n do return .continue
    let some (hb, b) ← byteHyp? s | return .continue
    unless c / 2 ^ (n - 8) != b do return .continue
    let some h ← haveProof? s n | return .continue
    let h8 ← leProof 8 n
    let pf := mkAppN (mkConst ``head_ne) #[s, mkNatLit b, mkNatLit n, hb, h, h8, mkNatLit c, refl false]
    return .done { expr := mkConst ``False, proof? := pf }
  if l.isAppOfArity ``HAnd.hAnd 6 then
    let some (s, n) := headParts? (l.getArg! 4) | return .continue
    let some m := (l.getArg! 5).nat? | return .continue
    unless 8 < n do return .continue
    let some (hb, b) ← byteHyp? s | return .continue
    unless b &&& (m / 2 ^ (n - 8)) != c / 2 ^ (n - 8) do return .continue
    let some h ← haveProof? s n | return .continue
    let h8 ← leProof 8 n
    let pf := mkAppN (mkConst ``head_and_ne) #[s, mkNatLit b, mkNatLit n, hb, h, h8, mkNatLit m, mkNatLit c, refl false]
    return .done { expr := mkConst ``False, proof? := pf }
  return .continue

simproc headNle (@LE.le Nat _ _ _) := fun e => do
  if let some c := (e.getArg! 2).nat? then
    let some (s, n) := headParts? (e.getArg! 3) | return .continue
    unless 8 < n do return .continue
    let some (hb, b) ← byteHyp? s | return .continue
    unless b < c / 2 ^ (n - 8) do return .continue
    let some h ← haveProof? s n | return .continue
    let h8 ← leProof 8 n
    return .done { expr := mkConst ``False, proof? := mkAppN (mkConst ``head_nle) #[s, mkNatLit b, mkNatLit n, hb, h, h8, mkNatLit c, refl true] }
  let some c := (e.getArg! 3).nat? | return .continue
  let some (s, n) := headParts? (e.getArg! 2) | return .continue
  unless 8 < n do return .continue
  let some (hb, b) ← byteHyp? s | return .continue
  unless c < b * 2 ^ (n - 8) do return .continue
  let some h ← haveProof? s n | return .continue
  let h8 ← leProof 8 n
  return .done { expr := mkConst ``False, proof? := mkAppN (mkConst ``head_ngt) #[s, mkNatLit b, mkNatLit n, hb, h, h8, mkNatLit c, refl true] }

simproc headNlt (@LT.lt Nat _ _ _) := fun e => do
  let some c := (e.getArg! 3).nat? | return .continue
  let some (s, n) := headParts? (e.getArg! 2) | return .continue
  unless 8 < n do return .continue
  let some (hb, b) ← byteHyp? s | return .continue
  unless c ≤ b * 2 ^ (n - 8) do return .continue
  let some h ← haveProof? s n | return .continue
  let h8 ← leProof 8 n
  return .done { expr := mkConst ``False, proof? := mkAppN (mkConst ``head_nlt) #[s, mkNatLit b, mkNatLit n, hb, h, h8, mkNatLit c, refl true] }

/-! ## The evaluation -/

theorem step_ite_true {α : Type} {c : Prop} [d : Decidable c] {a b : α} (h : c = True) : (if c then a else b) = a := if_pos (of_eq_true h)
theorem step_ite_false {α : Type} {c : Prop} [d : Decidable c] {a b : α} (h : c = False) : (if c then a else b) = b := if_neg (of_eq_false h)
theorem step_ite {α : Type} {c c' : Prop} [d : Decidable c] [d' : Decidable c'] {a a' b b' : α} (h : c = c') (ha : a = a') (hb : b = b') :
    (if c then a else b) = if c' then a' else b' := by subst h ha hb; congr
theorem step_bind {α β : Type} {m : Except Excno α} {a : α} {f : α → Except Excno β} (h : m = .ok a) : (m >>= f) = f a := by rw [h]; rfl
theorem step_bind_error {α β : Type} {m : Except Excno α} {e : Excno} {f : α → Except Excno β} (h : m = .error e) :
    (m >>= f) = .error e := by rw [h]; rfl
theorem step_bind_ite {α β : Type} {m : Except Excno α} {c : Prop} [d : Decidable c] {x y : Except Excno α} {f : α → Except Excno β}
    (h : m = if c then x else y) : (m >>= f) = if c then x >>= f else y >>= f := by rw [h]; split <;> rfl

/-- The simplifier of the conditions of the decoder. -/
def condSimp : MetaM (Simp.Context × Simprocs) := do
  let mut procs : Simprocs := {}
  for (n, post) in [(``haveTest, false), (``headShr, true), (``headSmall, true), (``headNe, true), (``headNle, true), (``headNlt, true),
      (``Nat.reduceEqDiff, true), (``Nat.reduceShiftRight, true), (``Nat.reduceAnd, true), (``Nat.reduceLeDiff, true), (``Nat.reduceLTLE, true), (``Nat.reduceAdd, true),
      (``Nat.reduceSub, true), (``Nat.reduceMul, true), (``Nat.reduceShiftLeft, true), (``Nat.reduceDiv, true), (``Nat.reduceMod, true)] do
    try procs ← procs.add n post catch _ => pure ()
  let mut thms : SimpTheorems := {}
  for n in [``head_eq, ``if_true, ``if_false, ``false_or, ``or_false, ``true_or, ``or_true, ``false_and, ``and_false, ``true_and, ``and_true, ``eq_self, ``ne_eq,
      ``not_true_eq_false, ``not_false_eq_true, ``Bool.not_true, ``Bool.not_false, ``Bool.false_eq_true, ``decide_eq_true_eq] do
    thms ← thms.addConst n
  let ctx ← Simp.mkContext (config := { maxSteps := 100000 }) (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  return (ctx, procs)

/-- The parts of the decoder: `part k s` decodes from the `k`-th of its groups of opcodes on. In a proof the name of a
part stands for all that follows. -/
def partName (k : Nat) : Name := .str `TvmLean.Fast.Decode s!"part{k}"

/-- `e` (over the slice `s`) with what its join points continue with made a constant of its own, from the number `k` on;
the next number. `fuel` bounds the depth. -/
def splitParts (s : Expr) (e : Expr) (k : Nat) (fuel : Nat := 100000) : MetaM (Expr × Nat) := do
  let fuel + 1 := fuel | throwError "split_decoder: too deep"
  match e with
  | .mdata _ e => splitParts s e k fuel
  | .letE n t v b _ =>
    if v.isLambda && !v.bindingBody!.hasLooseBVars then
      let (r, k') ← splitParts s v.bindingBody! (k + 1) fuel
      -- the slice and the numbers read so far that it uses
      let xs := (← getLCtx).foldl (init := #[]) fun xs d => if r.containsFVar d.fvarId then xs.push d.toExpr else xs
      let decls ← xs.mapM fun x => return ((← x.fvarId!.getUserName), (← inferType x))
      let (ty, value) ← withLocalDeclsDND decls fun ys => do
        let r := r.replaceFVars xs ys
        return (← mkForallFVars ys (← inferType r), ← mkLambdaFVars ys r)
      addDecl (.defnDecl { name := partName k, levelParams := [], type := ty, value, hints := .abbrev, safety := .safe })
      let j := .lam v.bindingName! v.bindingDomain! (mkAppN (mkConst (partName k)) xs) v.bindingInfo!
      splitParts s (b.instantiate1 j) k' fuel
    else
      withLetDecl n t v fun x => do
        let (r, k) ← splitParts s (b.instantiate1 x) k fuel
        return (.letE n t v (r.abstract #[x]) false, k)
  | _ => match e.getAppFnArgs with
    | (``ite, #[α, c, d, a, b]) =>
      let (a, k) ← splitParts s a k fuel
      let (b, k) ← splitParts s b k fuel
      return (mkAppN e.getAppFn #[α, c, d, a, b], k)
    | (``Bind.bind, #[_, _, _, _, _, f]) =>
      if !f.isLambda then return (e, k)
      withLocalDeclD f.bindingName! f.bindingDomain! fun x => do
        let (r, k) ← splitParts s (f.bindingBody!.instantiate1 x) k fuel
        return (mkApp e.appFn! (.lam f.bindingName! f.bindingDomain! (r.abstract #[x]) f.bindingInfo!), k)
    | _ => return (e, k)

/-- `split_decoder`: the parts, `part0 s` the whole. -/
elab "split_decoder" : command => Lean.Elab.Command.liftTermElabM do
  withLocalDeclD `s (mkConst ``Slice) fun s => do
    let some e ← unfoldDefinition? (mkApp (mkConst ``decodeCp0WithBits) s) | throwError "decode"
    let (r, _) ← splitParts s e 1
    let ty ← mkForallFVars #[s] (← inferType r)
    addDecl (.defnDecl { name := partName 0, levelParams := [], type := ty, value := ← mkLambdaFVars #[s] r, hints := .abbrev, safety := .safe })
    -- the decoder is its parts, by definition
    let ty ← mkEq (mkApp (mkConst ``decodeCp0WithBits) s) (mkApp (mkConst (partName 0)) s)
    addDecl (.thmDecl { name := `TvmLean.Fast.Decode.decode_parts, levelParams := [], type := ← mkForallFVars #[s] ty,
                        value := ← mkLambdaFVars #[s] (← mkEqRefl (mkApp (mkConst ``decodeCp0WithBits) s)) })

/-- `e : Except Excno α` evaluated as far as the first byte of the slice says, with the proof of `e = e'` (`none`: by
definition). `fuel` steps at most. -/
def evalDecode (ctx : Simp.Context) (procs : Simprocs) (e : Expr) (fuel : Nat := 10000) : MetaM (Expr × Option Expr) := do
  let fuel + 1 := fuel | throwError "decode_bytes: too deep"
  -- `prf`: a proof of `e₀ = e`
  let mut e := e
  let mut prf : Option Expr := none
  let trans (p : Option Expr) (q : Expr) : MetaM (Option Expr) := match p with
    | none => return some q
    | some p => return some (← mkEqTrans p q)
  for _ in [0:100000] do
    e := e.headBeta.consumeMData
    match e with
    | .letE _ _ v b _ => e := b.instantiate1 v; continue
    | _ => pure ()
    if let some n := e.getAppFn.constName? then
      if n.getPrefix == `TvmLean.Fast.Decode && (n.getString!).startsWith "part" then
        if let some e' ← unfoldDefinition? e then e := e'; continue
    match e.getAppFnArgs with
    | (``ite, #[α, c, d, a, b]) =>
      let (r, _) ← simp c ctx #[procs]
      if r.expr.isTrue then
        prf ← trans prf (mkAppN (mkConst ``step_ite_true) #[α, c, d, a, b, ← r.getProof' c]); e := a; continue
      if r.expr.isFalse then
        prf ← trans prf (mkAppN (mkConst ``step_ite_false) #[α, c, d, a, b, ← r.getProof' c]); e := b; continue
      let (a', pa) ← evalDecode ctx procs a fuel
      let (b', pb) ← evalDecode ctx procs b fuel
      let d' ← synthInstance (mkApp (mkConst ``Decidable) r.expr)
      let pf := mkAppN (mkConst ``step_ite) #[α, c, r.expr, d, d', a, a', b, b', ← r.getProof' c, ← prf' a pa, ← prf' b pb]
      return (mkAppN e.getAppFn #[α, r.expr, d', a', b'], ← trans prf pf)
    | (``Bind.bind, #[_, _, α, β, m, f]) =>
      let (m', pm) ← evalDecode ctx procs m fuel
      let pm ← prf' m pm
      match m'.getAppFnArgs with
      | (``Except.ok, #[_, _, a]) =>
        prf ← trans prf (mkAppN (mkConst ``step_bind) #[α, β, m, a, f, pm]); e := mkApp f a; continue
      | (``Except.error, #[_, _, x]) =>
        prf ← trans prf (mkAppN (mkConst ``step_bind_error) #[α, β, m, x, f, pm])
        return (← mkAppOptM ``Except.error #[none, β, x], prf)
      | (``ite, #[_, c, d, x, y]) =>
        prf ← trans prf (mkAppN (mkConst ``step_bind_ite) #[α, β, m, c, d, x, y, f, pm])
        let b (z : Expr) := mkAppN e.getAppFn #[e.getArg! 0, e.getArg! 1, α, β, z, f]
        e := mkAppN (mkConst ``ite [1]) #[← mkAppM ``Except #[mkConst ``Excno, β], c, d, b x, b y]; continue
      | _ => return (e, prf)
    | (``Pure.pure, #[_, _, _, a]) =>
      -- the bits of the arguments as `head`
      let e' ← mkAppOptM ``Except.ok #[mkConst ``Excno, none, a]
      let (r, _) ← simp a ctx #[procs]
      match r.proof? with
      | some p =>
        let ok := mkApp2 (mkConst ``Except.ok [0, 0]) (mkConst ``Excno) (← inferType a)
        return (mkApp ok r.expr, ← trans prf (← mkCongrArg ok p))
      | none => return (e', prf)
    | (``MonadExcept.throw, #[_, _, _, α, x]) => return (← mkAppOptM ``Except.error #[none, α, x], prf)
    | (``throwThe, #[_, _, _, α, x]) => return (← mkAppOptM ``Except.error #[none, α, x], prf)
    | (``Slice.peekBitsAsNat, #[s, n]) =>
      let some k := n.nat? | return (e, prf)
      let some h ← haveProof? s k | return (e, prf)
      let h' ← mkAppM ``peek_of #[h]
      prf ← trans prf h'
      return ((← inferType h').appArg!, prf)
    | (``Slice.takeBitsAsNat, #[s, n]) =>
      let some k := n.nat? | return (e, prf)
      let some h ← haveProof? s k | return (e, prf)
      let h' ← mkAppM ``take_of #[h]
      prf ← trans prf h'
      return ((← inferType h').appArg!, prf)
    | _ =>
      match ← Meta.reduceMatcher? e with
      | .reduced e' => e := e'
      | _ =>
        -- the number a `match` is on
        let r ← whnfCore e
        if r != e then e := r; continue
        -- a `match` on bits after the first byte: what it goes on with, the rest of the decoder among it
        let some app ← matchMatcherApp? e | return (e, prf)
        unless app.remaining.isEmpty do return (e, prf)
        let mut f := mkAppN (mkConst app.matcherName app.matcherLevels.toList) (app.params.push app.motive ++ app.discrs)
        let mut pf ← mkEqRefl f
        for (alt, n) in app.alts.zip app.altNumParams do
          let (alt', pa) ← forallBoundedTelescope (← inferType alt) n fun xs _ => do
            let b := alt.beta xs
            let (b', p) ← evalDecode ctx procs b fuel
            let p ← xs.foldrM (fun x p => do mkFunExt (← mkLambdaFVars #[x] p)) (← prf' b p)
            return (← mkLambdaFVars xs b', p)
          f := mkApp f alt'
          pf ← mkCongr pf pa
        return (f, ← trans prf pf)
  return (e, prf)
where
  prf' (a : Expr) (p : Option Expr) : MetaM Expr := match p with
    | some p => return p
    | none => mkEqRefl a

/-- The theorem of the decoder for the slices whose first byte is `b` and that have `n` bits left (24: or more). -/
def decodeThm (b n : Nat) (name : Name) : MetaM Unit := do
  let (ctx, procs) ← condSimp
  withLocalDeclD `s (mkConst ``Slice) fun s => do
    let hty ← if n == 24 then mkEq (← mkAppM ``Slice.haveBits #[s, mkNatLit n]) (mkConst ``true) else mkEq (mkApp (mkConst ``Slice.bitsRemaining) s) (mkNatLit n)
    withLocalDeclD `h hty fun h => do
      withLocalDeclD `hb (← mkEq (mkApp2 (mkConst ``head) s (mkNatLit 8)) (mkNatLit b)) fun hb => do
        let e := mkApp (mkConst ``decodeCp0WithBits) s
        let e' := mkApp (mkConst (partName 0)) s
        let (r, pf) ← evalDecode ctx procs e'
        let pf ← match pf with | some p => pure p | none => mkEqRefl e'
        let pf ← mkEqTrans (mkApp (mkConst `TvmLean.Fast.Decode.decode_parts) s) pf
        -- no part of the decoder in what is left (a bind that is not evaluated)
        let r ← Meta.transform r (pre := fun e => do
          if let some n := e.getAppFn.constName? then
            if n.getPrefix == `TvmLean.Fast.Decode && (n.getString!).startsWith "part" then
              if let some e' ← unfoldDefinition? e then return .visit e'.headBeta
          return .continue)
        let ty ← mkEq e r
        let pf ← mkLambdaFVars #[s, h, hb] (← instantiateMVars pf)
        let ty ← mkForallFVars #[s, h, hb] ty
        addDecl (.thmDecl { name, levelParams := [], type := ty, value := pf })

/-- The name of the theorem of the byte `b` with `n` bits left. -/
def thmName (b n : Nat) : Name := .str (.str `TvmLean.Fast.Decode s!"byte{b}") s!"left{n}"

split_decoder

/-- `decode_bytes a c`: the theorems of the first bytes from `a` on, below `c`. -/
elab "decode_bytes " a:num c:num : command => Lean.Elab.Command.liftTermElabM do
  for b in [a.getNat:c.getNat] do
    for n in [24, 16, 8] do decodeThm b n (thmName b n)

end TvmLean.Fast.Decode
