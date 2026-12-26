import TvmLean.Proofs.Engine.Money

/-!
# The engine: a sender whose address the contract computes

The contracts of a family ask whether the sender is a contract of a code they know, deployed with data they put together: `sender = hash(StateInit(code, data))` (jetton
wallets, NFT items, the pools of a router). `siblingOf`: from such a comparison `Who.siblingIn`, the code a reference of the data or of a cell in them, the data
of that contract taken apart into the parts the contract wrote: constants, fields of its own data, its own address, addresses and numbers out of the message.
-/

namespace TvmLean.Engine

open Tx Check

theorem whole_read (c : Cell) : Slice.readBits ⟨c, 0, 0⟩ (Slice.bitsRemaining ⟨c, 0, 0⟩) = c.bits := by
  simp [Slice.readBits, Slice.bitsRemaining]

theorem rest_read (t : Slice) : (Slice.toCellRemaining t).bits = t.readBits t.bitsRemaining := by
  simp only [Slice.toCellRemaining, Slice.readBits, Slice.bitsRemaining, Cell.mkOrdinary]
  by_cases h : t.bitPos ≤ t.cell.bits.size
  · rw [Nat.add_sub_cancel' h]
  · rw [Array.extract_eq_empty_of_le (by omega), Array.extract_eq_empty_of_le (by omega)]

theorem cut_refs (s : Slice) (gv : Nat) : (Slice.toCellRemaining ⟨Slice.prefixCell s (afterAddr s gv), 0, 0⟩).refs = #[] := by
  simp [Slice.toCellRemaining, Slice.prefixCell, Cell.mkOrdinary]
  exact Nat.min_le_left _ _

section
variable {b : Builder} {s : Slice} {l : List Cell} {rs : Array Cell} {c : Cell} {x R X y T : BitString} {k i j : Nat}
theorem refs_slice (h : b.refs.toList = l) (hs : s.toCellRemaining.refs = #[]) : (storeSlice b s).refs.toList = l := by
  unfold storeSlice; simp [hs, h]
theorem refs_push (h : rs.toList = l) : (rs.push c).toList = l ++ [c] := by simp [h]
theorem ex_skip (hk : x.size = k) (h : R.extract i j = X) : (x ++ R).extract (k + i) (k + j) = X := by
  subst hk; rw [← h, Array.extract_append, Array.extract_eq_empty_of_le (by omega), Array.empty_append]; congr 1 <;> omega
theorem ex_take (n : Nat) : (natToBits n 256 ++ R).extract 0 256 = natToBits n 256 := by
  rw [Array.extract_append]; simp
end

variable {e : Env} {old d D : Cell} {path : List Nat} {i : Nat} {parts : List InitPart} {refs : List (Option Nat)} {x y T : BitString} {info : IntMsgInfo}

theorem initBits_eq {b : BitString} (h : b = T) (hT : InitBits e old parts T) : InitBits e old parts b := h ▸ hT
theorem initRefs_eq {l l' : List Cell} (h : l = l') (hT : InitRefs d refs l') : InitRefs d refs l := h ▸ hT
theorem part_any (v k : Nat) : (InitPart.any k).Is e old (natToBits v k) := natToBits_size v k
theorem part_field {pl : Place} (h : x = pl.get old) : (InitPart.field pl).Is e old x := h
theorem part_me {t : Slice} (h : t.toCellRemaining.bits = e.myAddr.bits) : InitPart.me.Is e old t.toCellRemaining.bits := h
theorem part_addr {s : Slice} {gv : Nat} (hs : s.skipMessageAddr gv = .ok (afterAddr s gv)) (hX : x = s.cell.bits.extract s.bitPos (afterAddr s gv).bitPos) :
    InitPart.addr.Is e old x := by
  obtain ⟨c, p, r⟩ := s
  obtain ⟨g1, g2, h4⟩ := addrSize_of hs
  obtain ⟨n, hn, hs', hl⟩ := Layout.Local.msgAddr gv c p r _ (by simp only [afterAddr] at g2 h4; omega) hs
  have en : addrEnd c p gv = p + n := by have := congrArg Slice.bitPos hn; exact this
  have hz : x.size = n := by rw [hX, Array.size_extract]; simp only [afterAddr, en] at h4 ⊢; omega
  refine ⟨gv, ?_⟩
  have h0 : x.extract 0 n = x := by rw [← hz]; exact Array.extract_size
  have : Slice.skipMessageAddr ⟨Cell.mkOrdinary x #[], 0, 0⟩ gv = .ok ⟨Cell.mkOrdinary x #[], 0 + n, 0⟩ :=
    hl (Cell.mkOrdinary x #[]) 0 0 (by show 0 + n ≤ x.size; omega) (by
      show x.extract 0 (0 + n) = c.bits.extract p (p + n)
      rw [Nat.zero_add, h0, hX]; simp only [afterAddr, en])
  rw [this, Nat.zero_add, hz]

theorem isSibling {C C' : Cell} {n : Nat} (hd : Leads old path d) (hk : e.kind = .internal) (he : e.sender = info.src) (hx : x = info.src) (hxy : (x == y) = true)
    (hy : y = C'.bits) (hT : C'.bits = T) (hX : T.extract 11 267 = natToBits n 256) (hn : n = cellHash C) (hC : C = initCell d.refs[i]! D)
    (hb : InitBits e old parts D.bits) (hr : InitRefs d refs D.refs.toList) : (Who.siblingIn path i parts refs).Is e old := by
  refine ⟨hk, fun c hc => ?_⟩
  obtain rfl := hd c hc
  refine ⟨D, hb, hr, ?_⟩
  rw [he, ← hx, eq_of_beq hxy, hy, hT, hX, hn, hC]

theorem isSelf {y : BitString} (hk : e.kind = .internal) (he : e.sender = info.src) (hx : x = info.src) (hxy : (x == y) = true) (hy : y = e.myAddr.bits) :
    Who.self.Is e old := ⟨hk, by rw [he, ← hx, eq_of_beq hxy, hy]⟩

open Lean Meta

/-- `c` of `(Slice.ofCell c).cell`. -/
def ofCell (c : Expr) : Expr := match c.getAppFnArgs with
  | (``Slice.cell, #[t]) => match t.getAppFnArgs with | (``Slice.ofCell, #[c]) => c | _ => c
  | _ => c

/-- `a = b` seen by the kernel. -/
def sameEq? (a b : Expr) : MetaM (Option Expr) := do
  let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) a b | return none
  return some (mkExpectedPropHint (← mkEqRefl b) (← mkEq a b))

/-- The references of a cell half built, one by one, with the proof (`b.refs.toList = l`). -/
def refsOf? (b : Expr) : (fuel : Nat := 200) → MetaM (Option (Array Expr × Expr))
  | 0 => return none
  | fuel + 1 => do
    let cell := mkConst ``Cell
    let toList (b : Expr) : Expr := mkApp2 (mkConst ``Array.toList [0]) cell (mkApp (mkConst ``Builder.refs) b)
    let push (r : Array Expr × Expr) (c : Expr) : MetaM (Option (Array Expr × Expr)) := do
      let l ← mkListLit cell (r.1.push c).toList
      return some (r.1.push c, mkExpectedPropHint (← mkAppOptM ``refs_push #[none, none, c, r.2]) (← mkEq (toList b) l))
    let same (r : Array Expr × Expr) : MetaM (Option (Array Expr × Expr)) := do
      return some (r.1, mkExpectedPropHint r.2 (← mkEq (toList b) (← mkListLit cell r.1.toList)))
    match b.getAppFnArgs with
    | (``Builder.empty, _) => same (#[], ← mkEqRefl (← mkListLit cell []))
    | (``Builder.storeBits, #[b', _]) => match ← refsOf? b' fuel with | some r => same r | none => return none
    | (``storeMaybe, #[b', o]) =>
      let some r ← refsOf? b' fuel | return none
      match o.getAppFnArgs with
      | (``Option.some, #[_, c]) => push r c
      | (``Option.none, _) => same r
      | _ => return none
    | (``Builder.mk, #[_, rs]) => match rs.getAppFnArgs with
      | (``Array.push, #[_, rs, c]) =>
        let (``Builder.refs, #[b']) := rs.getAppFnArgs | return none
        let some r ← refsOf? b' fuel | return none
        push r c
      | (``Builder.refs, #[b']) => match ← refsOf? b' fuel with | some r => same r | none => return none
      | _ => return none
    | (``storeSlice, #[b', s]) =>
      let some r ← refsOf? b' fuel | return none
      let none' ← do
        let ty ← mkEq (mkApp (mkConst ``Cell.refs) (mkApp (mkConst ``Slice.toCellRemaining) s)) (← mkAppOptM ``List.toArray #[cell, ← mkListLit cell []])
        if let some (s', gv) := cut? (mkApp2 (mkConst ``Slice.readBits) s (toExpr 0)) then pure (some (mkExpectedPropHint (mkApp2 (mkConst ``cut_refs) s' gv) ty))
        else match Kernel.isDefEq (← getEnv) (← getLCtx) (ty.getArg! 1) (ty.getArg! 2) with
          | .ok true => pure (some (mkExpectedPropHint (← mkEqRefl (ty.getArg! 2)) ty))
          | _ => pure none
      let some hs := none' | return none
      let l ← mkListLit cell r.1.toList
      return some (r.1, mkExpectedPropHint (← mkAppM ``refs_slice #[r.2, hs]) (← mkEq (toList b) l))
    | _ => return none

/-- The reference `r` of a cell of the data: the references that lead to the cell, the cell, the place among its references. -/
def refAt? (old r : Expr) : MetaM (Option (Array Nat × Expr × Expr × Nat)) := do
  let (``getElem!, a) := r.getAppFnArgs | return none
  let some i := (a[7]?).bind (·.nat?) | return none
  let some xs := a[6]? | return none
  let some d := (if xs.isAppOfArity ``Cell.refs 1 then some xs.appArg! else if old.isAppOfArity ``Cell.mk 4 && old.getArg! 1 == xs then some old else none) | return none
  let some (path, hd) ← leadsTo old d | return none
  return some (path, hd, d, i)

/-- What one piece of the data of the other contract is, with the proof. -/
def initPartOf (A : About) (x : Expr) : MetaM (Option (InitPart × Expr)) := do
  unless x.hasFVar || heavy x do
    let .lit (.natVal n) ← kwhnf (← mkAppM ``Array.size #[x]) | return none
    let .lit (.natVal v) ← kwhnf (mkApp (mkConst ``bitsToNat) x) | return none
    if n > 600 then return none
    let bits := (natToBits v n).toList
    let some h ← sameEq? x (← mkAppM ``List.toArray #[toExpr bits]) | return none
    return some (.lit bits, h)
  let is (p : InitPart) (h : Expr) : MetaM (Option (InitPart × Expr)) := do
    return some (p, mkExpectedPropHint h (mkApp4 (mkConst ``InitPart.Is) A.e A.old (toExpr p) x))
  if let (``natToBits, #[v, k]) := x.getAppFnArgs then
    let some k' := k.nat? | return none
    return ← is (.any k') (mkApp4 (mkConst ``part_any) A.e A.old v k)
  let (``Cell.bits, #[c]) := x.getAppFnArgs | return none
  let (``Slice.toCellRemaining, #[t]) := c.getAppFnArgs | return none
  -- its own address
  let me := mkApp (mkConst ``Cell.bits) (← envReduce (mkApp (mkConst ``Env.myAddr) A.e))
  if let (``Slice.mk, #[c₀, _, _]) := t.getAppFnArgs then
    let c₀ := ofCell c₀
    if mkApp (mkConst ``Cell.bits) c₀ == me then
      let t₀ := mkApp3 (mkConst ``Slice.mk) c₀ (toExpr 0) (toExpr 0)
      let h ← mkEqTrans (← mkAppM ``rest_read #[t₀]) (← mkAppM ``whole_read #[c₀])
      let ty ← mkEq x (mkApp (mkConst ``Cell.bits) (mkApp (mkConst ``Env.myAddr) A.e))
      if let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) (← inferType h) ty then
        return ← is .me (← mkAppOptM ``part_me #[A.e, A.old, t, mkExpectedPropHint h ty])
  let some (s, gv, hsk, hX) ← written? A.header? x | return none
  let read := mkApp2 (mkConst ``Slice.readBits) t (mkApp (mkConst ``Slice.bitsRemaining) t)
  if let some (.data d pl pf) ← sideOf A read then
    if d == A.old then if let some p := placeOf pl then
      return ← is (.field p) (mkAppN (mkConst ``part_field) #[A.e, A.old, x, pl, ← mkEqTrans (← mkAppM ``rest_read #[t]) pf])
  is .addr (mkAppN (mkConst ``part_addr) #[A.e, A.old, x, s, gv, hsk, hX])

/-- `InitBits e old parts T` for the pieces `T`. -/
def initPartsOf (A : About) (T : Expr) : (fuel : Nat := 200) → MetaM (Option (List InitPart × Expr))
  | 0 => return none
  | fuel + 1 => do
    let ty (l : List InitPart) (T : Expr) : Expr := mkApp4 (mkConst ``InitBits) A.e A.old (toExpr l) T
    let (``HAppend.hAppend, #[_, _, _, _, x, R]) := T.getAppFnArgs |
      return some ([], mkExpectedPropHint (← mkEqRefl T) (ty [] T))
    let some (p, h) ← initPartOf A x
      | do if (← IO.getEnv "ENGINE_MASTERS") == some "2" then logLine s!"[sibling] a part not seen: {((← ppExpr x).pretty 1000000).take 1200}"
           return none
    let some (l, hr) ← initPartsOf A R fuel | return none
    return some (p :: l, mkExpectedPropHint (mkAppN (mkConst ``Check.initBits_cons) #[A.e, A.old, toExpr p, toExpr l, x, R, h, hr]) (ty (p :: l) T))

/-- `T.extract i j` for the 256 bits after `i` known ones. -/
def tailOf (T : Expr) (i : Nat) : (fuel : Nat := 50) → MetaM (Option (Expr × Expr))
  | 0 => return none
  | fuel + 1 => do
    let (``HAppend.hAppend, #[_, _, _, _, x, R]) := T.getAppFnArgs | return none
    if i == 0 then
      let (``natToBits, #[n, k]) := x.getAppFnArgs | return none
      unless k.nat? == some 256 do return none
      return some (n, mkApp2 (mkConst ``ex_take) R n)
    if x.hasFVar then return none
    let .lit (.natVal k) ← kwhnf (← mkAppM ``Array.size #[x]) | return none
    unless k ≤ i do return none
    let some (n, h) ← tailOf R (i - k) fuel | return none
    let some hk ← sameEq? (← mkAppM ``Array.size #[x]) (toExpr k) | return none
    let pf ← mkAppM ``ex_skip #[hk, h]
    let ty ← mkEq (← mkAppM ``Array.extract #[T, toExpr i, toExpr (i + 256)]) (mkApp2 (mkConst ``natToBits) n (toExpr 256))
    return some (n, mkExpectedPropHint pf ty)

/-- See the module docstring: `x`, the sender's address (`hx`), compared with `y` (`h : (x == y) = true`). -/
def siblingOf (A : About) (x y hx h : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (_, info, _) := A.header? | return none
  let (``Slice.readBits, #[t, _]) := y.getAppFnArgs | return none
  let (``Slice.mk, #[C', _, _]) := t.getAppFnArgs | return none
  let src := mkApp (mkConst ``IntMsgInfo.src) info
  let he := mkExpectedPropHint (← mkEqRefl src) (← mkEq (mkApp (mkConst ``Env.sender) A.e) src)
  let C' := ofCell C'
  -- the contract itself
  if C' == (← envReduce (mkApp (mkConst ``Env.myAddr) A.e)) then
    let ty ← mkEq y (mkApp (mkConst ``Cell.bits) (mkApp (mkConst ``Env.myAddr) A.e))
    let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) (← inferType (mkApp (mkConst ``whole_read) C')) ty | return none
    let hy := mkExpectedPropHint (mkApp (mkConst ``whole_read) C') ty
    return some (mkConst ``Who.self, mkAppN (mkConst ``isSelf) #[A.e, A.old, x, info, y, ← isInternal A.e, he, hx, h, hy])
  let (``Builder.finalize, #[b']) := C'.getAppFnArgs | return none
  -- (for the log: what of it is not as it is known here)
  let no (what : String) : MetaM (Option (Expr × Expr)) := do
    if (← IO.getEnv "ENGINE_MASTERS") == some "2" then logLine s!"[sibling] not seen: {what}"
    return none
  let empty ← mkAppOptM ``List.toArray #[mkConst ``Bool, ← mkAppOptM ``List.nil #[mkConst ``Bool]]
  let some (T, hT) ← pieces C' b' empty (mkApp3 (mkConst ``pieces_start) C' b' (← mkEqRefl C')) 1000 | return ← no "the pieces of the address"
  let some (n, hX) ← tailOf T 11 | return ← no "the hash in the address"
  -- the hash of the `StateInit`
  let some H := n.find? (·.isAppOfArity ``cellHash 1) | return ← no "a hash there"
  let some hn ← sameEq? n H | return ← no "the hash itself"
  let C := H.appArg!
  let (``Builder.finalize, #[b]) := C.getAppFnArgs | return ← no "the `StateInit` is put together elsewhere"
  let some (#[code, D], _) ← refsOf? b | return ← no "its references"
  let some (path, hd, d, i) ← refAt? A.old code | return ← no "the code is not of the data"
  let some hC ← sameEq? C (mkApp2 (mkConst ``Tx.initCell) (← mkAppM ``getElem! #[mkApp (mkConst ``Cell.refs) d, toExpr i]) D) | return ← no "the `StateInit` has other fields"
  -- its data
  let (``Builder.finalize, #[bD]) := D.getAppFnArgs | return ← no "its data is put together elsewhere"
  let some (TD, hTD) ← pieces D bD empty (mkApp3 (mkConst ``pieces_start) D bD (← mkEqRefl D)) 1000 | return ← no "the pieces of its data"
  let some (parts, hb) ← initPartsOf A TD | return ← no "what its data is made of"
  let some (rs, hrs) ← refsOf? bD | return ← no "the references of its data"
  let mut refs : List (Option Nat) := []
  for r in rs do
    let j ← do match ← refAt? A.old r with
      | some (_, _, d', j) => pure (if d' == d then some j else none)
      | none => pure none
    refs := refs ++ [j]
  let rec go : List (Option Nat) → List Expr → MetaM Expr
    | j :: js, r :: rs => do
      let rest ← go js rs
      match j with
      | none => return rest
      | some _ => mkAppM ``And.intro #[← mkEqRefl r, rest]
    | _, _ => do mkEqRefl (← mkListLit (mkConst ``Cell) [])
  let l ← mkListLit (mkConst ``Cell) rs.toList
  let hr := mkExpectedPropHint (← go refs rs.toList) (mkApp3 (mkConst ``InitRefs) d (toExpr refs) l)
  let ld ← mkAppM ``Array.toList #[mkApp (mkConst ``Cell.refs) D]
  let hr ← mkAppM ``initRefs_eq #[mkExpectedPropHint hrs (← mkEq ld l), hr]
  let hy := mkExpectedPropHint (mkApp (mkConst ``whole_read) C') (← mkEq y (mkApp (mkConst ``Cell.bits) C'))
  let w := mkApp4 (mkConst ``Who.siblingIn) (toExpr path.toList) (toExpr i) (toExpr parts) (toExpr refs)
  let pf ← mkAppM ``isSibling #[hd, ← isInternal A.e, he, hx, h, hy, hT, hX, hn, hC, ← mkAppM ``initBits_eq #[hTD, hb], hr]
  let ty := mkApp3 (mkConst ``Who.Is) A.e A.old w
  let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) (← inferType pf) ty | return none
  return some (w, mkExpectedPropHint pf ty)

end TvmLean.Engine
