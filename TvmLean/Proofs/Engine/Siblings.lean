import TvmLean.Proofs.Engine.Money
import TvmLean.Proofs.Check.DataHolds

/-!
# The engine: a sender whose address the contract computes

The contracts of a family ask whether the sender is a contract of a code they know, deployed with data they put together: `sender = hash(StateInit(code, data))` (jetton
wallets, NFT items, the pools of a router). `siblingOf`: from such a comparison `Who.siblingIn`, the code a reference of the data or of a cell in them, or `Who.siblingOf`, the code the contract's own or a cell of it; the data
of that contract, and the cells in it as far down as the contract puts them together, taken apart into the parts the contract wrote: constants, fields of its own data, its own
address, addresses and numbers out of the message. A part it cannot name is said to be free: the code alone makes the sender one of a family.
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

variable {e : Env} {old d D : Cell} {path : List Nat} {i : Nat} {parts : List InitPart} {refs rest : InitCells} {c : Cell} {x y T : BitString} {info : IntMsgInfo}

theorem initBits_eq {b : BitString} (h : b = T) (hT : InitBits e old parts T) : InitBits e old parts b := h ▸ hT
theorem cells_nil : InitCells.nil.Are e old [] := rfl
theorem cells_me {l : List Cell} (h : rest.Are e old l) : (InitCells.me rest).Are e old (e.myAddr.refs.toList ++ l) := ⟨l, rfl, h⟩
theorem cells_end {b : Builder} (h : refs.Are e old (b.refs.toList ++ [])) : refs.Are e old (Builder.finalize b).refs.toList := by
  rw [List.append_nil] at h; exact h
theorem cells_push {rs : Array Cell} {c : Cell} {l : List Cell} (h : refs.Are e old (rs.toList ++ (c :: l))) : refs.Are e old ((rs.push c).toList ++ l) := by
  rw [Array.toList_push, List.append_assoc]; exact h
theorem cells_slice {b : Builder} {s : Slice} {l : List Cell} (hs : s.toCellRemaining.refs = #[]) (h : refs.Are e old (b.refs.toList ++ l)) :
    refs.Are e old ((storeSlice b s).refs.toList ++ l) := by
  unfold storeSlice; simp only [hs, Array.append_empty]; exact h
theorem cells_my {b : Builder} {s : Slice} {l : List Cell} (hs : s = Slice.ofCell e.myAddr) (h : refs.Are e old (b.refs.toList ++ (e.myAddr.refs.toList ++ l))) :
    refs.Are e old ((storeSlice b s).refs.toList ++ l) := by
  subst hs
  have : (Slice.toCellRemaining (Slice.ofCell e.myAddr)).refs = e.myAddr.refs := by simp [Slice.toCellRemaining, Slice.ofCell, Cell.mkOrdinary]
  unfold storeSlice; simp only [this, Array.toList_append, List.append_assoc]; exact h
theorem cells_free (l : List Cell) : InitCells.free.Are e old l := trivial
theorem cells_any {l : List Cell} (c : Cell) (h : rest.Are e old l) : (InitCells.any rest).Are e old (c :: l) := ⟨c, l, rfl, h⟩
theorem cells_data {l : List Cell} {j : Nat} (hd : Leads old path d) (hc : c = d.refs[j]!) (h : rest.Are e old l) : (InitCells.data path j rest).Are e old (c :: l) :=
  ⟨c, l, rfl, fun d' hd' => by rw [hc, hd d' hd'], h⟩
theorem cells_cell {l : List Cell} (hb : InitBits e old parts c.bits) (hr : refs.Are e old c.refs.toList) (h : rest.Are e old l) :
    (InitCells.cell parts refs rest).Are e old (c :: l) := ⟨c, l, rfl, hb, hr, h⟩
theorem initBits_free (b : BitString) : InitBits e old [.free] b := ⟨b, #[], by simp, trivial, rfl⟩
theorem part_free (b : BitString) : InitPart.free.Is e old b := trivial
theorem part_fieldIn {pl : Place} (hd : Leads old path d) (h : x = pl.get d) : (InitPart.fieldIn path pl).Is e old x := fun c hc => by rw [h, hd c hc]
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

theorem part_cut {n : Nat} (h : x.size = n) : (InitPart.any n).Is e old x := h

theorem isSibling {C C' : Cell} {n : Nat} (hd : Leads old path d) (hk : e.kind = .internal) (he : e.sender = info.src) (hx : x = info.src) (hxy : (x == y) = true)
    (hy : y = C'.bits) (hT : C'.bits = T) (hX : T.extract 11 267 = natToBits n 256) (hn : n = cellHash C) (hC : C = initCell d.refs[i]! D)
    (hb : InitBits e old parts D.bits) (hr : refs.Are e old D.refs.toList) : (Who.siblingIn path i parts refs).Is e old := by
  refine ⟨hk, fun c hc => ?_⟩
  obtain rfl := hd c hc
  refine ⟨D, hb, hr, ?_⟩
  rw [he, ← hx, eq_of_beq hxy, hy, hT, hX, hn, hC]

theorem isSiblingOf {C C' code : Cell} {n : Nat} (hk : e.kind = .internal) (he : e.sender = info.src) (hx : x = info.src) (hxy : (x == y) = true)
    (hy : y = C'.bits) (hT : C'.bits = T) (hX : T.extract 11 267 = natToBits n 256) (hn : n = cellHash C) (hC : C = initCell code D)
    (hb : InitBits e old parts D.bits) (hr : refs.Are e old D.refs.toList) : (Who.siblingOf code parts refs).Is e old :=
  ⟨hk, D, hb, hr, by rw [he, ← hx, eq_of_beq hxy, hy, hT, hX, hn, hC]⟩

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

/-- `s.toCellRemaining.refs = #[]`. -/
def noRefs? (s : Expr) : MetaM (Option Expr) := do
  let cell := mkConst ``Cell
  let ty ← mkEq (mkApp (mkConst ``Cell.refs) (mkApp (mkConst ``Slice.toCellRemaining) s)) (← mkAppOptM ``List.toArray #[cell, ← mkListLit cell []])
  if let some (s', gv) := cut? (mkApp2 (mkConst ``Slice.readBits) s (toExpr 0)) then return some (mkExpectedPropHint (mkApp2 (mkConst ``cut_refs) s' gv) ty)
  let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) (ty.getArg! 1) (ty.getArg! 2) | return none
  return some (mkExpectedPropHint (← mkEqRefl (ty.getArg! 2)) ty)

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
    | (``Builder.mk, #[_, rs]) =>
      -- (one or more put in)
      let mut put : List (Expr × Expr) := []
      let mut at' := rs
      for _ in [0:4] do
        let (``Array.push, #[_, rs, c]) := at'.getAppFnArgs | break
        put := (rs, c) :: put
        at' := rs
      let (``Builder.refs, #[b']) := at'.getAppFnArgs | return none
      let some r ← refsOf? b' fuel | return none
      let mut r := r
      for (rs, c) in put do
        let l ← mkListLit cell (r.1.push c).toList
        let ty ← mkEq (mkApp2 (mkConst ``Array.toList [0]) cell (← mkAppM ``Array.push #[rs, c])) l
        r := (r.1.push c, mkExpectedPropHint (← mkAppOptM ``refs_push #[none, none, c, r.2]) ty)
      same r
    | (``storeSlice, #[b', s]) =>
      let some r ← refsOf? b' fuel | return none
      let some hs ← noRefs? s | return none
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

/-- What one piece of the data of the other contract is, with the proof; `none` if it is nothing that has a name. -/
def initPartNamed (A : About) (x : Expr) : MetaM (Option (InitPart × Expr)) := do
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
  let whole? := match t.getAppFnArgs with
    | (``Slice.mk, #[c, _, _]) => some (ofCell c)
    | (``Slice.ofCell, #[c]) => some c
    | _ => none
  if let some c₀ := whole? then
    if mkApp (mkConst ``Cell.bits) c₀ == me then
      let t₀ := mkApp3 (mkConst ``Slice.mk) c₀ (toExpr 0) (toExpr 0)
      let h ← mkEqTrans (← mkAppM ``rest_read #[t₀]) (← mkAppM ``whole_read #[c₀])
      let ty ← mkEq x (mkApp (mkConst ``Cell.bits) (mkApp (mkConst ``Env.myAddr) A.e))
      if let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) (← inferType h) ty then
        return ← is .me (← mkAppOptM ``part_me #[A.e, A.old, t, mkExpectedPropHint h ty])
  let read := mkApp2 (mkConst ``Slice.readBits) t (mkApp (mkConst ``Slice.bitsRemaining) t)
  if let some (.data d pl pf) ← sideOf A read then if let some p := placeOf pl then
    let h ← mkEqTrans (← mkAppM ``rest_read #[t]) pf
    if d == A.old then
      return ← is (.field p) (mkAppN (mkConst ``part_field) #[A.e, A.old, x, pl, h])
    if let some (path, hd) ← leadsTo A.old d then
      return ← is (.fieldIn path.toList p) (← mkAppOptM ``part_fieldIn #[A.e, A.old, d, toExpr path.toList, x, pl, hd, h])
  if let some (s, gv, hsk, hX) ← written? A.header? x then return ← is .addr (mkAppN (mkConst ``part_addr) #[A.e, A.old, x, s, gv, hsk, hX])
  -- so many bits cut out
  let (``Slice.mk, #[d, _, _]) := t.getAppFnArgs | return none
  let (``Cell.mkOrdinary, #[b, rs]) := (ofCell d).getAppFnArgs | return none
  let (``Slice.readBits, #[s, m]) := b.getAppFnArgs | return none
  let (``Slice.mk, #[c, p, q]) := s.getAppFnArgs | return none
  let some n := m.nat? | return none
  let hX := mkExpectedPropHint (mkApp2 (mkConst ``whole_rest) b rs) (← mkEq x b)
  let pn ← mkAppM ``HAdd.hAdd #[p, m]
  let some hb ← omegaLinked? (← mkLe pn (← mkAppM ``Array.size #[← normTerm (mkApp (mkConst ``Cell.bits) c)])) | return none
  let hb := mkExpectedPropHint hb (← mkLe pn (← mkAppM ``Array.size #[mkApp (mkConst ``Cell.bits) c]))
  is (.any n) (← mkAppOptM ``part_cut #[A.e, A.old, x, m, mkAppN (mkConst ``size_read) #[x, m, c, p, q, hb, hX]])

/-- See `initPartNamed`: what has no name is free. -/
def initPartOf (A : About) (x : Expr) : MetaM (InitPart × Expr) := do
  let named ← try initPartNamed A x catch _ => pure none
  return named.getD (.free, mkApp3 (mkConst ``part_free) A.e A.old x)

/-- `InitBits e old parts T` for the pieces `T`. -/
def initPartsOf (A : About) (T : Expr) : (fuel : Nat := 200) → MetaM (Option (List InitPart × Expr))
  | 0 => return none
  | fuel + 1 => do
    let ty (l : List InitPart) (T : Expr) : Expr := mkApp4 (mkConst ``InitBits) A.e A.old (toExpr l) T
    let (``HAppend.hAppend, #[_, _, _, _, x, R]) := T.getAppFnArgs |
      return some ([], mkExpectedPropHint (← mkEqRefl T) (ty [] T))
    let (p, h) ← initPartOf A x
    let some (l, hr) ← initPartsOf A R fuel | return none
    return some (p :: l, mkExpectedPropHint (mkAppN (mkConst ``Check.initBits_cons) #[A.e, A.old, toExpr p, toExpr l, x, R, h, hr]) (ty (p :: l) T))

/-- `t.Are e old l`. -/
def are (A : About) (t : InitCells) (l : Expr) : Expr := mkApp4 (mkConst ``InitCells.Are) A.e A.old (toExpr t) l

mutual

/-- What is in a cell the contract puts together: its parts and its references, each with the proof. `whole`: also of any other cell, that it is free. -/
def insideOf (A : About) (D : Expr) (whole : Bool := false) : (fuel : Nat) → MetaM (Option (List InitPart × Expr × InitCells × Expr))
  | 0 => return none
  | fuel + 1 => do
    -- (one that is not put together here, as one the message brings, is free as a whole)
    let (``Builder.finalize, #[b]) := D.getAppFnArgs | return if whole then some ([.free], mkApp3 (mkConst ``initBits_free) A.e A.old (mkApp (mkConst ``Cell.bits) D), .free,
      mkApp3 (mkConst ``cells_free) A.e A.old (mkApp2 (mkConst ``Array.toList [0]) (mkConst ``Cell) (mkApp (mkConst ``Cell.refs) D))) else none
    let empty ← mkAppOptM ``List.toArray #[mkConst ``Bool, ← mkAppOptM ``List.nil #[mkConst ``Bool]]
    let bits := mkApp (mkConst ``Cell.bits) D
    let parts? ← do
      let some (T, hT) ← pieces D b empty (mkApp3 (mkConst ``pieces_start) D b (← mkEqRefl D)) 1000 | pure none
      let some (parts, hb) ← initPartsOf A T | pure none
      pure (some (parts, ← mkAppM ``initBits_eq #[hT, hb]))
    let (parts, hb) := parts?.getD ([.free], mkApp3 (mkConst ``initBits_free) A.e A.old bits)
    let refs := mkApp2 (mkConst ``Array.toList [0]) (mkConst ``Cell) (mkApp (mkConst ``Cell.refs) D)
    let none' ← mkListLit (mkConst ``Cell) []
    let (t, ht) ← cellsOf A (mkApp (mkConst ``Builder.refs) b) none' .nil (mkApp2 (mkConst ``cells_nil) A.e A.old) fuel
    return some (parts, hb, t, mkExpectedPropHint (← mkAppOptM ``cells_end #[A.e, A.old, toExpr t, b, ht]) (are A t refs))

/-- What the cells `rs` are (the references of a builder), followed by those of the list `l` (`h : t.Are e old l`), from the last to the first: references of cells of the data, cells put together, any. -/
def cellsOf (A : About) (rs l : Expr) (t : InitCells) (h : Expr) : (fuel : Nat) → MetaM (InitCells × Expr)
  | 0 => return free
  | fuel + 1 => do
    let after ← mkAppM ``HAppend.hAppend #[toList rs, l]
    let said (r : InitCells × Expr) : InitCells × Expr := (r.1, mkExpectedPropHint r.2 (are A r.1 after))
    -- one reference more, `c`
    let push (rs' c : Expr) : MetaM (InitCells × Expr) := do
      let l' ← mkAppM ``List.cons #[c, l]
      let (t', h') ← (do
        if let some (path, hd, _, j) ← refAt? A.old c then
          return (.data path.toList j t, ← mkAppM ``cells_data #[hd, ← mkEqRefl c, h])
        if let some (parts, hb, cs, hr) ← insideOf A c false fuel then
          return (.cell parts cs t, ← mkAppM ``cells_cell #[hb, hr, h])
        return (.any t, ← mkAppM ``cells_any #[c, h]) : MetaM (InitCells × Expr))
      let (t, h) ← cellsOf A rs' l' t' (mkExpectedPropHint h' (are A t' l')) fuel
      return said (t, ← mkAppOptM ``cells_push #[A.e, A.old, toExpr t, rs', c, l, h])
    let refs (b : Expr) : Expr := mkApp (mkConst ``Builder.refs) b
    if let (``Array.push, #[_, rs', c]) := rs.getAppFnArgs then return ← push rs' c
    let (``Builder.refs, #[b]) := rs.getAppFnArgs | return free
    match b.getAppFnArgs with
    | (``Builder.empty, _) => return said (t, h)
    | (``Builder.storeBits, #[b', _]) => return said (← cellsOf A (refs b') l t h fuel)
    | (``storeMaybe, #[b', o]) => match o.getAppFnArgs with
      | (``Option.some, #[_, c]) => push (refs b') c
      | (``Option.none, _) => return said (← cellsOf A (refs b') l t h fuel)
      | _ => return free
    | (``Builder.mk, #[_, rs']) => return said (← cellsOf A rs' l t h fuel)
    | (``storeSlice, #[b', s]) =>
      if let some hs ← noRefs? s then
        let (t, h) ← cellsOf A (refs b') l t h fuel
        return said (t, ← mkAppOptM ``cells_slice #[A.e, A.old, toExpr t, b', s, l, hs, h])
      let my := mkApp (mkConst ``Slice.ofCell) (mkApp (mkConst ``Env.myAddr) A.e)
      if let some hs ← sameEq? s my then
        let l' ← mkAppM ``HAppend.hAppend #[toList (mkApp (mkConst ``Cell.refs) (mkApp (mkConst ``Env.myAddr) A.e)), l]
        let (t, h) ← cellsOf A (refs b') l' (.me t) (← mkAppOptM ``cells_me #[A.e, A.old, toExpr t, l, h]) fuel
        return said (t, ← mkAppOptM ``cells_my #[A.e, A.old, toExpr t, b', s, l, hs, h])
      return free
    | _ => return free
where
  free : InitCells × Expr := (.free, mkApp3 (mkConst ``cells_free) A.e A.old (mkApp6 (mkConst ``HAppend.hAppend [0, 0, 0]) lists lists lists
    (mkApp2 (mkConst ``instHAppendOfAppend [0]) lists (mkApp (mkConst ``List.instAppend [0]) (mkConst ``Cell))) (toList rs) l))
  lists : Expr := mkApp (mkConst ``List [0]) (mkConst ``Cell)
  toList (rs : Expr) : Expr := mkApp2 (mkConst ``Array.toList [0]) (mkConst ``Cell) rs

end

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

/-- The references that lead from `c` to a cell with this hash. -/
def pathTo (h : Array UInt8) : (fuel : Nat) → Cell → StateM (Std.HashSet (Array UInt8)) (Option (List Nat))
  | 0, _ => return none
  | fuel + 1, c => do
    if c.hashBytes == h then return some []
    if (← get).contains c.hashBytes then return none
    modify (·.insert c.hashBytes)
    for i in [0:c.refs.size] do
      if let some p ← pathTo h fuel c.refs[i]! then return some (i :: p)
    return none

/-- The code `c`, a cell that depends on nothing, by the constant of the module that is the contract's own: that one (as `MYCODE` gives it: of an account whose code is a library
cell this), or a cell in it. Where it is is found by the compiled code; that it is this one is proved like the rest. -/
def ownCode? (c : Expr) : MetaM (Option Expr) := do
  if c.hasFVar || c.hasMVar then return none
  let some own := (← getLCtx).findDecl? fun d => if !d.isImplementationDetail && d.type.isAppOfArity ``Env.Params 3 && (d.type.getArg! 1).isConst then some (d.type.getArg! 1) else none
    | return none
  if c == own then return some own
  let .str ns _ := own.constName! | return none
  let code := mkConst (.str ns "code")
  unless (← getEnv).contains code.constName! do return none
  -- (the names the search gives to the cells it meets have no compiled code)
  let c' ← Meta.transform c (pre := fun e => do
    if e.isConst && e.constName!.getPrefix != ns && (← inferType e).isConstOf ``Cell then if let some v ← delta? e then return .visit v
    return .continue)
  let path? ← try pure (pathTo (← Check.evalCell c').hashBytes 100 (← Check.evalCell code) |>.run' {} |>.run) catch _ => pure none
  return path?.map fun path => mkApp2 (mkConst ``Tx.cellAt) code (toExpr path)

/-- See the module docstring: `x`, the sender's address (`hx`), compared with `y` (`h : (x == y) = true`). -/
def siblingOf (A : About) (x y hx h : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (_, info, _) := A.header? | return none
  -- (for the log: what of it is not as it is known here)
  let no (what : String) : MetaM (Option (Expr × Expr)) := do
    if (← IO.getEnv "ENGINE_MASTERS") == some "2" then logLine s!"[sibling] not seen: {what}"
    return none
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
  let empty ← mkAppOptM ``List.toArray #[mkConst ``Bool, ← mkAppOptM ``List.nil #[mkConst ``Bool]]
  let some (T, hT) ← pieces C' b' empty (mkApp3 (mkConst ``pieces_start) C' b' (← mkEqRefl C')) 1000 | return ← no "the pieces of the address"
  let some (n, hX) ← tailOf T 11 | return ← no "the hash in the address"
  -- the hash of the `StateInit`
  let some H := n.find? (·.isAppOfArity ``cellHash 1) | return ← no "a hash there"
  let some hn ← sameEq? n H | return ← no "the hash itself"
  let C := H.appArg!
  let (``Builder.finalize, #[b]) := C.getAppFnArgs | return ← no "the `StateInit` is put together elsewhere"
  let some (#[code, D], _) ← refsOf? b | return ← no "its references"
  let at? ← refAt? A.old code
  let own? ← if at?.isSome then pure none else ownCode? code
  if at?.isNone && own?.isNone then return ← no s!"where its code is from: {((← ppExpr code).pretty 1000000).take 200}"
  -- its data
  let some (parts, hb, refs, hr) ← insideOf A D true 200 | return ← no "its data"
  let hy := mkExpectedPropHint (mkApp (mkConst ``whole_read) C') (← mkEq y (mkApp (mkConst ``Cell.bits) C'))
  let (w, pf) ← do match at? with
    | some (path, hd, d, i) =>
      let some hC ← sameEq? C (mkApp2 (mkConst ``Tx.initCell) (← mkAppM ``getElem! #[mkApp (mkConst ``Cell.refs) d, toExpr i]) D) | return ← no "the `StateInit` has other fields"
      pure (mkApp4 (mkConst ``Who.siblingIn) (toExpr path.toList) (toExpr i) (toExpr parts) (toExpr refs),
        ← mkAppM ``isSibling #[hd, ← isInternal A.e, he, hx, h, hy, hT, hX, hn, hC, hb, hr])
    | none =>
      let some code := own? | return none
      let some hC ← sameEq? C (mkApp2 (mkConst ``Tx.initCell) code D) | return ← no "the `StateInit` has other fields"
      pure (mkApp3 (mkConst ``Who.siblingOf) code (toExpr parts) (toExpr refs), ← mkAppM ``isSiblingOf #[← isInternal A.e, he, hx, h, hy, hT, hX, hn, hC, hb, hr])
  let ty := mkApp3 (mkConst ``Who.Is) A.e A.old w
  let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) (← inferType pf) ty | return none
  return some (w, mkExpectedPropHint pf ty)

end TvmLean.Engine
