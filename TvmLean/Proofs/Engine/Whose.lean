import TvmLean.Proofs.Engine.RulesMsg
import TvmLean.Proofs.Engine.Contexts
import TvmLean.Proofs.Engine.Search
import TvmLean.Proofs.Check.Standard

/-!
# The engine: whose a message is, as the run read it

The run compares slices of the message and of the data by the positions it read them at; `Tx.Who` names a field of the data by the parts before it. `At c l s`: the
slice `s` is of the cell `c` and starts where the parts `l` end. From the reads of a path it is put together one part after another, and a comparison of
two slices, or a number read, gives `Who.Is`.
-/

namespace TvmLean.Engine

open TvmLean TvmLean.Tx Check Layout

variable {c msg old : Cell} {l : List Part} {s r : Slice} {p gv a : Nat} {e : Env}

theorem endOf_append (l : List Part) (k : Part) (p : Nat) : endOf c (l ++ [k]) p = endOf c l p + k.size c (endOf c l p) := by
  induction l generalizing p with
  | nil => rfl
  | cons x l ih => exact ih _

/-- The bit `p` of the cell `c` is where the parts `l` end. -/
def AtBit (c : Cell) (l : List Part) (p : Nat) : Prop := endOf c l 0 = p

/-- The slice `s` is of the cell `c`, from where the parts `l` end. -/
def At (c : Cell) (l : List Part) (s : Slice) : Prop := s.cell = c ∧ AtBit c l s.bitPos

theorem atBit_start : AtBit c [] 0 := rfl

/-- `n` bits more, after parts of which the last is no number of bits (or there is none). -/
theorem atBit_bits (h : AtBit c l p) (n : Nat) : AtBit c (l ++ [.bits n]) (p + n) := by
  unfold AtBit at *; rw [endOf_append, h]; rfl

theorem atBit_more (h : AtBit c (l ++ [.bits a]) p) (n : Nat) : AtBit c (l ++ [.bits (a + n)]) (p + n) := by
  unfold AtBit at *
  rw [endOf_append] at h ⊢
  simp only [Part.size] at h ⊢
  omega

theorem gramsLen_eq (c : Cell) (q r : Nat) : gramsLen c q r = bitsToNat (c.bits.extract q (q + 4)) := rfl

/-- An amount whose length `q` was read as the last 4 of `a` bits. -/
theorem atBit_coins {d : Cell} {q r : Nat} (h : AtBit c (l ++ [.bits a]) p) (hd : d = c) (h4 : 4 < a) (hq : q + 4 = p) :
    AtBit c (l ++ [.bits (a - 4)] ++ [.coins]) (p + gramsLen d q r * 8) := by
  subst hd
  unfold AtBit at *
  rw [endOf_append] at h
  rw [endOf_append, endOf_append]
  simp only [Part.size] at h ⊢
  have e : endOf d l 0 + (a - 4) = q := by omega
  rw [e, gramsLen_eq]
  omega

theorem atBit_coins0 {d : Cell} {q r : Nat} (h : AtBit c (l ++ [.bits 4]) p) (hd : d = c) (hq : q + 4 = p) :
    AtBit c (l ++ [.coins]) (p + gramsLen d q r * 8) := by
  subst hd
  unfold AtBit at *
  rw [endOf_append] at h ⊢
  simp only [Part.size] at h ⊢
  have e : endOf d l 0 = q := by omega
  rw [e, gramsLen_eq]
  omega

theorem at_start : At c [] (Slice.ofCell c) := ⟨rfl, rfl⟩

theorem at_mk {d : Cell} {q : Nat} (hd : d = c) (h : AtBit c l p) : At c l ⟨d, p, q⟩ := ⟨hd, h⟩

/-- The address a slice starts with, as `msgAddrSize` measures it: whatever the version and the references. -/
theorem addrSize_of {s r : Slice} (h : s.skipMessageAddr gv = .ok r) :
    r.cell = s.cell ∧ r.bitPos = s.bitPos + msgAddrSize s.cell s.bitPos ∧ r.bitPos ≤ s.cell.bits.size := by
  obtain ⟨q, rfl, h1, h2⟩ := Slice.skipMessageAddr_shape h
  obtain ⟨c, p, k⟩ := s
  refine ⟨rfl, ?_, h2⟩
  obtain ⟨n, hn, hs, hl⟩ := Local.msgAddr 0 c p k _ (Nat.le_trans h1 h2) (skipMessageAddr_mono h)
  simp only [Slice.mk.injEq, true_and, and_true] at hn
  subst hn
  have := hl c p 0 hs rfl
  simp only at this
  show p + n = p + msgAddrSize c p
  unfold msgAddrSize
  rw [this]
  simp

theorem afterAddr_cell (h : s.skipMessageAddr gv = .ok (afterAddr s gv)) : (afterAddr s gv).cell = s.cell := (addrSize_of h).1

/-- The address after the parts `l`. -/
theorem at_addr (h : At c l s) (hs : s.skipMessageAddr gv = .ok (afterAddr s gv)) : At c (l ++ [.msgAddr]) (afterAddr s gv) := by
  obtain ⟨h1, h2, _⟩ := addrSize_of hs
  obtain ⟨rfl, h3⟩ := h
  refine ⟨h1, ?_⟩
  unfold AtBit at *
  rw [endOf_append, h3, h2]
  rfl

theorem atBit_addr {d : Cell} {q : Nat} (h : AtBit c l p) (hd : d = c) (hs : Slice.skipMessageAddr ⟨d, p, q⟩ gv = .ok (afterAddr ⟨d, p, q⟩ gv)) :
    AtBit c (l ++ [.msgAddr]) (addrEnd d p gv) := (at_addr (s := ⟨d, p, q⟩) ⟨hd, h⟩ hs).2

/-- The bits of an address the run cut out of a slice of the data. -/
theorem get_addr (h : At c l s) (hs : s.skipMessageAddr gv = .ok (afterAddr s gv)) :
    (Slice.readBits ⟨Slice.prefixCell s (afterAddr s gv), 0, 0⟩ (Slice.bitsRemaining ⟨Slice.prefixCell s (afterAddr s gv), 0, 0⟩)) =
      Place.get ⟨l, .msgAddr⟩ c := by
  obtain ⟨h1, h2, h4⟩ := addrSize_of hs
  obtain ⟨rfl, h3⟩ := h
  unfold AtBit at h3
  unfold Place.get
  simp only [Part.size, h3, ← h2]
  simp only [Slice.readBits, Slice.bitsRemaining, Slice.prefixCell, Cell.mkOrdinary, Array.size_extract, Array.extract_extract, Nat.add_zero, Nat.zero_add,
    Nat.sub_zero]
  simp only [afterAddr] at h2 h4
  congr 1
  omega

/-- The sender's address, cut out of the message. -/
theorem sender_cut {info : IntMsgInfo} (h : IntHeader msg info) {q : Nat} (hs : Slice.skipMessageAddr ⟨msg, 4, q⟩ gv = .ok (afterAddr ⟨msg, 4, q⟩ gv)) :
    (Slice.readBits ⟨Slice.prefixCell ⟨msg, 4, q⟩ (afterAddr ⟨msg, 4, q⟩ gv), 0, 0⟩
      (Slice.bitsRemaining ⟨Slice.prefixCell ⟨msg, 4, q⟩ (afterAddr ⟨msg, 4, q⟩ gv), 0, 0⟩)) = info.src := by
  obtain ⟨h1, h2, h4⟩ := addrSize_of hs
  obtain ⟨_, h5, h6, h7⟩ := h.read
  have e : (4 : Nat) + info.src.size = 4 + msgAddrSize msg 4 := by
    unfold msgAddrSize
    rcases h7 0 with h | h
    · rw [h]; simp
    · have h0 := skipMessageAddr_mono hs
      obtain ⟨n, _, hs', hl⟩ := Local.msgAddr 0 msg 4 q _ (by simp only at h2 h4; omega) h0
      have := hl msg 4 0 hs' rfl
      simp only at this
      rw [this] at h
      cases h
  simp only at h2
  rw [← e] at h2
  simp [Slice.readBits, Slice.bitsRemaining, Slice.prefixCell, Cell.mkOrdinary, h2, h6]

/-- **The sender is an address of the data.** -/
theorem isSender {pl : Place} {info : IntMsgInfo} (hk : e.kind = .internal) (he : e.sender = info.src) {x y : BitString}
    (hx : x = info.src) (hy : y = pl.get old) (hxy : (x == y) = true) : (Who.sender pl).Is e old := by
  refine ⟨hk, ?_⟩
  rw [he, ← hx, ← hy]
  exact eq_of_beq hxy

/-- An empty body has the operation 0. -/
theorem isEmpty {b : Slice} (hk : e.kind = .internal) (hb : e.body = b) (h : b.cell.bits.size ≤ b.bitPos) : (Who.op 0).Is e old := by
  refine ⟨hk, ?_⟩
  have : b.readBits 32 = #[] := by
    unfold Slice.readBits
    exact Array.extract_empty_of_size_le_start (by omega)
  rw [hb, this]
  rfl

/-- The operation compared as bits (`SDBEGINS`). -/
theorem isOpBits {n k : Nat} {b : BitString} {c : Bool} (hk : e.kind = .internal) (h : (c && (e.body.readBits k == b)) = true) (h32 : k = 32)
    (hn : bitsToNat b = n) : (Who.op n).Is e old := by
  subst h32
  rw [Bool.and_eq_true] at h
  exact ⟨hk, by rw [eq_of_beq h.2]; exact hn⟩

theorem whole_bits (b : BitString) (rs : Array Cell) : Slice.readBits ⟨Cell.mkOrdinary b rs, 0, 0⟩ (Slice.bitsRemaining ⟨Cell.mkOrdinary b rs, 0, 0⟩) = b := by
  simp [Slice.readBits, Slice.bitsRemaining, Cell.mkOrdinary]

/-- A slice cut out as a cell of its own, read whole. -/
theorem own_whole (s : Slice) (n : Nat) (rs : Array Cell) : Slice.readBits ⟨Cell.mkOrdinary (Slice.readBits s n) rs, 0, 0⟩
    (Slice.bitsRemaining ⟨Cell.mkOrdinary (Slice.readBits s n) rs, 0, 0⟩) = Slice.readBits s n := whole_bits _ rs

/-- `n` bits of the data as the run read them. -/
theorem get_bits {p q : Nat} (h : AtBit c l p) (n : Nat) : Slice.readBits ⟨c, p, q⟩ n = Place.get ⟨l, .bits n⟩ c := by
  unfold AtBit at h
  unfold Place.get
  simp only [Part.size, h]
  rfl

/-- A cell built of a slice alone is what was left of the slice. -/
theorem whole_ordinary (b : BitString) (rs : Array Cell) : Slice.toCellRemaining ⟨Cell.mkOrdinary b rs, 0, 0⟩ = Cell.mkOrdinary b rs := by
  simp [Slice.toCellRemaining, Cell.mkOrdinary]
theorem stored_all (s : Slice) : (storeSlice Builder.empty s).finalize = s.toCellRemaining := by
  unfold storeSlice Builder.finalize Slice.toCellRemaining
  simp [Builder.empty, Cell.mkOrdinary]

theorem isOp {n : Nat} {x : BitString} (hk : e.kind = .internal) (hb : e.body.readBits 32 = x) (hn : Int.ofNat (bitsToNat x) = (n : Int)) : (Who.op n).Is e old :=
  ⟨hk, by rw [hb]; exact Int.ofNat.inj hn⟩

theorem isSender' {pl : Place} {info : IntMsgInfo} (hk : e.kind = .internal) (he : e.sender = info.src) {x y : BitString}
    (hx : x = info.src) (hy : y = pl.get old) (hxy : (y == x) = true) : (Who.sender pl).Is e old :=
  isSender hk he hx hy (by rw [eq_of_beq hxy]; exact beq_self_eq_true _)

/-- The cell `d` is what the references `path` lead to from the data, if these are ordinary cells. -/
def Leads (old : Cell) (path : List Nat) (d : Cell) : Prop := ∀ c, reached old path = some c → d = c

theorem leads_start : Leads old [] old := fun _ h => Option.some.inj h

theorem reached_append (c : Cell) (path : List Nat) (i : Nat) :
    reached c (path ++ [i]) = (reached c path).bind fun d => if d.refs[i]!.special then none else some d.refs[i]! := by
  induction path generalizing c with
  | nil => rfl
  | cons j path ih =>
    show (if _ then _ else reached _ (path ++ [i])) = (if _ then _ else reached _ path).bind _
    split
    · rfl
    · exact ih _

theorem Leads.step {d : Cell} {path : List Nat} (h : Leads old path d) (libs : Array Cell) (gv i : Nat) : Leads old (path ++ [i]) (resolvedCell libs gv d.refs[i]!) := by
  intro c hc
  rw [reached_append] at hc
  cases hd : reached old path with
  | none => rw [hd] at hc; cases hc
  | some d' =>
    rw [hd] at hc
    obtain rfl := h _ hd
    simp only [Option.bind_some] at hc
    split at hc
    · cases hc
    · rename_i hs
      cases hc
      exact (loaded_self (libs := libs) (gv := gv) (by simpa using hs)).is.symm

theorem isSenderIn {pl : Place} {d : Cell} {path : List Nat} (hd : Leads old path d) (h : (Who.sender pl).Is e d) :
    (Who.senderIn path pl).Is e old := ⟨h.1, fun c hc => by rw [h.2, hd c hc]⟩

/-- **The message is signed** with a key of the data: the run read the key at the bit `p`. -/
theorem isSigner {p q : Nat} {sig : SigPlace} {h : Nat} {b : BitString} (hk : e.kind = .external ∨ e.kind = .internal) (hp : AtBit old l p)
    (hs : chkSignU e.gv h (bitsToNat (Slice.readBits ⟨old, p, q⟩ 256)) b = true) (hh : cellHash (sig.cell e.body) = h) (hb : sig.bits e.body = b) :
    (Who.signer ⟨l, .bits 256⟩ sig).Is e old := by
  refine ⟨hk, ?_⟩
  rw [hh, hb]
  have : (Place.mk l (.bits 256)).num old = bitsToNat (Slice.readBits ⟨old, p, q⟩ 256) := by
    unfold AtBit at hp
    unfold Place.num Place.get
    simp only [hp, Part.size]
    rfl
  rw [this]; exact hs

/-- Bits cut out of a cell as a slice of their own, then read whole. -/
theorem read_cut (c : Cell) (p q q' n : Nat) : Slice.readBits ⟨c, p, q⟩ n = Slice.readBits ⟨Slice.prefixCell ⟨c, p, q⟩ ⟨c, p + n, q'⟩, 0, 0⟩ n := by
  simp only [Slice.readBits, Slice.prefixCell, Cell.mkOrdinary, Array.extract_extract, Nat.add_zero, Nat.zero_add]
  congr 1
  omega

theorem read_own (s : Slice) (n : Nat) (rs : Array Cell) : Slice.readBits s n = Slice.readBits ⟨Cell.mkOrdinary (Slice.readBits s n) rs, 0, 0⟩ n := by
  simp only [Slice.readBits, Cell.mkOrdinary, Array.extract_extract, Nat.add_zero, Nat.zero_add]
  congr 1
  omega

theorem isBounced {k : Nat} (hk : e.kind = .internal) (h : IntHeader msg e.info)
    (hb : (BitVec.ofInt 257 (Int.ofNat (bitsToNat (Slice.readBits ⟨msg, 0, k⟩ 4))) &&& BitVec.ofInt 257 1).toInt ≠ 0) : Who.bounced.Is e old := by
  refine ⟨hk, ?_⟩
  obtain ⟨h1, _⟩ := h.read
  rw [show Slice.readBits ⟨msg, 0, k⟩ 4 = msg.bits.extract 0 4 from rfl, h1] at hb
  revert hb
  cases e.info.bounced
  · cases e.info.ihrDisabled <;> cases e.info.bounce <;> decide
  · exact fun _ => rfl

theorem authorised_of {who : List Who} {w : Who} (hw : w ∈ who) (h : w.Is e old) : Authorised who e old := ⟨w, hw, h⟩

/-! ## The proofs, from the terms of a run -/

open Lean Meta

deriving instance ToExpr for Part
deriving instance ToExpr for Place

/-- What is known of a position or a slice: the parts before it, and the proof. -/
structure Reached where
  parts : Array Part
  pf : Expr

def Reached.list (f : Reached) : Expr := toExpr f.parts.toList

/-- A hypothesis of this type. -/
def hyp? (ty : Expr) : MetaM (Option Expr) := do
  return (← getLCtx).findDecl? fun d => if !d.isImplementationDetail && d.type == ty then some d.toExpr else none

/-- The hypothesis that the address at the bit `p` of `d` was read, in a slice with the references from `r` on. -/
def skippedAt? (d p gv : Expr) : MetaM (Option (Expr × Expr)) := do
  return (← getLCtx).findDecl? fun x => do
    if x.isImplementationDetail then none
    let (``Eq, #[_, l, _]) := x.type.getAppFnArgs | none
    let (``Slice.skipMessageAddr, #[s, g]) := l.getAppFnArgs | none
    let (``Slice.mk, #[d', p', r]) := s.getAppFnArgs | none
    guard (d' == d && p' == p && g == gv)
    return (r, x.toExpr)

/-- The hypothesis that the address the slice `s` starts with was read. -/
def skipped? (s gv : Expr) : MetaM (Option Expr) := do
  let (``Slice.mk, #[d, p, r]) := s.getAppFnArgs | return none
  let some (r', h) ← skippedAt? d p gv | return none
  return if r' == r then some h else none

mutual

/-- `d = c`. -/
def cellIs (c d : Expr) : (fuel : Nat) → MetaM (Option Expr)
  | 0 => return none
  | fuel + 1 => do
    if d == c then return some (← mkEqRefl c)
    if d.isAppOfArity ``Slice.cell 1 then return (← atSlice c d.appArg! fuel).map fun f => mkProj ``And 0 f.pf
    return none

/-- `AtBit c parts p`. -/
def atPos (c p : Expr) : (fuel : Nat) → MetaM (Option Reached)
  | 0 => return none
  | fuel + 1 => do
    let atBit (ps : Array Part) (p : Expr) : Expr := mkApp3 (mkConst ``AtBit) c (toExpr ps.toList) p
    let start := mkApp (mkConst ``atBit_start) c
    let more (f : Reached) (p₀ : Expr) (k : Nat) : Reached :=
      if k == 0 then f else match f.parts.back? with
        | some (.bits a) =>
          let ps := f.parts.pop.push (.bits (a + k))
          ⟨ps, mkExpectedPropHint (mkAppN (mkConst ``atBit_more) #[c, toExpr f.parts.pop.toList, p₀, toExpr a, f.pf, toExpr k]) (atBit ps p)⟩
        | _ =>
          let ps := f.parts.push (.bits k)
          ⟨ps, mkExpectedPropHint (mkAppN (mkConst ``atBit_bits) #[c, f.list, p₀, f.pf, toExpr k]) (atBit ps p)⟩
    if let some k := p.nat? then return some (more ⟨#[], start⟩ (toExpr 0) k)
    match p.getAppFnArgs with
    | (``Slice.bitPos, #[s]) => return (← atSlice c s fuel).map fun f => { f with pf := mkProj ``And 1 f.pf }
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
      let some f ← atPos c a fuel | return none
      if let some k := b.nat? then return some (more f a k)
      let (``HMul.hMul, #[_, _, _, _, g, _]) := b.getAppFnArgs | return none
      let (``gramsLen, #[d, q, r]) := g.getAppFnArgs | return none
      let some hd ← cellIs c d fuel | return none
      let some (.bits k) := f.parts.back? | return none
      unless 4 ≤ k do return none
      let q4 := mkNatAdd q (toExpr 4)
      let hq := mkExpectedPropHint (← mkEqRefl a) (← mkEq q4 a)
      let l := toExpr f.parts.pop.toList
      if k == 4 then
        let ps := f.parts.pop.push .coins
        return some ⟨ps, mkExpectedPropHint (mkAppN (mkConst ``atBit_coins0) #[c, l, a, d, q, r, f.pf, hd, hq]) (atBit ps p)⟩
      let ps := (f.parts.pop.push (.bits (k - 4))).push .coins
      let h4 ← mkDecideProof (← mkLt (toExpr 4) (toExpr k))
      return some ⟨ps, mkExpectedPropHint (mkAppN (mkConst ``atBit_coins) #[c, l, a, toExpr k, d, q, r, f.pf, hd, h4, hq]) (atBit ps p)⟩
    | (``addrEnd, #[d, q, gv]) =>
      let some hd ← cellIs c d fuel | return none
      let some f ← atPos c q fuel | return none
      let some (r, hs) ← skippedAt? d q gv | return none
      let ps := f.parts.push .msgAddr
      return some ⟨ps, mkExpectedPropHint (mkAppN (mkConst ``atBit_addr) #[c, f.list, q, gv, d, r, f.pf, hd, hs]) (atBit ps p)⟩
    | _ => return none

/-- `At c parts s`. -/
def atSlice (c s : Expr) : (fuel : Nat) → MetaM (Option Reached)
  | 0 => return none
  | fuel + 1 => do
    match s.getAppFnArgs with
    | (``Slice.mk, #[d, p, r]) =>
      let some hd ← cellIs c d fuel | return none
      let some f ← atPos c p fuel | return none
      return some { f with pf := mkAppN (mkConst ``at_mk) #[c, f.list, p, d, r, hd, f.pf] }
    | (``Slice.ofCell, #[d]) => return if d == c then some ⟨#[], mkApp (mkConst ``at_start) c⟩ else none
    | _ => return none

end

/-- The environment and the data a condition is about, and the hypothesis on the header of the message. -/
structure About where
  e : Expr
  old : Expr
  /-- `IntHeader msg info`: `msg`, `info`, the hypothesis. -/
  header? : Option (Expr × Expr × Expr)
  /-- Who the message is of if the sender's address `x` (`x = info.src`) is `y`, an address that was computed: `siblingOf` (Siblings.lean). -/
  sibling : (x y hx h : Expr) → MetaM (Option (Expr × Expr)) := fun _ _ _ _ => return none

/-- An address cut out of a slice: the slice, and the version. -/
def cut? (x : Expr) : Option (Expr × Expr) := do
  let (``Slice.readBits, #[t, _]) := x.getAppFnArgs | none
  let (``Slice.mk, #[c, _, _]) := t.getAppFnArgs | none
  let (``Slice.prefixCell, #[s, r]) := c.getAppFnArgs | none
  let (``Slice.mk, #[d, p, _]) := s.getAppFnArgs | none
  let (``Slice.mk, #[_, e, _]) := r.getAppFnArgs | none
  let (``addrEnd, #[d', p', gv]) := e.getAppFnArgs | none
  guard (d == d' && p == p')
  return (s, gv)

def isInternal (e : Expr) : MetaM Expr := do
  let i := mkConst ``MsgKind.internal
  return mkExpectedPropHint (← mkEqRefl i) (← mkEq (mkApp (mkConst ``Env.kind) e) i)

/-- The references that lead from the data `old` to the cell `d`, and the proof. -/
def leadsTo (old d : Expr) : (fuel : Nat := 20) → MetaM (Option (Array Nat × Expr))
  | 0 => return none
  | fuel + 1 => do
    if d == old then return some (#[], mkApp (mkConst ``leads_start) old)
    let (``resolvedCell, #[libs, gv, r]) := d.getAppFnArgs | return none
    let (``getElem!, a) := r.getAppFnArgs | return none
    let some i := (a[7]?).bind (·.nat?) | return none
    let some xs := a[6]? | return none
    let some d' := (if xs.isAppOfArity ``Cell.refs 1 then some xs.appArg! else if old.isAppOfArity ``Cell.mk 4 && old.getArg! 1 == xs then some old else none) | return none
    let some (path, h) ← leadsTo old d' fuel | return none
    let path' := path.push i
    return some (path', mkExpectedPropHint (mkAppN (mkConst ``Leads.step) #[old, d', toExpr path.toList, h, libs, gv, toExpr i])
      (mkApp3 (mkConst ``Leads) old (toExpr path'.toList) d))

/-- What a slice compared is: the sender's address (`x = info.src`), or a place of a cell of the data (`x = pl.get d`). -/
inductive Side | sender (pf : Expr) | data (d : Expr) (place : Expr) (pf : Expr)

def sideOf (A : About) (x : Expr) : MetaM (Option Side) := do
  let some (msg, info, hhdr) := A.header? | return none
  -- an address read of the message or of the data
  if let some (s, gv) := cut? x then
    let some hs ← skipped? s gv | return none
    let (``Slice.mk, #[d, p, q]) := s.getAppFnArgs | return none
    if d == msg && p.nat? == some 4 then return some (.sender (mkAppN (mkConst ``sender_cut) #[msg, gv, info, hhdr, q, hs]))
    let some f ← atSlice d s 1000 | return none
    return some (.data d (mkApp2 (mkConst ``Place.mk) f.list (mkConst ``Part.msgAddr)) (mkAppN (mkConst ``get_addr) #[d, f.list, s, gv, f.pf, hs]))
  let (``Slice.readBits, #[t, _]) := x.getAppFnArgs | return none
  let (``Slice.mk, #[c, _, _]) := t.getAppFnArgs | return none
  let c := match c.getAppFnArgs with
    | (``Slice.cell, #[t]) => match t.getAppFnArgs with | (``Slice.ofCell, #[c]) => c | _ => c
    | _ => c
  let (``Cell.mkOrdinary, #[b, rs]) := c.getAppFnArgs | return none
  -- the sender's address as the parameters of the message give it
  if b == (← envReduce (mkApp (mkConst ``IntMsgInfo.src) info)) then
    let pf := mkApp2 (mkConst ``whole_bits) b rs
    let ty ← mkEq x b
    let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) (← inferType pf) ty | return none
    return some (.sender (mkExpectedPropHint pf ty))
  -- so many bits of the data
  let (``Slice.readBits, #[s, n]) := b.getAppFnArgs | return none
  let (``Slice.mk, #[d, p, q]) := s.getAppFnArgs | return none
  let some k := n.nat? | return none
  let some f ← atPos d p 1000 | return none
  let pf₁ := mkAppN (mkConst ``own_whole) #[s, n, rs]
  let ty ← mkEq x b
  let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) (← inferType pf₁) ty | return none
  let pf₂ := mkAppN (mkConst ``get_bits) #[d, f.list, p, q, f.pf, n]
  return some (.data d (mkApp2 (mkConst ``Place.mk) f.list (toExpr (Part.bits k))) (← mkEqTrans (mkExpectedPropHint pf₁ ty) pf₂))

theorem beq_comm' {x y : BitString} (h : (y == x) = true) : (x == y) = true := by rw [eq_of_beq h]; exact beq_self_eq_true _

/-- Who the message is of by the equality `x == y` of two slices (`h`). -/
def senderBy (A : About) (x y h : Expr) : MetaM (Array (Expr × Expr)) := do
  let some (_, info, _) := A.header? | return #[]
  let sx? ← sideOf A x
  let sy? ← sideOf A y
  match sx?, sy? with
    | some (.sender hx), none => return (← A.sibling x y hx h).toArray
    | none, some (.sender hy) => return (← A.sibling y x hy (← mkAppM ``beq_comm' #[h])).toArray
    | _, _ => pure ()
  let some sx := sx? | return #[]
  let some sy := sy? | return #[]
  let go (x y hx d pl hy : Expr) (lem : Name) : MetaM (Array (Expr × Expr)) := do
    let some (path, hd) ← leadsTo A.old d | return #[]
    let src := mkApp (mkConst ``IntMsgInfo.src) info
    let he := mkExpectedPropHint (← mkEqRefl src) (← mkEq (mkApp (mkConst ``Env.sender) A.e) src)
    let pf := mkAppN (mkConst lem) #[d, A.e, pl, info, ← isInternal A.e, he, x, y, hx, hy, h]
    if path.isEmpty then return #[(mkApp (mkConst ``Who.sender) pl, pf)]
    return #[(mkApp2 (mkConst ``Who.senderIn) (toExpr path.toList) pl, mkAppN (mkConst ``isSenderIn) #[A.old, A.e, pl, d, toExpr path.toList, hd, pf])]
  match sx, sy with
  | .sender hx, .data d pl hy => go x y hx d pl hy ``isSender
  | .data d pl hy, .sender hx => go y x hx d pl hy ``isSender'
  | _, _ => return #[]

/-- The operation compared as bits with a constant of the code: the number, and the proof of `Who.Is`. -/
def opBitsBy (A : About) (h ty : Expr) : MetaM (Option (Nat × Expr)) := do
  let (``Eq, #[_, x, y]) := ty.getAppFnArgs | return none
  unless y.isConstOf ``Bool.true do return none
  let (``and, #[c, q]) := x.getAppFnArgs | return none
  let (``BEq.beq, #[_, _, l, b]) := q.getAppFnArgs | return none
  if b.hasFVar then return none
  let (``Slice.readBits, #[s, k]) := l.getAppFnArgs | return none
  let body ← whnfR (A.e.getArg! 4)
  let (``Slice.mk, #[c', p, _]) := s.getAppFnArgs | return none
  unless c' == mkApp (mkConst ``Slice.cell) body && (p == mkApp (mkConst ``Slice.bitPos) body ||
    (p.isAppOfArity ``HAdd.hAdd 6 && p.getArg! 4 == mkApp (mkConst ``Slice.bitPos) body && (p.getArg! 5).nat? == some 0)) do return none
  let .lit (.natVal 32) ← kwhnf k | return none
  let .lit (.natVal n) ← kwhnf (mkApp (mkConst ``bitsToNat) b) | return none
  let n' := toExpr n
  let hyp := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp2 (mkConst ``and) c (← mkAppM ``BEq.beq #[mkApp2 (mkConst ``Slice.readBits) (mkApp (mkConst ``Env.body) A.e) k, b])) (mkConst ``Bool.true)
  let pf := mkAppN (mkConst ``isOpBits) #[A.old, A.e, n', k, b, c, ← isInternal A.e, mkExpectedPropHint h hyp,
    mkExpectedPropHint (← mkEqRefl (toExpr 32)) (← mkEq k (toExpr 32)), mkExpectedPropHint (← mkEqRefl n') (← mkEq (mkApp (mkConst ``bitsToNat) b) n')]
  return some (n, pf)

deriving instance ToExpr for SigPlace

/-- Of a signature checked: the key's place in the data, the places of the signature and of what is signed in the body. -/
def signerBy (A : About) (hash key sig h : Expr) : MetaM (Array (Expr × Expr)) := do
  let nat (e : Expr) : Expr := match e.getAppFnArgs with
    | (``Int.toNat, #[i]) => match i.getAppFnArgs with | (``Int.ofNat, #[n]) => n | (``Nat.cast, #[_, _, n]) => n | _ => e
    | _ => e
  let key := nat key
  let hash := nat hash
  let (``bitsToNat, #[kb]) := key.getAppFnArgs | return #[]
  let (``Slice.readBits, #[ks, kn]) := kb.getAppFnArgs | return #[]
  let (``Slice.mk, #[d, p, q]) := ks.getAppFnArgs | return #[]
  unless kn.nat? == some 256 && d == A.old do return #[]
  let some f ← atPos A.old p 1000 | return #[]
  let body ← whnfR (A.e.getArg! 4)
  -- the signature: `k` bits into the body
  let (``Slice.readBits, #[s, n512]) := sig.getAppFnArgs | return #[]
  let some (sig₀, hcut?) ← (do
    let (``Slice.mk, #[c, _, _]) := s.getAppFnArgs | return none
    if let (``Cell.mkOrdinary, #[x, rs]) := c.getAppFnArgs then
      if let (``Slice.readBits, #[t, n]) := x.getAppFnArgs then
        if n == n512 then
          let ty ← mkEq x sig
          let pf := mkAppN (mkConst ``read_own) #[t, n, rs]
          let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) (← inferType pf) ty | return none
          return some (x, some (mkExpectedPropHint pf ty))
    let (``Slice.prefixCell, #[t, r]) := c.getAppFnArgs | return some (sig, none)
    let (``Slice.mk, #[c, p, q]) := t.getAppFnArgs | return none
    let (``Slice.mk, #[_, _, q']) := r.getAppFnArgs | return none
    let whole := mkApp2 (mkConst ``Slice.readBits) t n512
    let pf := mkAppN (mkConst ``read_cut) #[c, p, q, q', n512]
    let ty ← mkEq whole sig
    let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) (← inferType pf) ty | return none
    return some (whole, some (mkExpectedPropHint pf ty)) : MetaM (Option (Expr × Option Expr))) | return #[]
  let (``Slice.readBits, #[s, _]) := sig₀.getAppFnArgs | return #[]
  let (``Slice.mk, #[c, sp, _]) := s.getAppFnArgs | return #[]
  unless c == mkApp (mkConst ``Slice.cell) body do return #[]
  -- (`none`: the last bits, after so many as are left but 512)
  let at? := bitsIn sp body
  let kinds := #[``MsgKind.external, ``MsgKind.internal]
  let kind := A.e.getArg! 0
  unless kinds.any kind.isConstOf do return #[]
  let is (n : Name) : MetaM Expr := mkEq (mkApp (mkConst ``Env.kind) A.e) (mkConst n)
  let hk ← if kind.isConstOf ``MsgKind.external then
      pure (mkApp3 (mkConst ``Or.inl) (← is ``MsgKind.external) (← is ``MsgKind.internal) (← mkEqRefl kind))
    else pure (mkApp3 (mkConst ``Or.inr) (← is ``MsgKind.external) (← is ``MsgKind.internal) (← mkEqRefl kind))
  let same (x y : Expr) : MetaM (Option Expr) := do
    let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) x y | return none
    return some (mkExpectedPropHint (← mkEqRefl y) (← mkEq x y))
  let body' := mkApp (mkConst ``Env.body) A.e
  -- what is signed, by its form: a comparison of other cells would evaluate their hashes
  let (``cellHash, #[C]) := hash.getAppFnArgs | return #[]
  let (C, stored?) ← (do
    if let (``Builder.finalize, #[b]) := C.getAppFnArgs then if let (``storeSlice, #[b, t]) := b.getAppFnArgs then
      if b.isConstOf ``Builder.empty then return (mkApp (mkConst ``Slice.toCellRemaining) t, some (mkApp (mkConst ``stored_all) t))
    if let (``Slice.toCellRemaining, #[t]) := C.getAppFnArgs then if let (``Slice.mk, #[c, p, q]) := t.getAppFnArgs then
      if let (``Cell.mkOrdinary, #[b, rs]) := c.getAppFnArgs then if p.nat? == some 0 && q.nat? == some 0 then return (c, some (mkApp2 (mkConst ``whole_ordinary) b rs))
    return (C, none) : MetaM (Expr × Option Expr))
  let place? : Option SigPlace := match C.getAppFnArgs with
    | (``Slice.toCellRemaining, #[t]) => do
      let (``Slice.mk, #[c, p, _]) := t.getAppFnArgs | none
      let at' ← at?
      guard (c == mkApp (mkConst ``Slice.cell) body && bitsIn p body == some (at' + 512))
      return .after at'
    | (``getElem!, a) => do
      let xs ← a[6]?
      guard (xs == mkApp (mkConst ``Cell.refs) (mkApp (mkConst ``Slice.cell) body))
      let i ← a[7]?
      let r := mkApp (mkConst ``Slice.refPos) body
      let at' ← at?
      if i == r then return .ref at' 0
      let (``HAdd.hAdd, #[_, _, _, _, b, k]) := i.getAppFnArgs | none
      guard (b == r)
      return .ref at' (← k.nat?)
    | (``Cell.mkOrdinary, #[b, _]) => do
      let (``Slice.readBits, #[t, _]) := b.getAppFnArgs | none
      let (``Slice.mk, #[c, _, _]) := t.getAppFnArgs | none
      guard (c == mkApp (mkConst ``Slice.cell) body)
      return .last
    | _ => none
  let some place := place? | return #[]
  do
    let sp := toExpr place
    let some hb ← same (mkApp2 (mkConst ``SigPlace.bits) body' sp) sig₀ | return #[]
    let hb ← match hcut? with | some h => mkEqTrans hb h | none => pure hb
    let some hc ← same (mkApp2 (mkConst ``SigPlace.cell) body' sp) C | return #[]
    let hc ← match stored? with | some e => mkEqTrans hc (← mkEqSymm e) | none => pure hc
    let hh ← mkCongrArg (mkConst ``cellHash) hc
    let w := mkApp2 (mkConst ``Who.signer) (toExpr (Place.mk f.parts.toList (.bits 256))) sp
    let gv ← whnfR (A.e.getArg! (A.e.getAppNumArgs - 1))
    let ty ← mkEq (mkApp4 (mkConst ``chkSignU) gv hash key sig) (mkConst ``Bool.true)
    let pf := mkAppN (mkConst ``isSigner) #[A.old, f.list, A.e, p, q, sp, hash, sig, hk, f.pf, mkExpectedPropHint h ty, hh, hb]
    return #[(w, pf)]
where
  bitsIn (p body : Expr) : (fuel : Nat := 100) → Option Nat
    | 0 => none
    | fuel + 1 => do
      if p == mkApp (mkConst ``Slice.bitPos) body then return 0
      let (``HAdd.hAdd, #[_, _, _, _, a, b]) := p.getAppFnArgs | none
      return (← bitsIn a body fuel) + (← b.nat?)

/-- Whether `x ≤ y` says that the slice `body` has no bits left. -/
def emptyBody? (body x y : Expr) : Bool :=
  x.isAppOfArity ``Array.size 2 && x.appArg! == mkApp (mkConst ``Cell.bits) (mkApp (mkConst ``Slice.cell) body) &&
    (y == mkApp (mkConst ``Slice.bitPos) body ||
      (y.isAppOfArity ``HAdd.hAdd 6 && y.getArg! 4 == mkApp (mkConst ``Slice.bitPos) body && (y.getArg! 5).nat? == some 0))

theorem not_not_of {q : Prop} (h : ¬¬q) : q := Classical.byContradiction h
theorem not_and_of {p q : Prop} (h : ¬(p ∧ q)) : ¬p ∨ ¬q := Classical.not_and_iff_not_or_not.mp h
theorem not_or_of {p q : Prop} (h : ¬(p ∨ q)) : ¬p ∧ ¬q := not_or.mp h

/-- `¬ p` with the negation inside, one step (a check may be written `if (~ equal_slices(..))`): what follows, and the theorem. -/
def pushNot? (ty : Expr) : Option (Expr × (Expr → Expr)) :=
  match ty.getAppFnArgs with
  | (``Not, #[p]) => match p.getAppFnArgs with
    | (``Not, #[q]) => some (q, mkApp2 (mkConst ``not_not_of) q)
    | (``And, #[p, q]) => some (mkOr (mkNot p) (mkNot q), mkApp3 (mkConst ``not_and_of) p q)
    | (``Or, #[p, q]) => some (mkAnd (mkNot p) (mkNot q), mkApp3 (mkConst ``not_or_of) p q)
    | _ => none
  | _ => none

/-- Who the message is of by the condition `h : ty`: each with the proof of `Who.Is`. -/
def whoseBy (A : About) (h ty : Expr) : (fuel : Nat := 20) → MetaM (Array (Expr × Expr))
  | 0 => return #[]
  | fuel + 1 => do
  let is (w pf : Expr) : Array (Expr × Expr) := #[(w, pf)]
  if let some (ty', f) := pushNot? ty then return ← whoseBy A (f h) ty' fuel
  if (A.e.getArg! 0).isConstOf ``MsgKind.internal then if let some (n, pf) ← opBitsBy A h ty then
    return is (mkApp (mkConst ``Who.op) (toExpr n)) pf
  match ty.getAppFnArgs with
  | (``Eq, #[_, x, y]) =>
    if y.isConstOf ``Bool.true && x.isAppOfArity ``chkSignU 4 then return ← signerBy A (x.getArg! 1) (x.getArg! 2) (x.getArg! 3) h
    if y.isConstOf ``Bool.true && x.isAppOfArity ``BEq.beq 4 then return ← senderBy A (x.getArg! 2) (x.getArg! 3) h
    unless (A.e.getArg! 0).isConstOf ``MsgKind.internal do return #[]
    let (``Int.ofNat, #[v]) := x.getAppFnArgs | return #[]
    let some n := y.int? | return #[]
    unless v.isAppOfArity ``bitsToNat 1 && n ≥ 0 do return #[]
    let b := v.appArg!
    let (``Slice.readBits, #[s, k]) := b.getAppFnArgs | return #[]
    let (``Slice.mk, #[c, _, _]) := s.getAppFnArgs | return #[]
    let body ← whnfR (A.e.getArg! 4)
    unless k.nat? == some 32 && c == mkApp (mkConst ``Slice.cell) body do return #[]
    let b' := mkApp2 (mkConst ``Slice.readBits) (mkApp (mkConst ``Env.body) A.e) k
    let teq ← mkEq b' b
    let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) b' b | return #[]
    let n := toExpr n.toNat
    let hn := mkExpectedPropHint h (← mkEq x (mkApp (mkConst ``Int.ofNat) n))
    return is (mkApp (mkConst ``Who.op) n) (mkAppN (mkConst ``isOp) #[A.old, A.e, n, b, ← isInternal A.e, mkExpectedPropHint (← mkEqRefl b) teq, hn])
  | (``And, #[p, q]) => return (← whoseBy A (mkApp3 (mkConst ``And.left) p q h) p fuel) ++ (← whoseBy A (mkApp3 (mkConst ``And.right) p q h) q fuel)
  | (``LE.le, #[_, _, x, y]) =>
    unless (A.e.getArg! 0).isConstOf ``MsgKind.internal && emptyBody? (← whnfR (A.e.getArg! 4)) x y do return #[]
    let body ← whnfR (A.e.getArg! 4)
    let h := mkExpectedPropHint h (← mkLe x (mkApp (mkConst ``Slice.bitPos) body))
    return is (mkApp (mkConst ``Who.op) (toExpr 0)) (mkAppN (mkConst ``isEmpty) #[A.old, A.e, body, ← isInternal A.e, ← mkEqRefl body, h])
  | (``Ne, #[_, x, _]) =>
    let some (msg, _, hhdr) := A.header? | return #[]
    let some v := x.find? fun e => e.isAppOfArity ``bitsToNat 1 | return #[]
    let (``Slice.readBits, #[s, _]) := v.appArg!.getAppFnArgs | return #[]
    let (``Slice.mk, #[_, _, k]) := s.getAppFnArgs | return #[]
    let pf := mkAppN (mkConst ``isBounced) #[msg, A.old, A.e, k, ← isInternal A.e, hhdr]
    let .forallE _ d _ _ ← whnfR (← inferType pf) | return #[]
    let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) d ty | return #[]
    return is (mkConst ``Who.bounced) (mkApp pf h)
  | _ => return #[]

/-- Who the message is of by a condition `p ∨ q ∨ ..`: for each side those it may be of, if every side says one. -/
def eitherOf (A : About) (ty : Expr) : (fuel : Nat := 20) → MetaM (Option (Array (Array Expr)))
  | 0 => return none
  | fuel + 1 => do
    if let some (ty', _) := pushNot? ty then return ← eitherOf A ty' fuel
    if let (``Or, #[p, q]) := ty.getAppFnArgs then
      let some a ← eitherOf A p fuel | return none
      let some b ← eitherOf A q fuel | return none
      return some (a ++ b)
    let l ← withLocalDeclD `h ty fun h => do return (← whoseBy A h ty).map (·.1)
    return if l.isEmpty then none else some #[l]

/-- `w ∈ who`, `who` a list written out. -/
def memberOf (w who : Expr) : (fuel : Nat := 1000) → Option Expr
  | 0 => none
  | fuel + 1 => do
    let (``List.cons, #[ty, a, l]) := who.getAppFnArgs | none
    if a == w then return mkApp3 (mkConst ``List.Mem.head [0]) ty a l
    return mkApp5 (mkConst ``List.Mem.tail [0]) ty w a l (← memberOf w l fuel)

/-- A proof of `Authorised who e old` from the condition `h : ty`, `who` a list written out. -/
def authorisedBy (A : About) (who h ty : Expr) : (fuel : Nat := 20) → MetaM (Option Expr)
  | 0 => return none
  | fuel + 1 => do
    if let some (ty', f) := pushNot? ty then return ← authorisedBy A who (f h) ty' fuel
    match ty.getAppFnArgs with
    | (``Or, #[p, q]) =>
      let side (p : Expr) : MetaM (Option Expr) := withLocalDeclD `h p fun x => do (← authorisedBy A who x p fuel).mapM (mkLambdaFVars #[x] ·)
      let some f ← side p | return none
      let some g ← side q | return none
      return some (mkAppN (mkConst ``Or.elim) #[p, q, mkApp3 (mkConst ``Authorised) who A.e A.old, h, f, g])
    | (``And, #[p, q]) =>
      if let some r ← authorisedBy A who (mkApp3 (mkConst ``And.left) p q h) p fuel then return some r
      authorisedBy A who (mkApp3 (mkConst ``And.right) p q h) q fuel
    | _ =>
      for (w, pf) in ← whoseBy A h ty do
        if let some m := memberOf w who then return some (mkAppN (mkConst ``authorised_of) #[A.old, A.e, who, w, m, pf])
      return none

theorem isClock (h : e.kind = .tick ∨ e.kind = .tock) : Who.clock.Is e old := by
  rcases h with h | h <;> exact ⟨by rw [h]; decide, by rw [h]; decide⟩

/-- In a tick-tock transaction: that it is one. -/
def clockBy (A : About) : MetaM (Option (Expr × Expr)) := do
  let k := A.e.getArg! 0
  let eq (n : Name) : MetaM Expr := mkEq k (mkConst n)
  let some h ← hyp? (mkOr (← eq ``MsgKind.tick) (← eq ``MsgKind.tock)) | return none
  return some (mkConst ``Who.clock, mkApp3 (mkConst ``isClock) A.old A.e h)

/-- A list of parts written out. -/
def partsOf (l : Expr) : (fuel : Nat := 1000) → Option (List Part)
  | 0 => none
  | fuel + 1 => do
    match l.getAppFnArgs with
    | (``List.nil, _) => return []
    | (``List.cons, #[_, a, l]) =>
      let k ← match a.getAppFnArgs with
        | (``Part.bits, #[n]) => Part.bits <$> n.nat?
        | (``Part.coins, _) => some .coins
        | (``Part.optAddr, _) => some .optAddr
        | (``Part.msgAddr, _) => some .msgAddr
        | _ => none
      return k :: (← partsOf l fuel)
    | _ => none

def placeOf (p : Expr) : Option Place := do
  let (``Place.mk, #[a, k]) := p.getAppFnArgs | none
  let [part] ← partsOf (mkApp3 (mkConst ``List.cons [0]) (mkConst ``Part) k (mkApp (mkConst ``List.nil [0]) (mkConst ``Part))) | none
  return ⟨← partsOf a, part⟩

def natsOf (l : Expr) : (fuel : Nat := 100) → Option (List Nat)
  | 0 => none
  | fuel + 1 => match l.getAppFnArgs with
    | (``List.nil, _) => some []
    | (``List.cons, #[_, a, l]) => do return (← a.nat?) :: (← natsOf l fuel)
    | _ => none

/-- The parts of the data of another contract (`InitPart`), written out, for the log (as TvmLean/Proofs/Check/Standard.lean writes them). -/
def initPartsJson (l : Expr) : (fuel : Nat := 200) → Option (List Json)
  | 0 => none
  | fuel + 1 => match l.getAppFnArgs with
    | (``List.nil, _) => some []
    | (``List.cons, #[_, p, l]) => do
      let j ← match p.getAppFnArgs with
        | (``InitPart.me, _) => some (Json.str "me")
        | (``InitPart.addr, _) => some (Json.str "addr")
        | (``InitPart.any, #[n]) => n.nat?.map toJson
        | (``InitPart.free, _) => some (Json.str "free")
        | (``InitPart.fieldIn, #[path, pl]) => (natsOf path).bind fun l => (placeOf pl).map fun pl => Json.mkObj [("path", toJson l), ("field", placeJson pl)]
        | (``InitPart.field, #[pl]) => (placeOf pl).map fun pl => Json.mkObj [("field", placeJson pl)]
        | (``InitPart.lit, #[b]) => b.listLit?.map fun (_, bs) => Json.mkObj [("lit", Json.str (String.mk (bs.map fun x => if x.isConstOf ``Bool.true then '1' else '0')))]
        | _ => none
      return j :: (← initPartsJson l fuel)
    | _ => none

/-- The references of its data (`InitCells`): any (`null`), a reference of a cell of the data, a cell by what is in it; `free`: of the rest nothing is said. -/
def initCellsJson (t : Expr) : (fuel : Nat := 100) → Option (List Json)
  | 0 => none
  | fuel + 1 => match t.getAppFnArgs with
    | (``InitCells.nil, _) => some []
    | (``InitCells.free, _) => some [Json.str "free"]
    | (``InitCells.me, #[t]) => do return Json.str "me" :: (← initCellsJson t fuel)
    | (``InitCells.any, #[t]) => do return Json.null :: (← initCellsJson t fuel)
    | (``InitCells.data, #[path, j, t]) => do return Json.mkObj [("path", toJson (← natsOf path)), ("ref", toJson (← j.nat?))] :: (← initCellsJson t fuel)
    | (``InitCells.cell, #[parts, refs, t]) => do
      return Json.mkObj [("parts", Json.arr (← initPartsJson parts).toArray), ("refs", Json.arr (← initCellsJson refs fuel).toArray)] :: (← initCellsJson t fuel)
    | _ => none

/-- `w` for the log. -/
def whoJson (w : Expr) : Option Json := do
  match w.getAppFnArgs with
  | (``Who.sender, #[p]) => return Json.mkObj [("sender", placeJson (← placeOf p))]
  | (``Who.senderIn, #[path, p]) =>
    let l ← natsOf path
    return Json.mkObj [("path", toJson l), ("sender", placeJson (← placeOf p))]
  | (``Who.signer, #[p, s]) =>
    let after ← partsOf (p.getArg! 0)
    let sig : SigPlace ← match s.getAppFnArgs with
      | (``SigPlace.after, #[q]) => SigPlace.after <$> q.nat?
      | (``SigPlace.ref, #[q, i]) => SigPlace.ref <$> q.nat? <*> i.nat?
      | (``SigPlace.last, _) => some .last
      | _ => none
    return Json.mkObj [("key", placeJson ⟨after, .bits 256⟩), ("sig", sigJson sig)]
  | (``Who.op, #[n]) => return Json.mkObj [("op", toJson (← n.nat?))]
  | (``Who.siblingIn, #[path, i, parts, refs]) =>
    let refs ← initCellsJson refs
    return Json.mkObj [("sibling", Json.mkObj [("path", toJson (← natsOf path)), ("code", toJson (← i.nat?)), ("parts", Json.arr (← initPartsJson parts).toArray),
      ("refs", Json.arr refs.toArray)])]
  | (``Who.siblingOf, #[code, parts, refs]) =>
    let own : List (String × Json) ← match code.getAppFnArgs with
      | (``Tx.cellAt, #[c, path]) => (c.constName?).bind fun n => (natsOf path).map fun l => [("own", toJson n.getString!), ("at", toJson l)]
      | _ => code.constName?.map fun n => [("own", toJson n.getString!)]
    return Json.mkObj [("sibling", Json.mkObj <| own ++ [("parts", Json.arr (← initPartsJson parts).toArray), ("refs", Json.arr (← initCellsJson refs).toArray)])]
  | (``Who.bounced, _) => return "bounced"
  | (``Who.self, _) => return "self"
  | (``Who.clock, _) => return "clock"
  | _ => none

theorem isAnybody : Who.anybody.Is e old := trivial

end TvmLean.Engine
