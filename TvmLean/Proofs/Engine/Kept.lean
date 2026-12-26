import TvmLean.Proofs.Engine.Whose
import TvmLean.Proofs.Engine.Search
import TvmLean.Proofs.Engine.RulesStd

/-!
# The engine: the fields of the data that stay

New data are a cell built of pieces: numbers, amounts, slices cut out of the data as they were. `Rem new l T`: after the parts `l` the bits of the new data are `T`.
Taken apart piece after piece it says where every field of the new data is, and that a field put back from the same place is the same (`Tx.Place.Same`).
-/

namespace TvmLean.Engine

open TvmLean TvmLean.Tx Check Layout

variable {new old : Cell} {l m : List Part} {T X : BitString} {s : Slice} {gv n : Nat}

/-- After the parts `l` the bits of the cell are `T`. -/
def Rem (new : Cell) (l : List Part) (T : BitString) : Prop := ∃ A : BitString, new.bits = A ++ T ∧ AtBit new l A.size

theorem rem_start (h : new.bits = T) : Rem new [] T := ⟨#[], by simpa using h, rfl⟩

theorem Rem.step (h : Rem new l (X ++ T)) (k : Part) (hk : ∀ A : BitString, new.bits = A ++ (X ++ T) → k.size new A.size = X.size) :
    Rem new (l ++ [k]) T := by
  obtain ⟨A, h1, h2⟩ := h
  refine ⟨A ++ X, by rw [h1, Array.append_assoc], ?_⟩
  unfold AtBit at *
  rw [endOf_append, h2, hk A h1, Array.size_append]

theorem Rem.bits (h : Rem new l (X ++ T)) (hn : X.size = n) : Rem new (l ++ [.bits n]) T := h.step _ fun _ _ => hn.symm

theorem Rem.more {a : Nat} (h : Rem new (l ++ [.bits a]) (X ++ T)) (hn : X.size = n) : Rem new (l ++ [.bits (a + n)]) T := by
  obtain ⟨A, h1, h2⟩ := h
  refine ⟨A ++ X, by rw [h1, Array.append_assoc], ?_⟩
  rw [Array.size_append, hn]
  exact atBit_more h2 n

theorem Rem.last (h : Rem new l (X ++ (#[] : BitString))) : Rem new l X := by rwa [Array.append_empty] at h

theorem extract_mid (A X T : BitString) : (A ++ (X ++ T)).extract A.size (A.size + X.size) = X := by
  simp

theorem Rem.coins (h : Rem new l (natToBits n 4 ++ (X ++ T))) (hn : n < 16) (hx : X.size = n * 8) : Rem new (l ++ [.coins]) T := by
  have h' : Rem new l ((natToBits n 4 ++ X) ++ T) := by rwa [Array.append_assoc]
  refine h'.step _ fun A hA => ?_
  have h4 : (natToBits n 4).size = 4 := natToBits_size n 4
  have e : new.bits.extract A.size (A.size + 4) = natToBits n 4 := by
    rw [hA, Array.append_assoc]
    have := extract_mid A (natToBits n 4) (X ++ T)
    rwa [h4] at this
  show 4 + 8 * bitsToNat (new.bits.extract A.size (A.size + 4)) = _
  rw [e, bitsToNat_natToBits n 4, Nat.mod_eq_of_lt (by simpa using hn), Array.size_append, h4, hx]
  omega

/-- The bits of an address cut out of a slice, where they are put. -/
theorem size_cut {c : Cell} {p : Nat} (hs : s.skipMessageAddr gv = .ok (afterAddr s gv)) (hc : p + X.size ≤ c.bits.size) (he : c.bits.extract p (p + X.size) = X)
    (hX : X = s.cell.bits.extract s.bitPos (afterAddr s gv).bitPos) : msgAddrSize c p = X.size := by
  obtain ⟨h1, h2, h4⟩ := addrSize_of hs
  obtain ⟨d, q, r⟩ := s
  obtain ⟨n, hn, hs', hl⟩ := Local.msgAddr 0 d q r _ (by simp only at h2 h4; omega) (skipMessageAddr_mono hs)
  have e : addrEnd d q gv = q + n := by have := congrArg Slice.bitPos hn; exact this
  simp only [afterAddr] at h4 hX
  rw [e] at hX h4
  have hx : X.size = n := by rw [hX, Array.size_extract]; omega
  have he' : c.bits.extract p (p + n) = d.bits.extract q (q + n) := by rw [← hX, ← hx]; exact he
  have := hl c p 0 (by omega) he'
  simp only at this
  unfold msgAddrSize
  rw [this, hx]
  simp

theorem Rem.addr (h : Rem new l (X ++ T)) (hs : s.skipMessageAddr gv = .ok (afterAddr s gv)) (hX : X = s.cell.bits.extract s.bitPos (afterAddr s gv).bitPos) :
    Rem new (l ++ [.msgAddr]) T :=
  h.step _ fun A hA => size_cut hs (by rw [hA]; simp) (by rw [hA]; exact extract_mid ..) hX

/-- **An address put back where it was is the same.** -/
theorem Rem.same_addr (h : Rem new l (X ++ T)) (hs : s.skipMessageAddr gv = .ok (afterAddr s gv)) (hX : X = s.cell.bits.extract s.bitPos (afterAddr s gv).bitPos)
    (ho : At old l s) : (Place.mk l .msgAddr).Same new old := by
  obtain ⟨A, h1, h2⟩ := h
  have hz : msgAddrSize new A.size = X.size := size_cut hs (by rw [h1]; simp) (by rw [h1]; exact extract_mid ..) hX
  show Place.get _ _ = Place.get _ _
  unfold AtBit at h2
  have e1 : Place.get ⟨l, .msgAddr⟩ new = X := by
    unfold Place.get
    simp only [Part.size, h2, hz]
    rw [h1]; exact extract_mid ..
  obtain ⟨g1, g2, _⟩ := addrSize_of hs
  obtain ⟨rfl, g3⟩ := ho
  unfold AtBit at g3
  rw [e1, hX]
  unfold Place.get
  simp only [Part.size, g3, ← g2]

/-- A number put back where it was is the same: a key. -/
theorem Rem.same_bits {p q v : Nat} (h : Rem new l (natToBits v n ++ T)) (hv : v = bitsToNat (Slice.readBits ⟨old, p, q⟩ n)) (ho : AtBit old l p)
    (hs : p + n ≤ old.bits.size) : (Place.mk l (.bits n)).Same new old := by
  obtain ⟨A, h1, h2⟩ := h
  show Place.get _ _ = Place.get _ _
  unfold AtBit at h2 ho
  have hz := natToBits_size v n
  have e1 : Place.get ⟨l, .bits n⟩ new = natToBits v n := by
    unfold Place.get
    simp only [Part.size, h2]
    rw [h1]
    have := extract_mid A (natToBits v n) T
    rwa [hz] at this
  have e2 : Place.get ⟨l, .bits n⟩ old = Slice.readBits ⟨old, p, q⟩ n := by
    unfold Place.get
    simp only [Part.size, ho]
    rfl
  rw [e1, e2, hv]
  have hr : (Slice.readBits ⟨old, p, q⟩ n).size = n := by simp [Slice.readBits]; omega
  have := natToBits_bitsToNat (Slice.readBits ⟨old, p, q⟩ n)
  rwa [hr] at this

theorem whole_rest (b : BitString) (rs : Array Cell) : (Slice.toCellRemaining ⟨Cell.mkOrdinary b rs, 0, 0⟩).bits = b := by
  simp [Slice.toCellRemaining, Cell.mkOrdinary]

/-- So many bits cut out of the data and put back where they were are the same. -/
theorem Rem.same_cut {p q : Nat} (h : Rem new l (X ++ T)) (hX : X = Slice.readBits ⟨old, p, q⟩ n) (hn : X.size = n) (ho : AtBit old l p) :
    (Place.mk l (.bits n)).Same new old := by
  obtain ⟨A, h1, h2⟩ := h
  show Place.get _ _ = Place.get _ _
  unfold AtBit at h2
  rw [← get_bits (q := q) ho n, ← hX]
  unfold Place.get
  simp only [Part.size, h2]
  rw [h1, ← hn]
  exact extract_mid A X T

theorem size_read {c : Cell} {p q : Nat} (h : p + n ≤ c.bits.size) (hX : X = Slice.readBits ⟨c, p, q⟩ n) : X.size = n := by
  rw [hX]; simp [Slice.readBits]; omega

/-! ## What follows is what followed -/

theorem extract_suffix {a b : BitString} {p q : Nat} (h : a.extract p a.size = b.extract q b.size) (hp : p ≤ a.size) (hq : q ≤ b.size) (d n : Nat) :
    a.extract (p + d) (p + d + n) = b.extract (q + d) (q + d + n) := by
  have e : ∀ (x : BitString) (r : Nat), r ≤ x.size → x.extract (r + d) (r + d + n) = (x.extract r x.size).extract d (d + n) := by
    intro x r hr
    rw [Array.extract_extract]
    apply Array.ext
    · simp only [Array.size_extract]; omega
    · intro i h1 h2; simp only [Array.getElem_extract]
  rw [e a p hp, e b q hq, h]

/-- Two cells the bits of which are the same from `p` and from `q` on. -/
structure SameFrom (c d : Cell) (p q : Nat) : Prop where
  hp : p ≤ c.bits.size
  hq : q ≤ d.bits.size
  size : c.bits.size - p = d.bits.size - q
  ext : ∀ i n, c.bits.extract (p + i) (p + i + n) = d.bits.extract (q + i) (q + i + n)

theorem SameFrom.symm {c d : Cell} {p q : Nat} (h : SameFrom c d p q) : SameFrom d c q p := ⟨h.hq, h.hp, h.size.symm, fun i n => (h.ext i n).symm⟩

theorem SameFrom.addrOk {c d : Cell} {p q : Nat} (h : SameFrom c d p q) (i : Nat) (hi : p + i ≤ c.bits.size) {t : Slice}
    (ht : Slice.skipMessageAddr ⟨c, p + i, 0⟩ 0 = .ok t) : ∃ n, t.bitPos = p + i + n ∧ Slice.skipMessageAddr ⟨d, q + i, 0⟩ 0 = .ok ⟨d, q + i + n, 0⟩ := by
  obtain ⟨n, rfl, hn, hl⟩ := Local.msgAddr 0 c (p + i) 0 t hi ht
  have := h.size; have := h.hp; have := h.hq
  exact ⟨n, rfl, hl d (q + i) 0 (by omega) (h.ext i n).symm⟩

theorem addrSize_out {c : Cell} {p : Nat} (h : c.bits.size < p) : msgAddrSize c p = 0 := by
  unfold msgAddrSize
  cases e : Slice.skipMessageAddr ⟨c, p, 0⟩ 0 with
  | ok t => obtain ⟨q, _, h1, h2⟩ := Slice.skipMessageAddr_shape e; simp only at h1 h2; omega
  | error x => simp only; omega

theorem SameFrom.addr {c d : Cell} {p q : Nat} (h : SameFrom c d p q) (i : Nat) : msgAddrSize c (p + i) = msgAddrSize d (q + i) := by
  have hz := h.size; have hp := h.hp; have hq := h.hq
  by_cases hi : p + i ≤ c.bits.size
  · unfold msgAddrSize
    cases e : Slice.skipMessageAddr ⟨c, p + i, 0⟩ 0 with
    | ok t =>
      obtain ⟨n, h1, h2⟩ := h.addrOk i hi e
      rw [h2]; simp only [h1]; omega
    | error x =>
      cases e' : Slice.skipMessageAddr ⟨d, q + i, 0⟩ 0 with
      | ok t =>
        obtain ⟨n, h1, h2⟩ := h.symm.addrOk i (by omega) e'
        rw [h2] at e; cases e
      | error y => simp only; omega
  · rw [addrSize_out (by omega), addrSize_out (by omega)]

theorem SameFrom.part {c d : Cell} {p q : Nat} (h : SameFrom c d p q) (i : Nat) (k : Part) : k.size c (p + i) = k.size d (q + i) := by
  cases k with
  | bits n => rfl
  | coins => simp only [Part.size, h.ext i 4]
  | optAddr => simp only [Part.size, h.ext i 2]
  | msgAddr => exact h.addr i

theorem SameFrom.ends {c d : Cell} {p q : Nat} (h : SameFrom c d p q) (m : List Part) (i : Nat) :
    ∃ j, endOf c m (p + i) = p + j ∧ endOf d m (q + i) = q + j := by
  induction m generalizing i with
  | nil => exact ⟨i, rfl, rfl⟩
  | cons k m ih =>
    obtain ⟨j, h1, h2⟩ := ih (i + k.size c (p + i))
    refine ⟨j, ?_, ?_⟩
    · show endOf c m (p + i + k.size c (p + i)) = _
      rw [Nat.add_assoc]; exact h1
    · show endOf d m (q + i + k.size d (q + i)) = _
      rw [← h.part i k, Nat.add_assoc]; exact h2

theorem endOf_app (c : Cell) (l m : List Part) (p : Nat) : endOf c (l ++ m) p = endOf c m (endOf c l p) := by
  induction l generalizing p with
  | nil => rfl
  | cons k l ih => exact ih _

/-- **What follows a place put back whole is the same**: every field after it. -/
theorem SameFrom.field {p q : Nat} (h : SameFrom new old p q) (hn : AtBit new l p) (ho : AtBit old l q) (k : Part) : (Place.mk (l ++ m) k).Same new old := by
  obtain ⟨j, h1, h2⟩ := h.ends m 0
  have e1 : endOf new (l ++ m) 0 = p + j := by rw [endOf_app, hn]; exact h1
  have e2 : endOf old (l ++ m) 0 = q + j := by rw [endOf_app, ho]; exact h2
  have get : (Place.mk (l ++ m) k).get new = (Place.mk (l ++ m) k).get old := by
    unfold Place.get
    simp only [e1, e2, h.part j k]
    exact h.ext j _
  cases k with
  | coins =>
    show Place.amount _ _ = Place.amount _ _
    unfold Place.amount
    simp only [e1, e2, h.ext j 4]
    have := h.ext (j + 4) (8 * bitsToNat (old.bits.extract (q + j) (q + j + 4)))
    rw [← Nat.add_assoc, ← Nat.add_assoc] at this
    rw [this]
  | _ => exact get

/-- The rest of the data put back after the same parts. -/
theorem Rem.same_rest (h : Rem new l X) (hX : X = s.cell.bits.extract s.bitPos s.cell.bits.size) (ho : At old l s) (hs : s.bitPos ≤ s.cell.bits.size) (k : Part) :
    (Place.mk (l ++ m) k).Same new old := by
  obtain ⟨A, h1, h2⟩ := h
  obtain ⟨rfl, h3⟩ := ho
  have hz : X.size = s.cell.bits.size - s.bitPos := by rw [hX]; simp
  have e : new.bits.extract A.size new.bits.size = s.cell.bits.extract s.bitPos s.cell.bits.size := by rw [← hX, h1]; simp
  refine SameFrom.field (p := A.size) (q := s.bitPos) ⟨by rw [h1]; simp, hs, by rw [h1, Array.size_append, hz]; omega, fun i n => ?_⟩ h2 h3 k
  exact extract_suffix e (by rw [h1]; simp) hs i n

/-- A field after `a + d` bits is one after `a` bits and `d` more. -/
theorem same_split {a d x : Nat} {k : Part} (h : (Place.mk (l ++ [.bits a] ++ (.bits d :: m)) k).Same new old) (hx : a + d = x) :
    (Place.mk (l ++ (.bits x :: m)) k).Same new old := by
  have e (c : Cell) : endOf c (l ++ [.bits a] ++ (.bits d :: m)) 0 = endOf c (l ++ (.bits x :: m)) 0 := by
    rw [endOf_app, endOf_app, endOf_app]
    show endOf c m (_ + a + d) = endOf c m (_ + x)
    rw [Nat.add_assoc, hx]
  unfold Place.Same Place.amount Place.get at *
  simp only [e] at h
  exact h

/-- Some of the bits that are put back as one piece. -/
theorem same_inside {d w : Nat} (h : (Place.mk l (.bits n)).Same new old) (hd : d + w ≤ n) : (Place.mk (l ++ [.bits d]) (.bits w)).Same new old := by
  have e (c : Cell) : (Place.mk (l ++ [.bits d]) (.bits w)).get c = ((Place.mk l (.bits n)).get c).extract d (d + w) := by
    unfold Place.get
    rw [endOf_app]
    show c.bits.extract (endOf c l 0 + d) (endOf c l 0 + d + w) = (c.bits.extract (endOf c l 0) (endOf c l 0 + n)).extract d (d + w)
    rw [Array.extract_extract]
    congr 1 <;> omega
  show Place.get _ _ = Place.get _ _
  rw [e, e]
  exact congrArg (·.extract d (d + w)) h

theorem same_first {w : Nat} (h : (Place.mk l (.bits n)).Same new old) (hd : w ≤ n) : (Place.mk l (.bits w)).Same new old := by
  have e := same_inside (d := 0) h (by omega : 0 + w ≤ n)
  have e' (c : Cell) : endOf c (l ++ [.bits 0]) 0 = endOf c l 0 := by rw [endOf_app]; rfl
  unfold Place.Same Place.get at *
  simp only [e'] at e
  exact e

/-- The bits a standard address takes are there where it was read. -/
theorem std_size {s : Slice} (h : StdAt s) : s.bitPos + 267 ≤ s.cell.bits.size := by
  have h1 := h.1
  unfold Slice.haveBits at h1
  exact of_decide_eq_true h1

theorem twos_size (v : Int) (k : Nat) : (Engine.twosBits v k).size = k + 1 := by
  unfold Engine.twosBits; split <;> exact natToBits_size ..

theorem pieces_start {b : Builder} (h : new = b.finalize) : new.bits = b.bits ++ (#[] : BitString) := by rw [h]; exact (Array.append_empty ..).symm
theorem pieces_bits {b : Builder} {x : BitString} (h : new.bits = (b.storeBits x).bits ++ T) : new.bits = b.bits ++ (x ++ T) := by
  rw [h]; exact Array.append_assoc ..
theorem pieces_slice {b : Builder} (h : new.bits = (storeSlice b s).bits ++ T) : new.bits = b.bits ++ (s.toCellRemaining.bits ++ T) := by
  rw [h]; exact Array.append_assoc ..
theorem pieces_builder {a b : Builder} (h : new.bits = (storeB a b).bits ++ T) : new.bits = a.bits ++ (b.bits ++ T) := by
  rw [h]; exact Array.append_assoc ..
/-- A dictionary (or an optional reference) put in: one bit, whichever it is. -/
theorem pieces_maybe {b : Builder} {o : Option Cell} (h : new.bits = (storeMaybe b o).bits ++ T) : new.bits = b.bits ++ (#[o.isSome] ++ T) := by
  have e : (storeMaybe b o).bits = b.bits ++ #[o.isSome] := by cases o <;> rfl
  rw [h, e]; exact Array.append_assoc ..
theorem pieces_done (h : new.bits = Builder.empty.bits ++ T) : new.bits = T := by rw [h]; exact Array.empty_append ..
theorem pieces_flat {A x y : BitString} (h : new.bits = A ++ x) (e : x = y) : new.bits = A ++ y := by rw [h, e]

theorem cut_bits (hs : s.skipMessageAddr gv = .ok (afterAddr s gv)) : (Slice.toCellRemaining ⟨Slice.prefixCell s (afterAddr s gv), 0, 0⟩).bits =
    s.cell.bits.extract s.bitPos (afterAddr s gv).bitPos := by
  obtain ⟨h1, h2, h4⟩ := addrSize_of hs
  simp only [Slice.toCellRemaining, Slice.prefixCell, Cell.mkOrdinary, Array.size_extract, Array.extract_extract, Nat.add_zero, Nat.zero_add, Nat.sub_zero]
  simp only [afterAddr] at h2 h4
  congr 1
  omega

theorem rest_bits (s : Slice) : s.toCellRemaining.bits = s.cell.bits.extract s.bitPos s.cell.bits.size := rfl

/-! ## The pieces of new data, from their term -/

open Lean Meta

/-- What stays of the data `old` in `new`: the places before which the parts are the same and that are put back, each with its proof of `Place.Same`; the
parts from which on all stays, with the proof for the parts that follow and a part. -/
structure Stays where
  addrs : Array (Array Part × Expr) := #[]
  /-- The same for numbers of so many bits. -/
  nums : Array (Array Part × Nat × Expr) := #[]
  rest? : Option (Array Part × (Expr → Expr → Expr)) := none
  /-- The numbers put in, whatever they are: after which parts, in how many bits, the number, the pieces `T` after it, the proof of `Rem new parts (natToBits a n ++ T)`. -/
  puts : Array (Array Part × Nat × Expr × Expr × Expr) := #[]
  new : Expr := .bvar 0
  old : Expr := .bvar 0

/-- `new.bits = T`, `T` the pieces of the builder `b` from the right, from `h : new.bits = b.bits ++ T₀`. -/
def pieces (new b T h : Expr) : (fuel : Nat) → MetaM (Option (Expr × Expr))
  | 0 => return none
  | fuel + 1 => do
    let app (x T : Expr) : MetaM Expr := mkAppM ``HAppend.hAppend #[x, T]
    let bits (b : Expr) : Expr := mkApp (mkConst ``Builder.bits) b
    -- a piece that is several
    let flat (b x T h : Expr) : MetaM (Expr × Expr) := do
      let (T', e) ← rightAssoc x T
      return (T', mkAppN (mkConst ``pieces_flat) #[new, bits b, ← app x T, T', h, e])
    match b.getAppFnArgs with
    | (``Builder.empty, _) => return some (T, mkAppN (mkConst ``pieces_done) #[new, T, h])
    | (``Builder.storeBits, #[b, x]) =>
      let (T', h') ← flat b x T (mkAppN (mkConst ``pieces_bits) #[new, T, b, x, h])
      pieces new b T' h' fuel
    | (``storeSlice, #[b, s]) =>
      let x := mkApp (mkConst ``Cell.bits) (mkApp (mkConst ``Slice.toCellRemaining) s)
      pieces new b (← app x T) (mkAppN (mkConst ``pieces_slice) #[new, T, s, b, h]) fuel
    | (``storeMaybe, #[b, o]) =>
      let bit ← mkAppOptM ``List.toArray #[mkConst ``Bool, ← mkListLit (mkConst ``Bool) [← mkAppM ``Option.isSome #[o]]]
      pieces new b (← app bit T) (mkAppN (mkConst ``pieces_maybe) #[new, T, b, o, h]) fuel
    | (``storeB, #[b, b']) =>
      -- (the pieces of the second builder, those of a cell with its bits and then `T`)
      let x ← app (bits b') T
      let c := mkApp2 (mkConst ``Cell.mkOrdinary) x (← mkAppOptM ``List.toArray #[mkConst ``Cell, ← mkListLit (mkConst ``Cell) []])
      let some (T', e) ← pieces c b' T (mkExpectedPropHint (← mkEqRefl x) (← mkEq (mkApp (mkConst ``Cell.bits) c) x)) fuel | return none
      let h' := mkAppN (mkConst ``pieces_flat) #[new, bits b, x, T', mkAppN (mkConst ``pieces_builder) #[new, T, b, b', h], mkExpectedPropHint e (← mkEq x T')]
      pieces new b T' h' fuel
    | (``Builder.mk, #[bs, _]) =>
      -- a reference put in
      let (``Builder.bits, #[b]) := bs.getAppFnArgs | return none
      pieces new b T h fuel
    | _ => return none

/-- A number written out, as the terms of the code have it or as the evaluation leaves it (a literal without `OfNat`). -/
def lit? (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit?

/-- `e` with every such literal as `Expr.nat?` reads it: the same term by definition. -/
def withLits (e : Expr) : Expr := e.replace fun x =>
  if x.isAppOfArity ``OfNat.ofNat 3 then some x else x.rawNatLit?.map (toExpr ·)

/-- `omegaLinked?` with every `Int.ofNat x`, as the values of the machine have it, as the cast that `omega` reads, in `p` and in the hypotheses. -/
def omegaCast? (p : Expr) (more : Array Expr := #[]) : MetaM (Option Expr) := do
  let cast (e : Expr) : Expr := e.replace fun
    | .app (.const ``Int.ofNat _) x => some (mkApp3 (mkConst ``Nat.cast [0]) (mkConst ``Int) (mkConst ``instNatCastInt) x)
    | _ => none
  let mut rest : Array (Expr × Array Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless isArith ty do continue
    let ty := withLits (cast ty)
    rest := rest.push (mkExpectedPropHint d.toExpr ty, omegaAtoms ty)
  let q := withLits (cast p)
  let mut known := omegaAtoms q
  for f in more do known := omegaAtoms (← instantiateMVars (← inferType f)) known
  let mut facts := more
  for _ in [0:rest.size] do
    let (linked, others) := rest.partition fun (_, as) => as.any known.contains
    if linked.isEmpty then break
    for (h, as) in linked do
      facts := facts.push h
      for a in as do
        unless known.contains a do known := known.push a
    rest := others
  let saved ← Meta.saveState
  try
    let pf ← mkFreshExprSyntheticOpaqueMVar q
    let some g ← pf.mvarId!.falseOrByContra | failure
    g.withContext do
      let mut facts := facts.toList
      for d in ← getLCtx do
        if d.isImplementationDetail || (← pf.mvarId!.getDecl).lctx.contains d.fvarId then continue
        facts := d.toExpr :: facts
      withReducible (Lean.Elab.Tactic.Omega.omega facts g)
    let pf ← instantiateMVars pf
    if pf.hasExprMVar then
      saved.restore
      return none
    return some (mkExpectedPropHint pf p)
  catch _ =>
    saved.restore
    return none

/-- `omegaLinked?`, then `omegaCast?`. -/
def omegaAny? (p : Expr) : MetaM (Option Expr) := do
  if let some h ← omegaLinked? (withLits p) then return some h
  omegaCast? p

/-- The number `a` of `n` bits put after `parts` (`h : Rem new parts (natToBits a n ++ T)`) is that of the data there: a key. -/
def keptNum? (new old : Expr) (parts : Array Part) (n : Nat) (a T h : Expr) : MetaM (Option (Array Part × Nat × Expr)) := do
  unless n == 256 do return none
  let v := match a.getAppFnArgs with
    | (``Int.toNat, #[i]) => match i.getAppFnArgs with | (``Int.ofNat, #[m]) => m | _ => a
    | _ => a
  let (``bitsToNat, #[b]) := v.getAppFnArgs | return none
  let (``Slice.readBits, #[s, m]) := b.getAppFnArgs | return none
  let (``Slice.mk, #[d, p, q]) := s.getAppFnArgs | return none
  unless d == old && lit? m == some n do return none
  let some f ← atPos old (withLits p) 1000 | return none
  unless f.parts == parts do return none
  let size ← mkAppM ``Array.size #[← normTerm (mkApp (mkConst ``Cell.bits) old)]
  let some hb ← omegaAny? (← mkLe (← mkAppM ``HAdd.hAdd #[p, toExpr n]) size) | return none
  let hb := mkExpectedPropHint hb (← mkLe (← mkAppM ``HAdd.hAdd #[p, toExpr n]) (← mkAppM ``Array.size #[mkApp (mkConst ``Cell.bits) old]))
  let hv := mkExpectedPropHint (← mkEqRefl v) (← mkEq a v)
  return some (parts, n, mkAppN (mkConst ``Rem.same_bits) #[new, old, toExpr parts.toList, T, toExpr n, p, q, a, h, hv, f.pf, hb])

/-- The pieces of `T` one after another: `h : Rem new parts T`. -/
def walkPieces (new old : Expr) (parts : Array Part) (T h : Expr) (out : Stays) : (fuel : Nat) → MetaM Stays
  | 0 => return out
  | fuel + 1 => do
    let (``HAppend.hAppend, #[_, _, _, _, x, T']) := T.getAppFnArgs | return out
    let list (ps : Array Part) : Expr := toExpr ps.toList
    let rem (ps : Array Part) (T : Expr) : Expr := mkApp3 (mkConst ``Rem) new (list ps) T
    -- `n` bits
    let bits (n : Nat) (hn : Expr) : MetaM Stays := do
      let (ps, pf) := match parts.back? with
        | some (.bits a) => (parts.pop.push (.bits (a + n)), mkAppN (mkConst ``Rem.more) #[new, list parts.pop, T', x, toExpr n, toExpr a, h, hn])
        | _ => (parts.push (.bits n), mkAppN (mkConst ``Rem.bits) #[new, list parts, T', x, toExpr n, h, hn])
      walkPieces new old ps T' (mkExpectedPropHint pf (rem ps T')) out fuel
    -- bits that the code writes out, however they are put together (a constant slice, `STZEROES`): so many as they are
    if !x.hasFVar && !x.hasMVar && !x.isAppOf ``natToBits then
      let size ← mkAppM ``Array.size #[x]
      if let .lit (.natVal n) ← kwhnf size then return ← bits n (mkExpectedPropHint (← mkEqRefl (toExpr n)) (← mkEq size (toExpr n)))
    match x.getAppFnArgs with
    | (``natToBits, #[a, k]) =>
      -- an amount: its length, then its bytes
      if lit? k == some 4 && a.isAppOfArity ``bytesLen 1 then
        if let (``HAppend.hAppend, #[_, _, _, _, y, T'']) := T'.getAppFnArgs then
          if let (``natToBits, #[v, m]) := y.getAppFnArgs then
            if let some hn ← hyp? (← mkLt a (toExpr 16)) then
              let hx := mkApp2 (mkConst ``natToBits_size) v m
              let ps := parts.push .coins
              let n8 ← mkMul a (toExpr 8)
              if ← isDefEq m n8 then
                let pf := mkAppN (mkConst ``Rem.coins) #[new, list parts, T'', y, a, h, hn, hx]
                return ← walkPieces new old ps T'' (mkExpectedPropHint pf (rem ps T'')) out fuel
      let some n := lit? k | return out
      let kept ← keptNum? new old parts n a T' h
      let hn := mkApp2 (mkConst ``natToBits_size) a k
      let ps := parts
      let out := match kept with | some x => { out with nums := out.nums.push x } | none => out
      let out := { out with puts := out.puts.push (parts, n, a, T', h) }
      let (ps, pf) := match ps.back? with
        | some (.bits a) => (ps.pop.push (.bits (a + n)), mkAppN (mkConst ``Rem.more) #[new, list ps.pop, T', x, toExpr n, toExpr a, h, hn])
        | _ => (ps.push (.bits n), mkAppN (mkConst ``Rem.bits) #[new, list ps, T', x, toExpr n, h, hn])
      walkPieces new old ps T' (mkExpectedPropHint pf (rem ps T')) out fuel
    | (``Engine.twosBits, #[v, k]) =>
      let some k := lit? k | return out
      let size ← mkAppM ``Array.size #[x]
      bits (k + 1) (mkExpectedPropHint (mkApp2 (mkConst ``twos_size) v (toExpr k)) (← mkEq size (toExpr (k + 1))))
    | (``List.toArray, #[_, l]) =>
      let some n := listLen l | return out
      let size ← mkAppM ``Array.size #[x]
      bits n (mkExpectedPropHint (← mkEqRefl (toExpr n)) (← mkEq size (toExpr n)))
    | (``Cell.bits, #[c]) =>
      let (``Slice.toCellRemaining, #[t]) := c.getAppFnArgs | return out
      let (``Slice.mk, #[d, _, _]) := t.getAppFnArgs | return out
      if d.isAppOfArity ``Slice.prefixCell 2 then
        let some (s, gv) := cut? (mkApp2 (mkConst ``Slice.readBits) t (toExpr 0)) | return out
        let some hs ← skipped? s gv | return out
        let hX := mkAppN (mkConst ``cut_bits) #[s, gv, hs]
        let mut out := out
        if let some f ← atSlice old (withLits s) 1000 then
          if f.parts == parts then
            out := { out with addrs := out.addrs.push (parts, mkAppN (mkConst ``Rem.same_addr) #[new, old, list parts, T', x, s, gv, h, hs, hX, f.pf]) }
        let ps := parts.push .msgAddr
        return ← walkPieces new old ps T' (mkExpectedPropHint (mkAppN (mkConst ``Rem.addr) #[new, list parts, T', x, s, gv, h, hs, hX]) (rem ps T')) out fuel
      -- so many bits cut out
      if let (``Cell.mkOrdinary, #[b, rs]) := d.getAppFnArgs then
        let (``Slice.readBits, #[s, m]) := b.getAppFnArgs | return out
        let (``Slice.mk, #[c, p, q]) := s.getAppFnArgs | return out
        let some n := lit? m | return out
        let pn ← mkAppM ``HAdd.hAdd #[p, m]
        let std? ← if n == 267 then hyp? (mkApp (mkConst ``StdAt) s) else pure none
        let some hb ← (match std? with
          | some h => return some (mkApp2 (mkConst ``std_size) s h)
          | none => do omegaAny? (← mkLe pn (← mkAppM ``Array.size #[← normTerm (mkApp (mkConst ``Cell.bits) c)])) : MetaM (Option Expr)) | return out
        let hb := mkExpectedPropHint hb (← mkLe pn (← mkAppM ``Array.size #[mkApp (mkConst ``Cell.bits) c]))
        let hX := mkExpectedPropHint (mkApp2 (mkConst ``whole_rest) b rs) (← mkEq x b)
        let hn := mkAppN (mkConst ``size_read) #[x, m, c, p, q, hb, hX]
        let mut out := out
        if c == old then if let some f ← atPos old (withLits p) 1000 then if f.parts == parts then
          out := { out with nums := out.nums.push (parts, n, mkAppN (mkConst ``Rem.same_cut) #[new, old, list parts, T', x, m, p, q, h, hX, hn, f.pf]) }
        let (ps, pf) := match parts.back? with
          | some (.bits a) => (parts.pop.push (.bits (a + n)), mkAppN (mkConst ``Rem.more) #[new, list parts.pop, T', x, m, toExpr a, h, hn])
          | _ => (parts.push (.bits n), mkAppN (mkConst ``Rem.bits) #[new, list parts, T', x, m, h, hn])
        return ← walkPieces new old ps T' (mkExpectedPropHint pf (rem ps T')) out fuel
      -- all that was left of the data
      let some f ← atSlice old (withLits t) 1000 | return out
      unless f.parts == parts do return out
      unless T'.isAppOf ``List.toArray || T'.isAppOf ``Array.mkEmpty || T'.isAppOf ``Array.empty || T'.isAppOf ``EmptyCollection.emptyCollection do return out
      let pos ← normTerm (mkApp (mkConst ``Slice.bitPos) t)
      let size ← mkAppM ``Array.size #[← normTerm (mkApp (mkConst ``Cell.bits) (mkApp (mkConst ``Slice.cell) t))]
      let some hb ← omegaAny? (← mkLe pos size) | return out
      let hX := mkApp (mkConst ``rest_bits) t
      let h := mkExpectedPropHint (← mkAppM ``Rem.last #[h]) (rem parts x)
      let le ← mkLe (mkApp (mkConst ``Slice.bitPos) t) (← mkAppM ``Array.size #[mkApp (mkConst ``Cell.bits) (mkApp (mkConst ``Slice.cell) t)])
      let hb := mkExpectedPropHint hb le
      return { out with rest? := some (parts, fun m k => mkAppN (mkConst ``Rem.same_rest) #[new, old, list parts, m, x, t, h, hX, f.pf, hb, k]) }
    | _ => return out
where
  listLen (l : Expr) : (fuel : Nat := 1024) → Option Nat
    | 0 => none
    | fuel + 1 => match l.getAppFnArgs with
      | (``List.nil, _) => some 0
      | (``List.cons, #[_, _, l]) => (· + 1) <$> listLen l fuel
      | _ => none

/-- What stays of the data `old` in the cell `new`. -/
def staysOf (old new : Expr) : MetaM Stays := do
  let (``Builder.finalize, #[b]) := new.getAppFnArgs | return {}
  let empty ← mkAppOptM ``List.toArray #[mkConst ``Bool, ← mkAppOptM ``List.nil #[mkConst ``Bool]]
  let some (T, h) ← pieces new b empty (mkApp3 (mkConst ``pieces_start) new b (← mkEqRefl new)) 1000 | return {}
  walkPieces new old #[] T (mkAppN (mkConst ``rem_start) #[new, T, h]) { new, old } 1000

/-- `s.Same new old` for the place `s` (its parts before it, and itself). -/
def Stays.same? (S : Stays) (after : List Part) (part : Part) : Option Expr := do
  if let .bits n := part then if let some (_, _, pf) := S.nums.find? (fun x => x.1.toList == after && x.2.1 == n) then return pf
  if let .bits w := part then for (l, n, pf) in S.nums do if let some h := inside l.toList n pf w then return h
  if part == .msgAddr then if let some (_, pf) := S.addrs.find? (·.1.toList == after) then return pf
  let (l, pf) ← S.rest?
  if l.toList.isPrefixOf after then return pf (toExpr (after.drop l.size)) (toExpr part)
  -- (after `a` bits, the last of the parts, and `d` more)
  let .bits a ← l.back? | none
  let pre := l.toList.dropLast
  guard (pre.isPrefixOf after)
  let .bits x :: m := after.drop pre.length | none
  guard (a ≤ x)
  let h := pf (toExpr (Part.bits (x - a) :: m)) (toExpr part)
  return mkAppN (mkConst ``same_split) #[S.new, S.old, toExpr pre, toExpr m, toExpr a, toExpr (x - a), toExpr x, toExpr part, h,
    mkExpectedPropHint (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (toExpr x)) (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatAdd (toExpr a) (toExpr (x - a))) (toExpr x))]
where
  le (a b : Nat) : Expr := mkApp3 (mkConst ``of_decide_eq_true) (mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) (toExpr a) (toExpr b)) (mkApp2 (mkConst ``Nat.decLe) (toExpr a) (toExpr b))
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  /-- `w` bits after the parts `after`, in the `n` bits after `l` put back as one piece (`pf`). -/
  inside (l : List Part) (n : Nat) (pf : Expr) (w : Nat) : Option Expr := do
    if l == after then
      guard (w ≤ n)
      return mkAppN (mkConst ``same_first) #[S.new, S.old, toExpr l, toExpr n, toExpr w, pf, le w n]
    let within (d : Nat) : Option Expr := do
      guard (d + w ≤ n)
      return mkAppN (mkConst ``same_inside) #[S.new, S.old, toExpr l, toExpr n, toExpr d, toExpr w, pf, le (d + w) n]
    if let (true, [.bits d]) := (l.isPrefixOf after, after.drop l.length) then return ← within d
    let .bits a ← l.getLast? | none
    let pre := l.dropLast
    let (true, [.bits x]) := (pre.isPrefixOf after, after.drop pre.length) | none
    guard (a ≤ x)
    let h ← within (x - a)
    return mkAppN (mkConst ``same_split) #[S.new, S.old, toExpr pre, toExpr ([] : List Part), toExpr a, toExpr (x - a), toExpr x, toExpr part, h,
      mkExpectedPropHint (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (toExpr x)) (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatAdd (toExpr a) (toExpr (x - a))) (toExpr x))]

end TvmLean.Engine
