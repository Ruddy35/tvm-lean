import TvmLean.Proofs.Books.Body
import TvmLean.Proofs.Engine.Money

/-!
# What the numbers of the books are on a path: the lemmas

`num s b` of a slice the run has read is the read itself (`At`: where the parts before it end, as the engine writes the place); of a cell the run has
built, the number it put there (`Engine.Rem`: the pieces the cell is made of).
-/

namespace TvmLean.Books

open TvmLean.Tx TvmLean.Engine

variable {b : Slice} {c : Cell} {l : List Part} {T X : BitString} {p q n v k : Nat} {e : Env} {old new acts : Cell} {mode : Nat} {msg : Cell} {o : OutMsg}

/-! ## A slice -/

/-- The parts `l`, from the first bit of the slice, end at `p`. -/
def At (b : Slice) (l : List Part) (p : Nat) : Prop := endOf b.cell l b.bitPos = p

theorem at_start (h : b.bitPos = p) : At b [] p := h
theorem At.bits (h : At b l p) (n : Nat) : At b (l ++ [.bits n]) (p + n) := by
  unfold At at *
  rw [endOf_append, h]; rfl
theorem At.coins (h : At b l p) (q : Nat) : At b (l ++ [.coins]) (p + 4 + bitsToNat (Slice.readBits ⟨b.cell, p, q⟩ 4) * 8) := by
  unfold At at *
  rw [endOf_append, h, Nat.mul_comm, Nat.add_assoc]; rfl
theorem At.addr {gv : Nat} (h : At b l p) (hs : Slice.skipMessageAddr ⟨b.cell, p, q⟩ gv = .ok (afterAddr ⟨b.cell, p, q⟩ gv)) :
    At b (l ++ [.msgAddr]) (addrEnd b.cell p gv) := by
  unfold At at *
  rw [endOf_append, h]
  have := (addrSize_of hs).2.1
  exact this.symm

theorem num_coins_at (h : At b l p) (q q' : Nat) :
    num ⟨l, .coins⟩ b = bitsToNat (Slice.readBits ⟨b.cell, p + 4, q⟩ (bitsToNat (Slice.readBits ⟨b.cell, p, q'⟩ 4) * 8)) := by
  unfold At at h
  unfold num
  simp only [h]
  rfl
theorem num_bits_at (h : At b l p) (n q : Nat) : num ⟨l, .bits n⟩ b = bitsToNat (Slice.readBits ⟨b.cell, p, q⟩ n) := by
  unfold At at h
  unfold num
  simp only [h]
  rfl

/-! ## A cell the run has built -/

theorem amount_num (s : List Part) : num ⟨s, .coins⟩ (Slice.ofCell c) = (Place.mk s .coins).amount c := by
  unfold num Place.amount
  simp only [Nat.mul_comm 8]
  rfl

/-- An amount put after the parts `l`. -/
theorem num_coins (h : Rem c l (natToBits (bytesLen v) 4 ++ (natToBits v (bytesLen v * 8) ++ T))) (hn : bytesLen v < 16) :
    num ⟨l, .coins⟩ (Slice.ofCell c) = v := by rw [amount_num]; exact amount_of h hn
/-- No amount: four zeros. -/
theorem num_zero (h : Rem c l (natToBits v k ++ T)) (hk : 4 ≤ k) (hv : v < 2 ^ (k - 4)) : num ⟨l, .coins⟩ (Slice.ofCell c) = 0 := by
  rw [amount_num]; exact amount_zero h hk hv

theorem num_piece (h : Rem c l (X ++ T)) (hn : X.size = n) : num ⟨l, .bits n⟩ (Slice.ofCell c) = bitsToNat X := by
  obtain ⟨A, h1, h2⟩ := h
  unfold AtBit at h2
  unfold num
  simp only [Slice.ofCell, h2, Part.size, ← hn]
  rw [h1, extract_mid]
theorem nat_piece (hv : v < 2 ^ n) : bitsToNat (natToBits v n) = v := by rw [bitsToNat_natToBits, Nat.mod_eq_of_lt hv]

theorem opOf_body (h : (Who.op k).Is e old) : opOf e.body = k := h.2

/-! ## What a body says -/

theorem said_nil : said [] b = 0 := rfl
theorem said_not {w : Says} {ws : List Says} (h : ¬w.Is b) (h' : said ws b = v) : said (w :: ws) b = v := by
  rw [said, if_neg h, h', Nat.zero_add]
theorem said_yes {w : Says} {ws : List Says} {x : Nat} (h : w.Is b) (hx : num w.num b = x) (h' : said ws b = v) : said (w :: ws) b = x + v := by
  rw [said, if_pos h, hx, h']
theorem not_op {j : Nat} {s : Place} {i : Option (Place × Nat)} (h : opOf b = k) (hk : k ≠ j) : ¬(Says.mk j s i).Is b := fun h' => hk (h.symm.trans h'.1)
theorem is_op {s : Place} (h : opOf b = k) : (Says.mk k s none).Is b := ⟨h, fun _ hq => by cases hq⟩
theorem is_if {s t : Place} {i x : Nat} (h : opOf b = k) (hx : num t b = x) (hi : x = i) : (Says.mk k s (some (t, i))).Is b :=
  ⟨h, fun q hq => by cases hq; exact hx.trans hi⟩
theorem not_if {j : Nat} {s t : Place} {i x : Nat} (hx : num t b = x) (hi : x ≠ i) : ¬(Says.mk j s (some (t, i))).Is b :=
  fun h => hi (hx.symm.trans (h.2 _ rfl))

theorem came_of {a : Account} (hk : e.kind = .internal) (hw : Authorised a.who e old) (hv : said a.comes e.body = v) : came a e old = v := by
  rw [came, if_pos ⟨hk, hw⟩, hv]

/-! ## What the action list orders -/

theorem sendMsg_node (m : Nat) (prev msg : Cell) : ¬Terminal (TvmLean.OutAction.sendMsg m prev msg) := fun h => by
  have := h.2
  simp [TvmLean.OutAction.sendMsg, Cell.mkOrdinary] at this

theorem ordered_send {d : Orders} {m x y : Nat} {prev : Cell} (hy : ∀ o, SentAs e (m % 256) msg o → d.Of o y) (h : Ordered d e prev x) :
    Ordered d e (TvmLean.OutAction.sendMsg m prev msg) (y + x) := by
  rcases hp : parseOutAction (TvmLean.OutAction.sendMsg m prev msg) with _ | a
  · exact .invalid (sendMsg_node m prev msg) hp rfl h
  · cases parseOutAction_sendMsg_eq hp
    exact .send hp rfl hy h

/-- A message with an internal header, its body in its first reference. -/
theorem of_ref {d : Orders} {Y : BitString} {x k : Nat} (h0 : msg.bits.extract 0 1 = #[false]) (hs : msg.bits.extract 4 6 = #[false, false])
    (hd : ∃ r, Slice.skipMessageAddr ⟨msg, 6, 0⟩ 0 = .ok r) (hr : Engine.Rem msg [.bits 6, .msgAddr, .coins] (Y ++ T)) (hY : Y.size = 107)
    (hz : Y.extract 0 9 = #[false, false, false, false, false, false, false, false, false]) (hi : Y.extract 105 107 = #[false, true])
    (hc : msg.refs[0]! = c) (ho : opOf (Slice.ofCell c) = k) (hm : k ∈ d.ops) (hx : said d.says (Slice.ofCell c) = x) :
    ∀ o, SentAs e mode msg o → d.Of o x := by
  intro o h
  obtain ⟨_, _, _, _, _, _, he, _⟩ := h.header h0 hs
  unfold Orders.Of
  rw [if_neg (by rw [he]; decide), SentAs.said_ref h h0 hs hd hr hY hz hi, hc, ho, hx]
  exact ⟨hm, rfl⟩

/-! ### Known bits taken apart -/

/-- The first bits of a piece as a piece of their own. -/
theorem rem_split {A B Z : BitString} (h : Engine.Rem c l (Z ++ T)) (hz : Z = A ++ B) : Engine.Rem c l (A ++ (B ++ T)) := by
  rwa [hz, Array.append_assoc] at h
/-- Two pieces as one. -/
theorem rem_glue {A B Z : BitString} (h : Engine.Rem c l (A ++ (B ++ T))) (hz : A ++ B = Z) : Engine.Rem c l (Z ++ T) := by
  rwa [← Array.append_assoc, hz] at h
/-- An empty piece. -/
theorem rem_skip {Z : BitString} (h : Engine.Rem c l (Z ++ T)) (hz : Z = #[]) : Engine.Rem c l T := by rwa [hz, Array.empty_append] at h
/-- The last piece. -/
theorem rem_more (h : Engine.Rem c l X) : Engine.Rem c l (X ++ (#[] : BitString)) := by rwa [Array.append_empty]
/-- An amount whose length and bytes are pieces. -/
theorem num_coins' {m : Nat} (h : Rem c l (natToBits m 4 ++ (X ++ T))) (hn : m < 16) (hx : X.size = m * 8) :
    num ⟨l, .coins⟩ (Slice.ofCell c) = bitsToNat X := by
  obtain ⟨A, h1, h2⟩ := h
  unfold AtBit at h2
  have z4 : (natToBits m 4).size = 4 := natToBits_size _ 4
  have e1 : c.bits.extract A.size (A.size + 4) = natToBits m 4 := by
    have := extract_mid A (natToBits m 4) (X ++ T)
    rwa [z4, ← h1] at this
  have e2 : c.bits.extract (A.size + 4) (A.size + 4 + m * 8) = X := by
    have := extract_mid (A ++ natToBits m 4) X T
    rwa [Array.append_assoc, ← h1, Array.size_append, z4, hx] at this
  unfold num
  simp only [Slice.ofCell, h2, e1, bitsToNat_natToBits m 4, Nat.mod_eq_of_lt (show m < 2 ^ 4 by simpa using hn)]
  rw [e2]

theorem rem_coins0 (h : Rem c l (natToBits 0 4 ++ T)) : Rem c (l ++ [.coins]) T := Rem.coins (X := #[]) (by simpa using h) (by decide) rfl
theorem num_coins0 (h : Rem c l (natToBits 0 4 ++ T)) : num ⟨l, .coins⟩ (Slice.ofCell c) = 0 := num_zero h (Nat.le_refl _) (by decide)

/-! ### A body in the message itself -/

/-- The slice of `c` after the parts `l`. -/
def after (c : Cell) (l : List Part) : Slice := ⟨c, endOf c l 0, 0⟩

theorem endOf_app (l m : List Part) (p : Nat) : endOf c (l ++ m) p = endOf c m (endOf c l p) := by
  induction l generalizing p with
  | nil => rfl
  | cons k l ih => exact ih _

theorem num_after (l m : List Part) (k : Part) : num ⟨m, k⟩ (after c l) = num ⟨l ++ m, k⟩ (Slice.ofCell c) := by
  unfold num after
  simp only [Slice.ofCell, endOf_app]
theorem op_after (l : List Part) : opOf (after c l) = num ⟨l, .bits 32⟩ (Slice.ofCell c) := by
  unfold num after opOf
  simp only [Slice.ofCell, Part.size]
theorem op_cell : opOf (Slice.ofCell c) = num ⟨[], .bits 32⟩ (Slice.ofCell c) := by
  unfold num opOf
  simp only [Slice.ofCell, Part.size, endOf]
/-- What the bits after the parts `l` are, as a cell of their own. -/
theorem rest_built (h : Rem c l T) : (after c l).toCellRemaining.bits = T := by
  obtain ⟨A, h1, h2⟩ := h
  unfold AtBit at h2
  simp only [after, Slice.toCellRemaining, Cell.mkOrdinary, h2, h1]
  simp

/-- A message with an internal header, its body in the message itself. -/
theorem of_here {d : Orders} {Y : BitString} {x k : Nat} (h0 : msg.bits.extract 0 1 = #[false]) (hs : msg.bits.extract 4 6 = #[false, false])
    (hd : ∃ r, Slice.skipMessageAddr ⟨msg, 6, 0⟩ 0 = .ok r) (hr : Engine.Rem msg [.bits 6, .msgAddr, .coins] (Y ++ T)) (hY : Y.size = 107)
    (hz : Y.extract 0 9 = #[false, false, false, false, false, false, false, false, false]) (hi : Y.extract 105 107 = #[false, false]) (hm : k ∈ d.ops)
    (ho : opOf (after msg [.bits 6, .msgAddr, .coins, .bits 107]) = k) (hx : said d.says (after msg [.bits 6, .msgAddr, .coins, .bits 107]) = x)
    (ho' : opOf (Slice.ofCell (after msg [.bits 6, .msgAddr, .coins, .bits 107]).toCellRemaining) = k)
    (hx' : said d.says (Slice.ofCell (after msg [.bits 6, .msgAddr, .coins, .bits 107]).toCellRemaining) = x) :
    ∀ o, SentAs e mode msg o → d.Of o x := by
  intro o h
  obtain ⟨_, _, _, _, _, _, he, _⟩ := h.header h0 hs
  unfold Orders.Of
  rw [if_neg (by rw [he]; decide)]
  rcases SentAs.said_here h h0 hs hd hr hY hz hi with hc | hc
  · have hc : content o = after msg [.bits 6, .msgAddr, .coins, .bits 107] := hc
    rw [hc, ho, hx]; exact ⟨hm, rfl⟩
  · have hc : content o = Slice.ofCell (after msg [.bits 6, .msgAddr, .coins, .bits 107]).toCellRemaining := hc
    rw [hc, ho', hx']; exact ⟨hm, rfl⟩

/-! ## The statements -/

theorem kept_of {a : Account} {x c : Nat} (h : Ordered a.goes e acts x) (hc : c ≤ came a e old) (h' : total a.held new + x ≤ total a.held old + c) :
    Kept a e old new acts := ⟨x, h, Nat.le_trans h' (Nat.add_le_add_left hc _)⟩
theorem owed_of {a : Account} {x c : Nat} (h : Ordered a.goes e acts x) (hc : c ≤ came a e old) (h' : total a.held old + x ≤ total a.held new + c) :
    Owed a e old new acts := ⟨x, h, Nat.le_trans h' (Nat.add_le_add_left hc _)⟩
theorem no_clock (h : Who.clock.Is e old) : ¬(e.kind = .internal ∧ e.bounced = false) := fun h' => h.1 h'.1
theorem no_external (h : ¬e.kind = .internal) : ¬(e.kind = .internal ∧ e.bounced = false) := fun h' => h h'.1
theorem vacuous {p G : Prop} (h : ¬p) : p → G := fun h' => absurd h' h
theorem no_flag (h : ¬(if e.bounced = true then (-1 : Int) else 0) = 0) : ¬(e.kind = .internal ∧ e.bounced = false) := fun h' => by simp [h'.2] at h
theorem no_bounced (h : Who.bounced.Is e old) : ¬(e.kind = .internal ∧ e.bounced = false) := fun h' => by
  have h1 : e.info.bounced = true := h.2
  have h2 : e.info.bounced = false := h'.2
  rw [h1] at h2; cases h2

/-- `r / s` does not fall, for each of the reserves. -/
def Each (old new : Cell) (s : List Place) : List (List Place) → Prop
  | [] => True
  | r :: rs => total r old * total s new ≤ total r new * total s old ∧ Each old new s rs

theorem share_each {s : List Place} {rs : List (List Place)} (h : Each old new s rs) :
    0 < total s old → product rs old * power (total s new) rs.length ≤ product rs new * power (total s old) rs.length := by
  intro _
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    have h1 := Nat.mul_le_mul h.1 (ih h.2)
    simp only [product, power, List.length_cons]
    rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm (total r new)]
    exact h1

theorem or_of {p q : Prop} (h : ¬p → q) : p ∨ q := (Classical.em p).imp id h
theorem fair_other {i k : Nat} {G : Prop} (h : opOf e.body = k) (hk : k ≠ i) : opOf e.body = i → G := fun h' => absurd (h.symm.trans h') hk
theorem came_zero {a : Account} : 0 ≤ came a e old := Nat.zero_le _

end TvmLean.Books
