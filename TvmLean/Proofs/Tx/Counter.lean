import TvmLean.Proofs.Tx.Standard

/-!
# The counter of the data, of external and of internal messages in one rule

`CounterBy s w q w' q' who`: `Tx.CounterGuard s w q` and `Tx.InsideGuard s w' q' who` (TvmLean/Proofs/Tx/Standard.lean) of data that are an ordinary cell, which they stay. The
rule the engine proves beside `Tx.Guarded` (`contract-check --standard`, the way for large codes); `KeepsRuleWith.counted` gives the two back, so that `no_replay`,
`no_replay_while` and `no_replay_of` say of it what they say of them.
-/

namespace TvmLean.Tx

variable {s : Place} {w q w' q' : Nat} {who : List Who} {e : Env} {old new actions : Cell}

/-- The message carries the counter of the data (`Counted`), which then grows. -/
def Moves (s : Place) (w q : Nat) (e : Env) (old new : Cell) : Prop :=
  bitsToNat ((e.body.advanceBits q).readBits w) = s.num old ∧ s.num old < s.num new

/-- The message, an external or an internal one, does so: with the counter in the `w` bits at the bit `q` of the body of an external one, in the `w'` at `q'` of an internal one. -/
def Moved (s : Place) (w q w' q' : Nat) (e : Env) (old new : Cell) : Prop :=
  (e.kind = .external ∧ Moves s w q e old new) ∨ (e.kind = .internal ∧ Moves s w' q' e old new)

/-- What `CounterBy` asks of the data alone, once they were changed: the counter is no smaller, and the message carried it and it grew, or the message
is no external one and, if it is an internal one, of one of `who`. -/
def CountData (s : Place) (w q w' q' : Nat) (who : List Who) (e : Env) (old new : Cell) : Prop :=
  s.num old ≤ s.num new ∧ (Moved s w q w' q' e old new ∨ (e.kind ≠ .external ∧ (e.kind ≠ .internal ∨ Authorised who e old)))

/-- **The counter of the data guards what is signed**, of data that are an ordinary cell: they stay one, the number at the place `s` never becomes smaller, and a message
that carries this number (`Moved`: in the `w` bits at the bit `q` of the body of an external one, the `w'` at `q'` of an internal one) makes it grow. An external message that takes effect does so; an internal one does so, is of one of
`who`, or changes nothing and makes the contract do nothing. -/
def CounterBy (s : Place) (w q w' q' : Nat) (who : List Who) (e : Env) (old new actions : Cell) : Prop :=
  old.special = false → new.special = false ∧ s.num old ≤ s.num new ∧
    (Moved s w q w' q' e old new ∨ (e.kind ≠ .external ∧ (e.kind ≠ .internal ∨ Authorised who e old ∨ (new = old ∧ actions = Cell.empty))))

theorem CounterBy.counterGuard (h : CounterBy s w q w' q' who e old new actions) (ho : old.special = false) : CounterGuard s w q e old new actions :=
  ⟨(h ho).2.1, fun hk => (h ho).2.2.elim (·.elim (·.2) fun h => absurd (hk.symm.trans h.1) (by decide)) fun h => absurd hk h.1⟩

theorem CounterBy.insideGuard (h : CounterBy s w q w' q' who e old new actions) (ho : old.special = false) : InsideGuard s w' q' who e old new actions := by
  obtain ⟨_, h1, h2⟩ := h ho
  rcases h2 with (⟨hk, _⟩ | ⟨_, h2⟩) | ⟨_, h2 | h2 | h2⟩
  · exact ⟨h1, fun h => absurd (hk.symm.trans h.1) (by decide)⟩
  · exact insideGuard_of ⟨h1, .inr (.inr h2)⟩
  · exact ⟨h1, fun h => absurd h.1 h2⟩
  · exact insideGuard_of ⟨h1, .inl h2⟩
  · exact insideGuard_of ⟨h1, .inr (.inl h2)⟩

/-- The number of no bits is 0. -/
theorem num_none {l : List Part} {c : Cell} : (Place.mk l (.bits 0)).num c = 0 := by
  have h : ((Place.mk l (.bits 0)).get c).size = 0 := by simp [Place.get, Part.size]; omega
  rw [Place.num, Array.eq_empty_of_size_eq_zero h]; rfl

/-- **With a counter of no bits, which cannot grow, no external message takes effect.** -/
theorem CounterBy.noExternal {l : List Part} (h : CounterBy ⟨l, .bits 0⟩ w q w' q' who e old new actions) (ho : old.special = false) : ExternalSigned [] e old new actions :=
  fun hk => absurd ((h.counterGuard ho).2 hk).2 (by rw [num_none, num_none]; decide)

/-- **The two rules of the counter, of the accounts whose data are an ordinary cell**, which they stay. -/
theorem KeepsRuleWith.counted {Lib : LibCond} {C : Cell} {P : Option Cell → Prop} {K : Env → Cell → Prop} {R : Env → Cell → Cell → Cell → Prop}
    (hrun : KeepsRuleWith Lib C P K R) (hR : ∀ e old new a, R e old new a → CounterBy s w q w' q' who e old new a) :
    KeepsRuleWith Lib C (fun d => P d ∧ (d.getD Cell.empty).special = false) K
      (fun e old new a => CounterGuard s w q e old new a ∧ InsideGuard s w' q' who e old new a) := by
  intro e data c4 c5 hwf ⟨hP, ho⟩ hran
  obtain ⟨h4, hk, hr⟩ := hrun e data c4 c5 hwf hP hran
  have h := hR _ _ _ _ hr
  exact ⟨⟨h4, (h ho).1⟩, hk, h.counterGuard ho, h.insideGuard ho⟩

/-! ## The parts of it, of a run at its end -/

theorem moves_of {a b : Nat} (hc : bitsToNat ((e.body.advanceBits q).readBits w) = s.num old) (ho : s.num old = a) (hn : s.num new = b) (h : a < b) :
    Moves s w q e old new := ⟨hc, by rw [ho, hn]; exact h⟩

/-- The counter moved before (`c`), and is not smaller since. -/
theorem Moves.trans {c : Cell} (h : Moves s w q e old c) (hn : s.num c ≤ s.num new) : Moves s w q e old new := ⟨h.1, Nat.lt_of_lt_of_le h.2 hn⟩

theorem CountData.moved (hk : e.kind = .external) (h : Moves s w q e old new) : CountData s w q w' q' who e old new := ⟨Nat.le_of_lt h.2, .inl (.inl ⟨hk, h⟩)⟩
theorem CountData.movedInside (hk : e.kind = .internal) (h : Moves s w' q' e old new) : CountData s w q w' q' who e old new := ⟨Nat.le_of_lt h.2, .inl (.inr ⟨hk, h⟩)⟩

theorem CountData.told (hk : e.kind = .internal) (hle : s.num old ≤ s.num new) (h : Authorised who e old) : CountData s w q w' q' who e old new :=
  ⟨hle, .inr ⟨by rw [hk]; decide, .inr h⟩⟩

theorem CountData.clock (hk : e.kind = .tick ∨ e.kind = .tock) (hle : s.num old ≤ s.num new) : CountData s w q w' q' who e old new :=
  ⟨hle, .inr ⟨by rcases hk with h | h <;> rw [h] <;> decide, .inl (by rcases hk with h | h <;> rw [h] <;> decide)⟩⟩

/-- New data whose counter is no smaller than that of the data `c` of the middle of a run. -/
theorem CountData.trans {c : Cell} (h : CountData s w q w' q' who e old c) (hn : s.num c ≤ s.num new) : CountData s w q w' q' who e old new :=
  ⟨Nat.le_trans h.1 hn, h.2.imp (·.imp (·.imp id (·.trans hn)) (·.imp id (·.trans hn))) id⟩

/-- The end of a run that has changed the data, or done anything else. -/
theorem CounterBy.of_data (hn : new.special = false) (h : CountData s w q w' q' who e old new) : CounterBy s w q w' q' who e old new actions :=
  fun _ => ⟨hn, h.1, h.2.imp id fun h => ⟨h.1, h.2.imp id .inl⟩⟩

/-- The end of a run that has done nothing, not on an external message. -/
theorem CounterBy.idle (hk : e.kind ≠ .external) (h : actions = Cell.empty) : CounterBy s w q w' q' who e old old actions :=
  fun ho => ⟨ho, Nat.le_refl _, .inr ⟨hk, .inr (.inr ⟨rfl, h⟩)⟩⟩

/-! The number at the counter's place, read as the code reads it. -/

theorem num_same {n : Nat} {l : List Part} {a b : Cell} (h : (Place.mk l (.bits n)).Same a b) : (Place.mk l (.bits n)).num a = (Place.mk l (.bits n)).num b :=
  congrArg bitsToNat h

end TvmLean.Tx
