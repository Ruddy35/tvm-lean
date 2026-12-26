import TvmLean.Proofs.Books.Spec

/-!
# The statements of the books on one transaction, decided

`keptOk`, `owedOk`, `shareOk`, `fairOk`: programs that look at one transaction (its environment, the data before and after, the action list). Each says
`true` of whatever satisfies its statement (`Kept.ok`, ...): **`false` means that the statement is false of this transaction**. `true` says only that it is not
refuted: where it cannot be told who wrote (a signature is not looked at, nor what a contract was deployed with) or whether a message can be sent, the doubt is
the statement's.
-/

namespace TvmLean.Books

open TvmLean.Tx

/-! ## Who wrote -/

/-- Whether the message may be of `w`. -/
def mayBe (e : Env) (old : Cell) : Who → Bool
  | .sender s => decide (e.kind = .internal) && e.sender == s.get old
  | .senderIn path s => decide (e.kind = .internal) && match reached old path with | some c => e.sender == s.get c | none => true
  | .op n => decide (e.kind = .internal) && bitsToNat (e.body.readBits 32) == n
  | .self => decide (e.kind = .internal) && e.sender == e.myAddr.bits
  | .bounced => decide (e.kind = .internal) && e.info.bounced
  | .anyExternal => decide (e.kind = .external)
  | .anyInternal => decide (e.kind = .internal)
  | _ => true

def mayTell (who : List Who) (e : Env) (old : Cell) : Bool := who.any (mayBe e old)

theorem Who.Is.mayBe {e : Env} {old : Cell} {w : Who} (h : w.Is e old) : mayBe e old w = true := by
  cases w <;> simp only [Books.mayBe, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] <;> first | exact h | trivial | skip
  case senderIn path s =>
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    split
    · rename_i c hc; exact beq_iff_eq.2 (h2 c hc)
    · rfl

theorem mayTell_of {who : List Who} {e : Env} {old : Cell} (h : Authorised who e old) : mayTell who e old = true := by
  obtain ⟨w, hw, h⟩ := h
  exact List.any_eq_true.2 ⟨w, hw, Who.Is.mayBe h⟩

/-- What came at most. -/
def cameMost (a : Account) (e : Env) (old : Cell) : Nat :=
  if e.kind = .internal ∧ mayTell a.who e old = true then said a.comes e.body else 0

theorem came_le (a : Account) (e : Env) (old : Cell) : came a e old ≤ cameMost a e old := by
  unfold came cameMost
  split
  · rename_i h; rw [if_pos ⟨h.1, mayTell_of h.2⟩]; exact Nat.le_refl _
  · exact Nat.zero_le _

/-! ## What the messages order -/

/-- The body `b` of a message as `content` has it. -/
def bodyOf (b : Slice) : Slice := if b.readBits 1 = #[true] then Slice.ofCell b.cell.refs[b.refPos]! else b.advanceBits 1

/-- A message of the action `SENDRAWMSG mode msg` that can be sent: whether it leaves the network, and its body. -/
def sendable (e : Env) (mode : Nat) (msg : Cell) : Option (Bool × Slice) :=
  match parseRelaxedMsg msg validateMaxCells with
  | none => none
  | some m => match m.info with
    | .int _ _ _ _ _ value _ _ _ _ =>
      if mode &&& 0xc0 = 0 ∧ mode &&& 1 ≠ 0 ∧ e.balance < value.grams then none else some (false, bodyOf m.body)
    | .ext _ _ => some (true, bodyOf m.body)

theorem sendable_sent {e : Env} {mode : Nat} {msg : Cell} {x : Bool} {b : Slice} (h : sendable e mode msg = some (x, b)) :
    ∃ o, SentAs e mode msg o ∧ o.external = x ∧ content o = b := by
  unfold sendable at h
  split at h
  · cases h
  · rename_i m hm
    split at h
    · rename_i i1 bounce i2 i3 dest value i4 i5 i6 i7 hinfo
      split at h
      · cases h
      · rename_i hv
        cases h
        let out : Currencies := { grams := if mode &&& 0xc0 = 0 ∧ mode &&& 1 ≠ 0 then value.grams else 0 }
        refine ⟨OutMsg.mk false true bounce e.myAddr.bits (destAs e.addr dest) out 0 0 0 e.now m.init m.body, ⟨m, hm, ?_, Or.inl rfl, rfl, Or.inl rfl, Or.inl rfl⟩, rfl, rfl⟩
        rw [hinfo]
        refine ⟨rfl, rfl, rfl, fun h0 => ?_, fun _ => ?_, ?_⟩
        · by_cases h1 : mode &&& 1 ≠ 0
          · dsimp only [out]; rw [if_pos ⟨h0, h1⟩]; exact ⟨Nat.le_refl _, fun _ => rfl⟩
          · dsimp only [out]; rw [if_neg fun h => h1 h.2]; exact ⟨Nat.zero_le _, fun h => absurd h h1⟩
        · dsimp only [out]; split <;> omega
        · dsimp only [out]
          split
          · rename_i h1
            have : ¬e.balance < value.grams := fun h2 => hv ⟨h1.1, h1.2, h2⟩
            omega
          · omega
    · rename_i src dest hinfo
      cases h
      refine ⟨OutMsg.mk true true false e.myAddr.bits (destAs e.addr dest) { grams := 0 } 0 0 0 e.now m.init m.body, ⟨m, hm, ?_, Or.inl rfl, rfl, Or.inl rfl, Or.inl rfl⟩, rfl, rfl⟩
      rw [hinfo]
      exact ⟨rfl, rfl, rfl⟩

/-- What a list of actions orders: `none` if it sends a message of an operation not named; else a number it orders at least, and whether it is exactly that. -/
def orderedOf (d : Orders) (e : Env) : (fuel : Nat) → Cell → Option (Nat × Bool)
  | 0, _ => some (0, false)
  | fuel + 1, c =>
    if c.bits.size = 0 ∧ c.refs.size = 0 then some (0, true) else
    match parseOutAction c with
    | none => (orderedOf d e fuel c.refs[0]!).map fun r => (r.1, false)
    | some (.sendMsg mode msg) => match sendable e mode msg with
      | none => (orderedOf d e fuel c.refs[0]!).map fun r => (r.1, false)
      | some (true, _) => orderedOf d e fuel c.refs[0]!
      | some (false, b) => if opOf b ∈ d.ops then (orderedOf d e fuel c.refs[0]!).map fun r => (said d.says b + r.1, r.2) else none
    | some _ => orderedOf d e fuel c.refs[0]!

theorem parse_terminal {c : Cell} (h : Terminal c) : parseOutAction c = none := by
  have h2 := h.2
  unfold parseOutAction
  simp [Slice.ofCell, Slice.haveRefs, Slice.refsRemaining, h2]

theorem NoSend.prev {c : Cell} (h : NoSend c) (hc : ¬Terminal c) : NoSend c.refs[0]! := by
  intro i hi
  refine h (i + 1) ⟨fun j hj => ?_, ?_⟩
  · cases j with
    | zero => exact hc
    | succ j => rw [actionNode_succ_of_ref0 c _ rfl]; exact hi.1 j (by omega)
  · rw [actionNode_succ_of_ref0 c _ rfl]; exact hi.2

/-- **What a list orders is what the program finds.** -/
theorem Ordered.of {d : Orders} {e : Env} (fuel : Nat) {c : Cell} {x : Nat} (h : Ordered d e c x) :
    ∃ y b, orderedOf d e fuel c = some (y, b) ∧ y ≤ x ∧ (b = true → y = x) := by
  induction fuel generalizing c x with
  | zero => exact ⟨0, false, rfl, Nat.zero_le _, nofun⟩
  | succ fuel ih =>
    unfold orderedOf
    split
    · rename_i ht
      refine ⟨0, true, rfl, Nat.zero_le _, fun _ => ?_⟩
      cases h with
      | nothing => rfl
      | send hp => rw [parse_terminal ht] at hp; cases hp
      | invalid hc => exact absurd ht hc
      | other hp => rw [parse_terminal ht] at hp; cases hp
    · rename_i ht
      cases h with
      | nothing h =>
        obtain ⟨y, b, h1, h2, h3⟩ := ih (.nothing (d := d) (e := e) (NoSend.prev h ht))
        have h0 : y = 0 := by omega
        subst h0
        split
        · exact ⟨0, false, by rw [h1]; rfl, h2, nofun⟩
        · rename_i mode msg hp
          exact absurd ⟨fun j hj => by obtain rfl : j = 0 := by omega
                                       exact ht, mode, msg, hp⟩ (h 0)
        · exact ⟨0, b, h1, h2, h3⟩
      | send hp hr hy h =>
        subst hr
        obtain ⟨y, b, h1, h2, h3⟩ := ih h
        rw [hp]
        simp only
        split
        · exact ⟨y, false, by rw [h1]; rfl, by omega, nofun⟩
        · rename_i b' hs
          obtain ⟨o, ho, hx, _⟩ := sendable_sent hs
          have := hy o ho
          rw [Orders.Of, if_pos hx] at this
          subst this
          exact ⟨y, b, h1, by omega, fun hb => by rw [h3 hb]; omega⟩
        · rename_i b' hs
          obtain ⟨o, ho, hx, hc⟩ := sendable_sent hs
          have := hy o ho
          rw [Orders.Of, if_neg (by rw [hx]; decide), hc] at this
          rw [if_pos this.1, h1]
          exact ⟨_, b, rfl, by rw [this.2]; omega, fun hb => by rw [this.2, ← h3 hb]⟩
      | invalid _ hp hr h =>
        subst hr
        obtain ⟨y, b, h1, h2, h3⟩ := ih h
        rw [hp]
        exact ⟨y, false, by simp only [h1]; rfl, by omega, nofun⟩
      | other hp ha hr h =>
        subst hr
        obtain ⟨y, b, h1, h2, h3⟩ := ih h
        rw [hp]
        split
        · rename_i hp'; cases hp'
        · rename_i mode msg hp'; cases hp'; exact absurd rfl (ha _ _)
        · exact ⟨y, b, h1, h2, h3⟩

/-! ## The statements -/

/-- (No list has more actions than this many: the network takes 255.) -/
def most : Nat := 1024

def keptOk (a : Account) (e : Env) (old new acts : Cell) : Bool := match orderedOf a.goes e most acts with
  | none => false
  | some (x, _) => decide (total a.held new + x ≤ total a.held old + cameMost a e old)

def owedOk (a : Account) (e : Env) (old new acts : Cell) : Bool := match orderedOf a.goes e most acts with
  | none => false
  | some (x, _) => decide (total a.held old + x ≤ total a.held new + cameMost a e old)

def shareOk (rs : List (List Place)) (s : List Place) (but : List Who) (e : Env) (old new _acts : Cell) : Bool :=
  decide (0 < total s old → product rs old * power (total s new) rs.length ≤ product rs new * power (total s old) rs.length) || mayTell but e old

def exact (x s : Nat) (e : Env) (old : Cell) : List (List Place × List Says) → Bool
  | [] => false
  | (r, w) :: l => decide (said w e.body * s < (x + 1) * total r old) || exact x s e old l

def fairOk (op : Nat) (paid : List (List Place × List Says)) (s : List Place) (mints : Orders) (e : Env) (old _new acts : Cell) : Bool :=
  if (e.kind = .internal ∧ e.bounced = false) ∧ opOf e.body = op then match orderedOf mints e most acts with
    | none => false
    | some (x, true) => decide (0 < x) && (decide (total s old = 0) || exact x (total s old) e old paid)
    | some (_, false) => true
  else true

variable {a : Account} {e : Env} {old new acts : Cell}

theorem Kept.ok (h : Kept a e old new acts) : keptOk a e old new acts = true := by
  obtain ⟨x, h, h'⟩ := h
  obtain ⟨y, b, h1, h2, _⟩ := Ordered.of most h
  have := came_le a e old
  simp only [keptOk, h1, decide_eq_true_eq]
  omega

theorem Owed.ok (h : Owed a e old new acts) : owedOk a e old new acts = true := by
  obtain ⟨x, h, h'⟩ := h
  obtain ⟨y, b, h1, h2, _⟩ := Ordered.of most h
  have := came_le a e old
  simp only [owedOk, h1, decide_eq_true_eq]
  omega

theorem Share.ok {rs : List (List Place)} {s : List Place} {but : List Who} (h : Share rs s but e old new acts) : shareOk rs s but e old new acts = true := by
  rw [shareOk, Bool.or_eq_true, decide_eq_true_eq]
  exact h.imp id mayTell_of

theorem Exact.ok {x s : Nat} {l : List (List Place × List Says)} (h : Exact x s e old l) : exact x s e old l = true := by
  induction l with
  | nil => exact h.elim
  | cons q l ih =>
    rw [exact, Bool.or_eq_true, decide_eq_true_eq]
    exact h.imp id ih

theorem Fair.ok {op : Nat} {paid : List (List Place × List Says)} {s : List Place} {mints : Orders} (h : Fair op paid s mints e old new acts) :
    fairOk op paid s mints e old new acts = true := by
  unfold fairOk
  split
  · rename_i hk
    obtain ⟨x, h, h0, hx⟩ := h hk.1 hk.2
    obtain ⟨y, b, h1, _, h3⟩ := Ordered.of most h
    rw [h1]
    cases b with
    | false => rfl
    | true =>
      cases h3 rfl
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨h0, ?_⟩
      rcases Nat.eq_zero_or_pos (total s old) with h | h
      · exact Or.inl h
      · exact Or.inr (hx h).ok
  · rfl

end TvmLean.Books
