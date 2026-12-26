import TvmLean.Proofs.Books.Spec
import TvmLean.Proofs.Engine.Kept

/-!
# The body of a message a contract writes

`SentAs.said_ref`: a message with an empty source, no extra currencies, zero fees and no `StateInit` (what every contract writes), its body in a
reference: `content o` is that reference. `SentAs.said_here`: the body in the message itself.
-/

namespace TvmLean.Books

open TvmLean.Tx TvmLean.Engine

variable {e : Env} {mode : Nat} {msg : Cell} {o : OutMsg} {l : List Part} {Y T : BitString}

/-- Where the reader of an amount stops. -/
theorem Reader.grams_after {s : Slice} {x : Nat × Slice} (h : Reader.grams s = some x) :
    x.2 = { s with bitPos := s.bitPos + 4 + bitsToNat (s.readBits 4) * 8 } := by
  have e : (16 - 1).log2.succ = 4 := by decide
  simp only [Reader.grams, Reader.varUInt, Reader.lessThan, Reader.bind_eq_some, e] at h
  obtain ⟨len, s1, ⟨v, s2, hv, hl⟩, hx⟩ := h
  rw [Reader.uint_eq_some] at hv hx
  split at hl
  · rw [Reader.pure_eq_some] at hl
    cases hl
    obtain ⟨_, hv⟩ := hv
    cases hv
    rw [hx.2]
    simp only [Slice.advanceBits, Nat.mul_comm 8]
  · rw [Reader.fail_eq_some] at hl; exact hl.elim

theorem Reader.gramsC_after {s : Slice} {x : (Nat × Bool) × Slice} (h : Reader.gramsC s = some x) :
    x.2 = { s with bitPos := s.bitPos + 4 + bitsToNat (s.readBits 4) * 8 } := by
  have e : (16 - 1).log2.succ = 4 := by decide
  simp only [Reader.gramsC, Reader.lessThan, Reader.bind_eq_some, e] at h
  obtain ⟨len, s1, ⟨v, s2, hv, hl⟩, w, s3, hw, hx⟩ := h
  rw [Reader.uint_eq_some] at hv hw
  rw [Reader.pure_eq_some] at hx
  split at hl
  · rw [Reader.pure_eq_some] at hl
    cases hl
    obtain ⟨_, hv⟩ := hv
    cases hv
    obtain ⟨_, hw⟩ := hw
    cases hw
    rw [hx]
    simp only [Slice.advanceBits, Nat.mul_comm 8]
  · rw [Reader.fail_eq_some] at hl; exact hl.elim

/-- The rest of a `do` in `Option`, by its cases. -/
local macro "tail_cases " h:ident : tactic => `(tactic| (
  repeat' split at $h:ident
  all_goals try simp only [Option.bind_none, Option.bind_some, reduceCtorEq, Option.pure_def, Option.some.injEq] at $h:ident
  all_goals repeat' split at $h:ident
  all_goals try simp only [Option.bind_none, Option.bind_some, reduceCtorEq, Option.pure_def, Option.some.injEq] at $h:ident
  all_goals repeat' split at $h:ident
  all_goals try simp only [Option.bind_none, Option.bind_some, reduceCtorEq, Option.pure_def, Option.some.injEq] at $h:ident
  all_goals (subst $h; rfl)))

/-- **Where the body of the message is**: after the destination and the amount come so many bits `Y`: no extra currencies, two amounts of zero, the times,
no `StateInit`. -/
theorem SentAs.body_at (h : SentAs e mode msg o) (h0 : msg.bits.extract 0 1 = #[false]) (hs : msg.bits.extract 4 6 = #[false, false])
    (hd : ∃ r, Slice.skipMessageAddr ⟨msg, 6, 0⟩ 0 = .ok r) (hr : Engine.Rem msg [.bits 6, .msgAddr, .coins] (Y ++ T)) (hY : Y.size = 107)
    (hz : Y.extract 0 9 = #[false, false, false, false, false, false, false, false, false]) (hi : Y.extract 105 106 = #[false]) :
    let b : Slice := ⟨msg, endOf msg [.bits 6, .msgAddr, .coins] 0 + 106, 0⟩
    o.body = b ∨ o.body = bodyInRef b := by
  obtain ⟨m, hp, -, -, -, -, hb⟩ := h
  suffices hm : m.body = ⟨msg, endOf msg [.bits 6, .msgAddr, .coins] 0 + 106, 0⟩ by rw [hm] at hb; exact hb
  clear hb
  obtain ⟨A, hA, hA'⟩ := hr
  unfold AtBit at hA'
  -- what is read in `Y`
  have read : ∀ k n, k + n ≤ 107 → Slice.readBits ⟨msg, A.size + k, 0⟩ n = Y.extract k (k + n) := by
    intro k n hk
    show msg.bits.extract (A.size + k) (A.size + k + n) = _
    rw [hA]
    apply Array.ext
    · simp only [Array.size_extract, Array.size_append]; omega
    · intro i h1 h2
      simp only [Array.size_extract, Array.size_append] at h1 h2
      simp only [Array.getElem_extract, Array.getElem_append]
      rw [dif_neg (by omega), dif_pos (by omega)]
      congr 1; omega
  have sub : ∀ k n, k + n ≤ 9 → Y.extract k (k + n) = (#[false, false, false, false, false, false, false, false, false] : BitString).extract k (k + n) := by
    intro k n hk
    rw [← hz, Array.extract_extract]
    congr 1 <;> omega
  have r1 : Slice.readBits ⟨msg, A.size, 0⟩ 1 = #[false] := by have := read 0 1 (by omega); rw [sub 0 1 (by omega)] at this; exact this
  have r4 : Slice.readBits ⟨msg, A.size + 1, 0⟩ 4 = #[false, false, false, false] := by
    have := read 1 4 (by omega); rw [sub 1 4 (by omega)] at this; exact this
  have r5 : Slice.readBits ⟨msg, A.size + 5, 0⟩ 4 = #[false, false, false, false] := by
    have := read 5 4 (by omega); rw [sub 5 4 (by omega)] at this; exact this
  have ri : Slice.readBits ⟨msg, A.size + 105, 0⟩ 1 = #[false] := by rw [read 105 1 (by omega)]; exact hi
  simp only [parseRelaxedMsg, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  obtain ⟨_, _, ⟨info, s1⟩, hinfo, hp⟩ := hp
  -- the header
  have hs1 : s1 = ⟨msg, A.size + 105, 0⟩ := by
    simp only [Reader.relaxedInfo, Reader.bind_eq_some, Reader.bool_eq_some] at hinfo
    obtain ⟨_, _, ⟨_, hx⟩, hinfo⟩ := hinfo
    cases hx
    have e0 : (Slice.ofCell msg).readBits 1 = #[false] := h0
    rw [e0] at hinfo
    simp only [show ((#[false] : BitString)[0]!) = false from rfl, Bool.not_false, if_true, Reader.bind_eq_some, Reader.bool_eq_some] at hinfo
    obtain ⟨ihr, _, ⟨_, hx1⟩, bounce, _, ⟨_, hx2⟩, bounced, _, ⟨_, hx3⟩, src, s4, hsrc, dest, s5, hdest, value, s6, hval,
      ef, s7, hef, ff, s8, hff, _, s9, h9, _, s10, h10, hinfo⟩ := hinfo
    cases hx1; cases hx2; cases hx3
    rw [Reader.pure_eq_some] at hinfo
    cases hinfo
    have es : s4 = ⟨msg, 6, 0⟩ := by
      have h2 : (⟨msg, 4, 0⟩ : Slice).readBits 2 = #[false, false] := hs
      have h1 : (⟨msg, 4, 0⟩ : Slice).readBits 1 = #[false] := by
        show msg.bits.extract 4 5 = _
        have := congrArg (fun a : BitString => a.extract 0 1) hs
        simpa [Array.extract_extract] using this
      change Reader.msgAddress ⟨msg, 4, 0⟩ = _ at hsrc
      simp only [Reader.msgAddress, Reader.bind_eq_some, Reader.peek_eq_some] at hsrc
      obtain ⟨_, _, hp1, hsrc⟩ := hsrc
      cases hp1
      rw [h1, if_neg (by simp)] at hsrc
      simp only [Reader.msgAddressExt, Reader.bind_eq_some, Reader.peek_eq_some, Reader.uint_eq_some] at hsrc
      obtain ⟨_, _, hp2, _, _, ⟨_, hx⟩, hsrc⟩ := hsrc
      cases hp2; cases hx
      rw [h2, if_pos (by decide), Reader.pure_eq_some] at hsrc
      cases hsrc
      rfl
    subst es
    have e5 : s5 = ⟨msg, endOf msg [.bits 6, .msgAddr] 0, 0⟩ := by
      obtain ⟨r, hr⟩ := hd
      obtain ⟨a1, _, _, a2⟩ := Reader.msgAddressInt_eq hdest
      rcases a2 0 with a2 | a2
      · have : endOf msg [.bits 6, .msgAddr] 0 = s5.bitPos := by
          show 0 + 6 + msgAddrSize msg (0 + 6) = _
          unfold msgAddrSize
          rw [show (0 + 6 : Nat) = 6 from rfl, a2, a1]
          simp only [Slice.advanceBits]
          omega
        rw [this, a1]; rfl
      · rw [hr] at a2; cases a2
    subst e5
    simp only [Reader.currencies, Reader.bind_eq_some, Reader.peek_eq_some] at hval
    obtain ⟨_, _, hp1, g, s6', hg, x, s6b, hx, hval⟩ := hval
    cases hp1
    rw [Reader.pure_eq_some] at hval
    cases hval
    have e6 : s6' = ⟨msg, A.size, 0⟩ := by
      have := Reader.grams_after hg
      simp only at this
      rw [this, ← hA']
      show Slice.mk _ (endOf msg [.bits 6, .msgAddr] 0 + 4 + bitsToNat _ * 8) 0 = ⟨_, endOf msg [.bits 6, .msgAddr] 0 + (4 + 8 * bitsToNat _), 0⟩
      congr 1
      rw [Nat.mul_comm 8, Nat.add_assoc]; rfl
    subst e6
    have e7 : s6 = ⟨msg, A.size + 1, 0⟩ := by
      simp only [Reader.hashmapE, Reader.maybe, Reader.bind_eq_some, Reader.bool_eq_some] at hx
      obtain ⟨_, _, ⟨_, hb1⟩, hx⟩ := hx
      cases hb1
      rw [r1] at hx
      simp only [show ((#[false] : BitString)[0]!) = false from rfl, Bool.false_eq_true, if_false, Reader.pure_eq_some] at hx
      cases hx; rfl
    subst e7
    have e8 := Reader.gramsC_after hef
    simp only [r4, show bitsToNat (#[false, false, false, false] : BitString) = 0 from by decide, Nat.zero_mul, Nat.add_zero, Nat.add_assoc,
      Nat.reduceAdd] at e8
    subst e8
    have e9 := Reader.gramsC_after hff
    simp only [r5, show bitsToNat (#[false, false, false, false] : BitString) = 0 from by decide, Nat.zero_mul, Nat.add_zero, Nat.add_assoc,
      Nat.reduceAdd] at e9
    subst e9
    rw [Reader.uint_eq_some] at h9 h10
    obtain ⟨_, h9⟩ := h9
    cases h9
    obtain ⟨_, h10⟩ := h10
    cases h10
    rfl
  subst hs1
  rw [hA']
  have f0 : ((#[false] : BitString)[0]!) = false := rfl
  cases info <;> simp only [Option.bind_eq_some_iff, ri, f0, Bool.not_false, if_true, Option.some.injEq, exists_eq_left'] at hp
  · obtain ⟨_, _, hp⟩ := hp; tail_cases hp
  · tail_cases hp

/-- **The body in a reference**: its first bit is one, and the message has it as its first reference. -/
theorem SentAs.said_ref (h : SentAs e mode msg o) (h0 : msg.bits.extract 0 1 = #[false]) (hs : msg.bits.extract 4 6 = #[false, false])
    (hd : ∃ r, Slice.skipMessageAddr ⟨msg, 6, 0⟩ 0 = .ok r) (hr : Engine.Rem msg [.bits 6, .msgAddr, .coins] (Y ++ T)) (hY : Y.size = 107)
    (hz : Y.extract 0 9 = #[false, false, false, false, false, false, false, false, false]) (hi : Y.extract 105 107 = #[false, true]) :
    content o = Slice.ofCell msg.refs[0]! := by
  have hb := SentAs.body_at h h0 hs hd hr hY hz (by
    have := congrArg (fun a : BitString => a.extract 0 1) hi
    simpa [Array.extract_extract] using this)
  obtain ⟨A, hA, hA'⟩ := hr
  unfold AtBit at hA'
  have h1 : Slice.readBits ⟨msg, endOf msg [.bits 6, .msgAddr, .coins] 0 + 106, 0⟩ 1 = #[true] := by
    rw [hA']
    have e : Slice.readBits ⟨msg, A.size + 106, 0⟩ 1 = Y.extract 106 107 := by
      show msg.bits.extract (A.size + 106) (A.size + 106 + 1) = _
      rw [hA]
      apply Array.ext
      · simp only [Array.size_extract, Array.size_append]; omega
      · intro i h1 h2
        simp only [Array.size_extract, Array.size_append] at h1 h2
        simp only [Array.getElem_extract, Array.getElem_append]
        rw [dif_neg (by omega), dif_pos (by omega)]
        congr 1; omega
    rw [e]
    have := congrArg (fun a : BitString => a.extract 1 2) hi
    simpa [Array.extract_extract] using this
  have hb : o.body = ⟨msg, endOf msg [.bits 6, .msgAddr, .coins] 0 + 106, 0⟩ := by
    rcases hb with hb | hb
    · exact hb
    · rw [hb, bodyInRef, h1]; rfl
  rw [content, hb, h1]; rfl

/-- **The body in the message itself**: its first bit is zero, and the body is what follows; or it was moved into a reference. -/
theorem SentAs.said_here (h : SentAs e mode msg o) (h0 : msg.bits.extract 0 1 = #[false]) (hs : msg.bits.extract 4 6 = #[false, false])
    (hd : ∃ r, Slice.skipMessageAddr ⟨msg, 6, 0⟩ 0 = .ok r) (hr : Engine.Rem msg [.bits 6, .msgAddr, .coins] (Y ++ T)) (hY : Y.size = 107)
    (hz : Y.extract 0 9 = #[false, false, false, false, false, false, false, false, false]) (hi : Y.extract 105 107 = #[false, false]) :
    let b : Slice := ⟨msg, endOf msg [.bits 6, .msgAddr, .coins] 0 + 107, 0⟩
    content o = b ∨ content o = Slice.ofCell b.toCellRemaining := by
  have hb := SentAs.body_at h h0 hs hd hr hY hz (by
    have := congrArg (fun a : BitString => a.extract 0 1) hi
    simpa [Array.extract_extract] using this)
  obtain ⟨A, hA, hA'⟩ := hr
  unfold AtBit at hA'
  have h1 : Slice.readBits ⟨msg, endOf msg [.bits 6, .msgAddr, .coins] 0 + 106, 0⟩ 1 = #[false] := by
    rw [hA']
    have e : Slice.readBits ⟨msg, A.size + 106, 0⟩ 1 = Y.extract 106 107 := by
      show msg.bits.extract (A.size + 106) (A.size + 106 + 1) = _
      rw [hA]
      apply Array.ext
      · simp only [Array.size_extract, Array.size_append]; omega
      · intro i h1 h2
        simp only [Array.size_extract, Array.size_append] at h1 h2
        simp only [Array.getElem_extract, Array.getElem_append]
        rw [dif_neg (by omega), dif_pos (by omega)]
        congr 1; omega
    rw [e]
    have := congrArg (fun a : BitString => a.extract 1 2) hi
    simpa [Array.extract_extract] using this
  have f1 : ¬(#[false] : BitString) = #[true] := by decide
  have f2 : ((#[false] : BitString)[0]!) = false := rfl
  rcases hb with hb | hb
  · left
    rw [content, hb, h1, if_neg f1]; rfl
  · right
    rw [content, hb, bodyInRef, h1, f2]
    rfl

end TvmLean.Books
