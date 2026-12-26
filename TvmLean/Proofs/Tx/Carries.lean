import TvmLean.Proofs.Tx.ActsBy
import TvmLean.Proofs.Tx.OneSend

/-!
# What a message sent carries

`Carries e mode msg` (TvmLean/Proofs/Tx/ActsBy.lean) by the amount written in the message (`SentAs.amount`): with the mode 64 none, else no more than came.
`Answers e mode msg` by the destination written in it (`SentAs.dest_eq`): the address the message at hand came from.
-/

namespace TvmLean.Tx

open TvmLean TvmLean.Proofs.TxTac

/-- The header of a message a contract writes with `addr_none$00` as its source: the destination and the value as they are read from the message, and what the message
sent has of them. -/
theorem SentAs.header {e : Env} {mode : Nat} {msg : Cell} {o : OutMsg} (h : SentAs e mode msg o)
    (h0 : msg.bits.extract 0 1 = #[false]) (hs : msg.bits.extract 4 6 = #[false, false]) :
    ∃ dest s5 value s6, Reader.msgAddressInt ⟨msg, 6, 0⟩ = some (dest, s5) ∧ Reader.currencies s5 = some (value, s6) ∧
      o.external = false ∧ o.dest = destAs e.addr dest ∧ ValueAs e mode value o.value := by
  obtain ⟨m, hp, hh, -, -, -, -⟩ := h
  obtain ⟨s1, hi⟩ := OKo_of (parseRelaxedMsg_info msg _) hp
  revert hh
  generalize m.info = info at hi
  intro hh
  simp only [Reader.relaxedInfo, Reader.bind_eq_some, Reader.bool_eq_some] at hi
  obtain ⟨_, _, ⟨_, hx⟩, hi⟩ := hi
  cases hx
  have e0 : (Slice.ofCell msg).readBits 1 = #[false] := h0
  rw [e0] at hi
  simp only [show ((#[false] : BitString)[0]!) = false from rfl, Bool.not_false, if_true, Reader.bind_eq_some,
    Reader.bool_eq_some] at hi
  obtain ⟨ihr, _, ⟨_, hx1⟩, bounce, _, ⟨_, hx2⟩, bounced, _, ⟨_, hx3⟩, src, s4, hsrc, dest, s5, hdest, value, s6, hval,
    _, _, _, _, _, _, _, _, _, _, _, _, hi⟩ := hi
  cases hx1; cases hx2; cases hx3
  rw [Reader.pure_eq_some] at hi
  cases hi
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
  obtain ⟨h1, h2, h3, h4⟩ := hh
  exact ⟨dest, s5, value, s6, hdest, hval, h1, h3, h4⟩

/-- **The amount of a message a contract writes**: an internal header with `addr_none$00` as its source, then the destination, then the amount. -/
theorem SentAs.amount {e : Env} {mode : Nat} {msg : Cell} {o : OutMsg} (h : SentAs e mode msg o)
    (h0 : msg.bits.extract 0 1 = #[false]) (hs : msg.bits.extract 4 6 = #[false, false])
    (hd : ∃ r, Slice.skipMessageAddr ⟨msg, 6, 0⟩ 0 = .ok r) :
    ∃ v : Currencies, v.grams = (Place.mk [.bits 6, .msgAddr] .coins).amount msg ∧ ValueAs e mode v o.value := by
  obtain ⟨dest, s5, value, s6, hdest, hval, -, -, h4⟩ := h.header h0 hs
  refine ⟨value, ?_, h4⟩
  -- the destination, as the VM measures it
  obtain ⟨r, hr⟩ := hd
  have hz : endOf msg [.bits 6, .msgAddr] 0 = s5.bitPos ∧ s5.cell = msg := by
    obtain ⟨a1, _, _, a2⟩ := Reader.msgAddressInt_eq hdest
    rcases a2 0 with a2 | a2
    · refine ⟨?_, by rw [a1]; rfl⟩
      show 0 + 6 + msgAddrSize msg (0 + 6) = _
      unfold msgAddrSize
      rw [show (0 + 6 : Nat) = 6 from rfl, a2, a1]
      simp only [Slice.advanceBits]
      omega
    · rw [hr] at a2; cases a2
  simp only [Reader.currencies, Reader.bind_eq_some, Reader.peek_eq_some] at hval
  obtain ⟨_, _, hp1, g, s7, hg, _, _, _, hval⟩ := hval
  cases hp1
  rw [Reader.pure_eq_some] at hval
  cases hval
  have := Reader.grams_eq hg
  simp only at this ⊢
  rw [this]
  unfold Place.amount
  simp only [hz.1]
  obtain ⟨c, p, q⟩ := s5
  obtain ⟨_, hc⟩ := hz
  simp only at hc
  subst hc
  rfl

/-- **The destination of a message a contract writes**: the address after the empty source. -/
theorem SentAs.dest_eq {e : Env} {mode : Nat} {msg : Cell} {o : OutMsg} (h : SentAs e mode msg o)
    (h0 : msg.bits.extract 0 1 = #[false]) (hs : msg.bits.extract 4 6 = #[false, false])
    (hd : ∃ r, Slice.skipMessageAddr ⟨msg, 6, 0⟩ 0 = .ok r) :
    o.external = false ∧ o.dest = destAs e.addr ((Place.mk [.bits 6] .msgAddr).get msg) := by
  obtain ⟨dest, s5, value, s6, hdest, -, h1, h3, -⟩ := h.header h0 hs
  refine ⟨h1, ?_⟩
  obtain ⟨r, hr⟩ := hd
  obtain ⟨a1, a0, _, a2⟩ := Reader.msgAddressInt_eq hdest
  have hz : msgAddrSize msg 6 = dest.size := by
    rcases a2 0 with a2 | a2
    · unfold msgAddrSize
      rw [a2, a1]
      simp only [Slice.advanceBits]
      omega
    · rw [hr] at a2; cases a2
  rw [h3]
  congr 1
  show dest = msg.bits.extract (0 + 6) (0 + 6 + msgAddrSize msg (0 + 6))
  rw [show (0 + 6 : Nat) = 6 from rfl, hz]
  exact a0

/-- A message written to the address the message at hand came from is an answer. -/
theorem answers_of {e : Env} {mode : Nat} {msg : Cell} (h0 : msg.bits.extract 0 1 = #[false]) (hs : msg.bits.extract 4 6 = #[false, false])
    (hd : ∃ r, Slice.skipMessageAddr ⟨msg, 6, 0⟩ 0 = .ok r) (hk : e.kind = .internal) (ha : (Place.mk [.bits 6] .msgAddr).get msg = e.sender) :
    Answers e mode msg := ⟨hk, fun _ ho => by have := ho.dest_eq h0 hs hd; rwa [ha] at this⟩

/-- With an amount `v` written in it. -/
theorem carries_of {e : Env} {mode : Nat} {msg : Cell} (h0 : msg.bits.extract 0 1 = #[false]) (hs : msg.bits.extract 4 6 = #[false, false])
    (hd : ∃ r, Slice.skipMessageAddr ⟨msg, 6, 0⟩ 0 = .ok r)
    (hm : mode &&& 0x80 = 0 ∧ ((Place.mk [.bits 6, .msgAddr] .coins).amount msg = 0 ∨
      mode &&& 0xc0 = 0 ∧ (Place.mk [.bits 6, .msgAddr] .coins).amount msg ≤ e.value)) : Carries e mode msg := by
  intro o ho
  obtain ⟨v, hv, h1, h2, _⟩ := ho.amount h0 hs hd
  obtain ⟨hm, h | ⟨hm', h⟩⟩ := hm
  · have := h2 hm; omega
  · have := (h1 hm').1; omega

end TvmLean.Tx
