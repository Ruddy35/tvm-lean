import TvmLean.Proofs.Tx.ActionOut
import TvmLean.Proofs.Tx.Acts

/-!
# Reading what an action list sends

`Sent e c5 o` (TvmLean/Proofs/Tx/OutMsg.lean) of an action list a run knows: its actions one by one (`Sent.cases_*`,
`not_sent_empty`), and of a message whose bits the run knows, what `SentAs` says of `o` in terms of these bits
(`SentAs.read`): an internal message with `addr_none$00` as its source and a standard address as its destination, as
contracts write it, is sent to that address, with that `bounce` flag, and its value is the amount after the address
(less the fees, or as the mode says: `ValueAs`), read as its length in bytes and its bytes.
-/

namespace TvmLean.Tx

open TvmLean.Proofs.TxTac

/-! ## The actions -/

/-- An action of a list is its first one or one of the rest. -/
theorem ActionIn.cases {x prev : Cell} {a : OutAction} (h : ActionIn x a) (href : x.refs[0]! = prev) :
    parseOutAction x = some a ∨ ActionIn prev a := by
  obtain ⟨i, hi, hp⟩ := h
  cases i with
  | zero => exact Or.inl hp
  | succ k =>
    rw [actionNode_succ_of_ref0 x prev href] at hp
    refine Or.inr ⟨k, fun j hj => ?_, hp⟩
    have := hi (j + 1) (by omega)
    rwa [actionNode_succ_of_ref0 x prev href] at this

/-- A message of a list is that of its first action, after the rest, or one of the rest. -/
theorem SendsAfter.cases {x prev : Cell} {mode : Nat} {msg before : Cell} (h : SendsAfter x mode msg before) (href : x.refs[0]! = prev) :
    (parseOutAction x = some (.sendMsg mode msg) ∧ before = prev) ∨ SendsAfter prev mode msg before := by
  obtain ⟨i, hi, hp, hb⟩ := h
  cases i with
  | zero => exact Or.inl ⟨hp, hb.symm.trans href⟩
  | succ k =>
    rw [actionNode_succ_of_ref0 x prev href] at hp hb
    refine Or.inr ⟨k, fun j hj => ?_, hp, hb⟩
    have := hi (j + 1) (by omega)
    rwa [actionNode_succ_of_ref0 x prev href] at this

/-- The empty list sends nothing. -/
theorem not_sent_empty {e : Env} {o : OutMsg} : ¬Sent e Cell.empty o := by
  rintro ⟨_, _, _, ⟨i, hi, _⟩, _⟩
  exact hi 0 (Nat.zero_le _) ⟨rfl, rfl⟩

theorem read_sendMsg (m : Nat) (prev msg : Cell) :
    (do return (← Reader.uint 8, ← Reader.ref) : Reader (Nat × Cell))
      ⟨TvmLean.OutAction.sendMsg m prev msg, 32, 1⟩ =
      some ((m % 256, msg), ⟨TvmLean.OutAction.sendMsg m prev msg, 40, 2⟩) := by
  have hm : (TvmLean.OutAction.sendMsg m prev msg).bits.extract 32 (32 + 8) = natToBits m 8 := by
    show (natToBits 0x0ec3c86d 32 ++ natToBits m 8).extract 32 (32 + 8) = _
    rw [Array.extract_append, Array.extract_eq_empty_of_le (by simp), Array.empty_append]
    simp
  have hs : (TvmLean.OutAction.sendMsg m prev msg).bits.size = 40 := by
    show (natToBits 0x0ec3c86d 32 ++ natToBits m 8).size = 40
    simp
  rw [Reader.bind_eq_some]
  refine ⟨m % 256, ⟨TvmLean.OutAction.sendMsg m prev msg, 40, 1⟩, ?_, ?_⟩
  · rw [Reader.uint_eq_some]
    refine ⟨by rw [haveBits_iff]; show 32 + 8 ≤ _; rw [hs]; decide, ?_⟩
    show _ = (bitsToNat ((TvmLean.OutAction.sendMsg m prev msg).bits.extract 32 (32 + 8)), _)
    rw [hm, bitsToNat_natToBits]
    rfl
  · rfl

theorem parseOutAction_sendMsg_eq {m : Nat} {prev msg : Cell} {a : OutAction}
    (h : parseOutAction (TvmLean.OutAction.sendMsg m prev msg) = some a) : a = .sendMsg (m % 256) msg := by
  unfold parseOutAction at h
  simp only [Slice.ofCell] at h
  simp only [uint32_sendMsg] at h
  have e : (247711853 == 247711853) = true := rfl
  simp only [Option.bind_eq_bind, Option.bind_some, e, if_true, read_sendMsg] at h
  repeat' split at h
  all_goals simp [Option.bind_eq_some_iff] at h
  all_goals first | exact h.2.symm | exact h.symm

/-- A list with a `SENDRAWMSG` action added sends the message of that action, with what the reserves of the list leave, or one of the list. -/
theorem Sent.cases_within {e : Env} {m : Nat} {prev msg : Cell} {o : OutMsg}
    (h : Sent e (TvmLean.OutAction.sendMsg m prev msg) o) : (SentAs e (m % 256) msg o ∧ Within e prev o.value.grams) ∨ Sent e prev o := by
  obtain ⟨mode, msg', _, hin, hs, hw⟩ := h
  rcases hin.cases rfl with ⟨h, rfl⟩ | h
  · cases parseOutAction_sendMsg_eq h
    exact Or.inl ⟨hs, hw⟩
  · exact Or.inr ⟨mode, msg', _, h, hs, hw⟩

/-- A list with a `SENDRAWMSG` action added sends the message of that action, or one of the list. -/
theorem Sent.cases_send {e : Env} {m : Nat} {prev msg : Cell} {o : OutMsg}
    (h : Sent e (TvmLean.OutAction.sendMsg m prev msg) o) : SentAs e (m % 256) msg o ∨ Sent e prev o :=
  h.cases_within.imp And.left id

/-- A list with another action added sends what the list sends. -/
theorem Sent.cases_other {e : Env} {x prev : Cell} {o : OutMsg} (h : Sent e x o) (href : x.refs[0]! = prev)
    (hx : ∀ mode msg, parseOutAction x ≠ some (.sendMsg mode msg)) : Sent e prev o := by
  obtain ⟨mode, msg', _, hin, hs⟩ := h
  rcases hin.cases href with ⟨h, _⟩ | h
  · exact absurd h (hx _ _)
  · exact ⟨mode, msg', _, h, hs⟩

theorem parseOutAction_reserve_send (m x : Nat) (prev : Cell) (mode : Nat) (msg : Cell) :
    parseOutAction (TvmLean.OutAction.reserve m x prev) ≠ some (.sendMsg mode msg) := by
  intro h
  unfold parseOutAction at h
  simp only [Slice.ofCell] at h
  simp only [uint32_reserve] at h
  simp [TvmLean.OutAction.reserve, Cell.mkOrdinary, Slice.haveRefs, Option.bind_eq_some_iff] at h

theorem Sent.cases_reserve {e : Env} {m x : Nat} {prev : Cell} {o : OutMsg}
    (h : Sent e (TvmLean.OutAction.reserve m x prev) o) : Sent e prev o :=
  h.cases_other rfl fun _ _ => parseOutAction_reserve_send m x prev _ _

theorem Sent.cases_setCode {e : Env} {code prev : Cell} {o : OutMsg}
    (h : Sent e (TvmLean.OutAction.setCode prev code) o) : Sent e prev o :=
  h.cases_other rfl fun mode msg h => by rw [parseOutAction_setCode] at h; cases h

theorem Sent.cases_reserveExtra {e : Env} {m x : Nat} {prev extra : Cell} {o : OutMsg}
    (h : Sent e (TvmLean.OutAction.reserveExtra m x prev extra) o) : Sent e prev o :=
  h.cases_other rfl fun mode msg h => by
    unfold parseOutAction at h
    simp only [Slice.ofCell] at h
    simp only [uint32_reserveExtra] at h
    simp [TvmLean.OutAction.reserveExtra, Cell.mkOrdinary, Slice.haveRefs, Option.bind_eq_some_iff] at h

/-! ## The header of a message whose bits are known -/

theorem Reader.grams_eq {s : Slice} {x : Nat × Slice} (h : Reader.grams s = some x) :
    x.1 = bitsToNat ((s.advanceBits 4).readBits (8 * bitsToNat (s.readBits 4))) := by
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
  · rw [Reader.fail_eq_some] at hl; exact hl.elim

/-- A standard address without anycast is written as it is. -/
theorem destAs_std {mine dest : BitString} (h : dest.extract 0 3 = #[true, false, false]) (hs : dest.size = 267) :
    destAs mine dest = dest := by
  have h0 : dest[0]! = true := by
    have := congrArg (fun a : BitString => a[0]!) h
    simpa [Array.getElem?_extract, hs] using this
  unfold destAs
  rw [if_neg (by simp [h0])]
  split
  · rfl
  · rename_i tag anycast wc len addr r hr
    simp only [Reader.destParts, Reader.bind_eq_some, Reader.uint_eq_some] at hr
    obtain ⟨_, _, ⟨_, h2⟩, any', s3, hany, hr⟩ := hr
    cases h2
    have ht : bitsToNat ((Slice.ofCell (Cell.mkOrdinary dest)).readBits 2) = 2 := by
      have : (Slice.ofCell (Cell.mkOrdinary dest)).readBits 2 = #[true, false] := by
        show dest.extract 0 (0 + 2) = _
        have := congrArg (fun a : BitString => a.extract 0 2) h
        simpa [Array.extract_extract] using this
      rw [this]; decide
    have ha : any' = none := by
      simp only [Reader.maybe, Reader.bind_eq_some, Reader.bool_eq_some] at hany
      obtain ⟨_, _, ⟨_, hb1⟩, hany⟩ := hany
      cases hb1
      have : ((Slice.ofCell (Cell.mkOrdinary dest)).advanceBits 2).readBits 1 = #[false] := by
        show dest.extract 2 (2 + 1) = _
        have := congrArg (fun a : BitString => a.extract 2 3) h
        simpa [Array.extract_extract] using this
      rw [this] at hany
      simp only [show ((#[false] : BitString)[0]!) = false from rfl, Bool.false_eq_true, if_false,
        Reader.pure_eq_some] at hany
      cases hany; rfl
    subst ha
    rw [ht] at hr
    simp only [beq_self_eq_true, if_true, Reader.bind_eq_some, Reader.pure_eq_some] at hr
    obtain ⟨_, _, _, _, _, _, hr⟩ := hr
    cases hr
    simp [destWritten, otherAnycast]

theorem msgAddressInt_std {c : Cell} {p r : Nat} {x : BitString × Slice} (h : Reader.msgAddressInt ⟨c, p, r⟩ = some x)
    (ht : c.bits.extract p (p + 3) = #[true, false, false]) :
    x = (c.bits.extract p (p + 267), ⟨c, p + 267, r⟩) := by
  simp only [Reader.msgAddressInt, Reader.bind_eq_some, Reader.peek_eq_some, Reader.uint_eq_some] at h
  obtain ⟨_, _, hp, _, _, ⟨_, h2⟩, h⟩ := h
  cases hp; cases h2
  have ht2 : bitsToNat ((⟨c, p, r⟩ : Slice).readBits 2) = 2 := by
    have : (⟨c, p, r⟩ : Slice).readBits 2 = #[true, false] := by
      show c.bits.extract p (p + 2) = _
      have := congrArg (fun a : BitString => a.extract 0 2) ht
      simpa [Array.extract_extract, Nat.add_assoc] using this
    rw [this]; decide
  rw [ht2] at h
  rw [if_neg (by decide)] at h
  simp only [Reader.bind_eq_some, Reader.pure_eq_some] at h
  obtain ⟨_, _, hu, pfx, s3, hm, h⟩ := h
  cases hu
  simp only [Reader.maybe, Reader.bind_eq_some, Reader.bool_eq_some] at hm
  obtain ⟨_, _, ⟨_, hb1⟩, hm⟩ := hm
  cases hb1
  have hz : ((⟨c, p, r⟩ : Slice).advanceBits 2).readBits 1 = #[false] := by
    show c.bits.extract (p + 2) (p + 2 + 1) = _
    have := congrArg (fun a : BitString => a.extract 2 3) ht
    simpa [Array.extract_extract, Nat.add_assoc] using this
  rw [hz] at hm
  simp only [show ((#[false] : BitString)[0]!) = false from rfl, Bool.false_eq_true, if_false,
    Reader.pure_eq_some] at hm
  cases hm
  simp only [beq_self_eq_true, if_true, Reader.bind_eq_some, Reader.bits_eq_some, Reader.pure_eq_some, Option.map_none,
    Option.getD_none] at h
  obtain ⟨_, _, ⟨_, hx⟩, h⟩ := h
  cases hx
  rw [h]
  rfl

theorem parseRelaxedMsg_info (c : Cell) (n : Nat) :
    OKo (fun m => ∃ s, Reader.relaxedInfo (Slice.ofCell c) = some (m.info, s)) (parseRelaxedMsg c n) := by
  unfold parseRelaxedMsg
  tx_vcg
  all_goals exact ⟨_, by assumption⟩

/-- **What `SentAs` says of a message a contract writes**: an internal header, `addr_none$00` as its source, a standard
address as its destination. -/
theorem SentAs.read {e : Env} {mode : Nat} {msg : Cell} {o : OutMsg} (h : SentAs e mode msg o)
    (h0 : msg.bits.extract 0 1 = #[false]) (hs : msg.bits.extract 4 6 = #[false, false])
    (hd : msg.bits.extract 6 9 = #[true, false, false]) :
    o.external = false ∧ o.bounce = (msg.bits.extract 2 3)[0]! ∧ o.dest = msg.bits.extract 6 273 ∧
      ∃ (len : Nat) (v : Currencies), len = bitsToNat (msg.bits.extract 273 277) ∧
        v.grams = bitsToNat (msg.bits.extract 277 (277 + 8 * len)) ∧ ValueAs e mode v o.value := by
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
  -- the source: nothing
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
  have ed := msgAddressInt_std hdest hd
  cases ed
  obtain ⟨h1, h2, h3, h4⟩ := hh
  -- the amount
  have hsz : msg.bits.size ≥ 273 := by
    have h1 := (Reader.msgAddressInt_eq hdest).1
    have h2 := (Reader.msgAddressInt_eq hdest).2.2.1
    have h3 := congrArg Slice.bitPos h1
    rw [haveBits_iff] at h2
    simp only [Slice.advanceBits] at h2 h3
    omega
  refine ⟨h1, h2, ?_, _, value, rfl, ?_, h4⟩
  · rw [h3]
    refine destAs_std ?_ (by simp; omega)
    rw [Array.extract_extract]
    exact hd
  · simp only [Reader.currencies, Reader.bind_eq_some, Reader.peek_eq_some] at hval
    obtain ⟨_, _, hp1, g, s7, hg, _, _, _, hval⟩ := hval
    cases hp1
    rw [Reader.pure_eq_some] at hval
    cases hval
    exact Reader.grams_eq hg

end TvmLean.Tx
