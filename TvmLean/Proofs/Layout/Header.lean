import TvmLean.Proofs.Tx.Env
import TvmLean.Proofs.Layout.MsgAddr

/-!
# The layout of a message with an internal header

`IntHeader msg info` (TvmLean/Proofs/Tx/Env.lean) says that the transaction reads the header `info` from the message
cell `msg`. Here the same as a layout (TvmLean/Proofs/Layout/Field.lean): the bits and the references of `msg`
are those of the fields of `info` in order, then anything (`IntHeader.layout`), so that a contract that parses
`in_msg_full` (FunC: the flags, the sender, then past the destination to `fwd_fee`) reads the fields of the
environment by the steps of the layouts (TvmLean/Proofs/Check/Layout.lean). An amount may have leading zero bytes, as
the transaction accepts: its length is a variable. Whether `LDMSGADDR` reads the two addresses depends on the global
version (an anycast from version 10, `addr_var`): it reads them in full (`MsgAddrOk`) or fails with cell_und.
-/

namespace TvmLean.Layout

open TvmLean.Tx

/-- The four flags of an internal header as the number `load_uint(4)` gives. -/
def msgFlags (ihrDisabled bounce bounced : Bool) : Nat :=
  (if ihrDisabled then 4 else 0) + (if bounce then 2 else 0) + (if bounced then 1 else 0)

theorem msgFlags_lt (a b c : Bool) : msgFlags a b c < 2 ^ 4 := by cases a <;> cases b <;> cases c <;> decide

theorem natToBits_msgFlags (a b c : Bool) : natToBits (msgFlags a b c) 4 = #[false, a, b, c] := by
  cases a <;> cases b <;> cases c <;> rfl

theorem msgFlags_mod (a b c : Bool) : msgFlags a b c % 16 = msgFlags a b c := Nat.mod_eq_of_lt (msgFlags_lt a b c)

/-- `flags & 1`: the message is a bounced one. -/
theorem land_msgFlags (a b c : Bool) :
    (BitVec.ofInt 257 ((msgFlags a b c : Nat) : Int) &&& BitVec.ofInt 257 1).toInt = if c then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> rfl

/-- `flags % 2`, the same. -/
theorem msgFlags_mod_two (a b c : Bool) : msgFlags a b c % 2 = if c then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The bit of an optional reference. -/
theorem enc_dict (r : Option Cell) : (Field.dict r).enc = #[r.isSome] := by cases r <;> rfl

/-- What is left of a slice: its bits and its references. -/
def bitsLeft (s : Slice) : BitString := s.cell.bits.extract s.bitPos s.cell.bits.size
@[inherit_doc bitsLeft] def refsLeft (s : Slice) : Array Cell := s.cell.refs.extract s.refPos s.cell.refs.size

/-- From the slice `s` the bits `b` and the references `r` are read, `s'` is left. -/
structure Reads (s s' : Slice) (b : BitString) (r : Array Cell) : Prop where
  bits : bitsLeft s = b ++ bitsLeft s'
  refs : refsLeft s = r ++ refsLeft s'
  cell : s'.cell = s.cell
  pos : s'.bitPos = s.bitPos + b.size

theorem Reads.trans {s s1 s2 : Slice} {b b' : BitString} {r r' : Array Cell} (h : Reads s s1 b r)
    (h' : Reads s1 s2 b' r') : Reads s s2 (b ++ b') (r ++ r') where
  bits := by rw [h.bits, h'.bits, Array.append_assoc]
  refs := by rw [h.refs, h'.refs, Array.append_assoc]
  cell := h'.cell.trans h.cell
  pos := by rw [h'.pos, h.pos, Array.size_append, Nat.add_assoc]

theorem Reads.ofBits {s : Slice} {n : Nat} (h : s.haveBits n = true) : Reads s (s.advanceBits n) (s.readBits n) #[] where
  bits := by
    rw [haveBits_iff] at h
    show s.cell.bits.extract s.bitPos s.cell.bits.size = s.cell.bits.extract s.bitPos (s.bitPos + n) ++
      s.cell.bits.extract (s.bitPos + n) s.cell.bits.size
    rw [Array.extract_append_extract, Nat.min_eq_left (Nat.le_add_right _ _), Nat.max_eq_right h]
  refs := (Array.empty_append).symm
  cell := rfl
  pos := by rw [readBits_size h]; rfl

theorem Reads.uint {n : Nat} {s : Slice} {x : Nat × Slice} (h : Reader.uint n s = some x) :
    Reads s x.2 (natToBits x.1 n) #[] ∧ x.1 < 2 ^ n := by
  obtain ⟨hb, rfl⟩ := Reader.uint_eq_some.1 h
  have hs := readBits_size hb
  refine ⟨?_, bitsToNat_lt_of_size hs⟩
  show Reads s (s.advanceBits n) (natToBits (bitsToNat (s.readBits n)) n) #[]
  rw [natToBits_bitsToNat_of_size hs]
  exact Reads.ofBits hb

/-- `VarUInteger 16`: the bytes counted in 4 bits, then the number, of at most 15 bytes. -/
theorem Reads.lessThan16 {s : Slice} {x : Nat × Slice} (h : Reader.lessThan 16 s = some x) :
    Reads s x.2 (natToBits x.1 4) #[] ∧ x.1 < 16 := by
  simp only [Reader.lessThan, Reader.bind_eq_some] at h
  obtain ⟨v, s1, hv, h⟩ := h
  have hl : (16 - 1).log2.succ = 4 := by decide
  rw [hl] at hv
  split at h
  · rename_i hlt
    cases Reader.pure_eq_some.1 h
    exact ⟨(Reads.uint hv).1, hlt⟩
  · cases h

theorem Reads.grams {s : Slice} {x : Nat × Slice} (h : Reader.grams s = some x) :
    ∃ len, len < 16 ∧ x.1 < 2 ^ (len * 8) ∧ Reads s x.2 (natToBits len 4 ++ natToBits x.1 (len * 8)) #[] := by
  simp only [Reader.grams, Reader.varUInt, Reader.bind_eq_some] at h
  obtain ⟨len, s1, hl, h⟩ := h
  rw [Nat.mul_comm] at h
  obtain ⟨h1, h2⟩ := Reads.lessThan16 hl
  obtain ⟨h3, h4⟩ := Reads.uint h
  exact ⟨len, h2, h4, h1.trans h3⟩

theorem Reads.gramsC {s : Slice} {x : (Nat × Bool) × Slice} (h : Reader.gramsC s = some x) :
    ∃ len, len < 16 ∧ x.1.1 < 2 ^ (len * 8) ∧ Reads s x.2 (natToBits len 4 ++ natToBits x.1.1 (len * 8)) #[] := by
  simp only [Reader.gramsC, Reader.bind_eq_some, Reader.pure_eq_some] at h
  obtain ⟨len, s1, hl, v, s2, h, rfl⟩ := h
  rw [Nat.mul_comm] at h
  obtain ⟨h1, h2⟩ := Reads.lessThan16 hl
  obtain ⟨h3, h4⟩ := Reads.uint h
  exact ⟨len, h2, h4, h1.trans h3⟩

theorem Reads.hashmapE {s : Slice} {x : Option Cell × Slice} (h : Reader.hashmapE s = some x) :
    Reads s x.2 (Field.dict x.1).enc (Field.dict x.1).refs := by
  simp only [Reader.hashmapE, Reader.maybe, Reader.bind_eq_some, Reader.bool_eq_some] at h
  obtain ⟨_, _, ⟨hb, hx⟩, h⟩ := h
  cases hx
  have h1 := Reads.ofBits hb
  have hsz := readBits_size hb
  have hbit : s.readBits 1 = #[(s.readBits 1)[0]!] := by
    match hs : s.readBits 1, hsz with
    | ⟨[a]⟩, _ => rfl
  split at h
  · rename_i hf
    simp only [Reader.bind_eq_some, Reader.pure_eq_some] at h
    obtain ⟨c, s2, hr, rfl⟩ := h
    simp only [Reader.ref] at hr
    split at hr
    · rename_i hr1
      cases hr
      rw [hbit, hf] at h1
      have hr1' : s.refPos + 1 ≤ s.cell.refs.size := by simpa [Slice.haveRefs, Slice.advanceBits] using hr1
      refine ⟨h1.bits, ?_, rfl, h1.pos⟩
      show s.cell.refs.extract s.refPos s.cell.refs.size = #[s.cell.refs[s.refPos]!] ++
        s.cell.refs.extract (s.refPos + 1) s.cell.refs.size
      have e : #[s.cell.refs[s.refPos]!] = s.cell.refs.extract s.refPos (s.refPos + 1) := by
        rw [getElem!_pos s.cell.refs s.refPos (by omega)]
        apply Array.ext
        · simp; omega
        · intro i h1 h2
          have : i = 0 := by simpa using h1
          subst this
          simp
      rw [e, Array.extract_append_extract, Nat.min_eq_left (Nat.le_add_right _ _), Nat.max_eq_right hr1']
    · cases hr
  · rename_i hf
    cases Reader.pure_eq_some.1 h
    rw [hbit, Bool.eq_false_iff.2 hf] at h1
    exact h1

theorem Reads.currencies {s : Slice} {x : Currencies × Slice} (h : Reader.currencies s = some x) :
    ∃ len, len < 16 ∧ x.1.grams < 2 ^ (len * 8) ∧
      Reads s x.2 (natToBits len 4 ++ natToBits x.1.grams (len * 8) ++ (Field.dict x.1.extra).enc)
        (Field.dict x.1.extra).refs := by
  simp only [Reader.currencies, Reader.bind_eq_some, Reader.peek_eq_some, Reader.pure_eq_some] at h
  obtain ⟨_, _, hp, g, s1, hg, r, s2, hr, rfl⟩ := h
  cases hp
  obtain ⟨len, h1, h2, h3⟩ := Reads.grams hg
  have h4 := h3.trans (Reads.hashmapE hr)
  rw [Array.empty_append] at h4
  exact ⟨len, h1, h2, h4⟩

/-- An address at the head of a slice: its bits, which `LDMSGADDR` reads in full at a global version, or it fails there with
cell_und. -/
theorem Reads.msgAddressInt {s : Slice} {x : BitString × Slice} (h : Reader.msgAddressInt s = some x) :
    Reads s x.2 x.1 #[] ∧
      ∀ gv, MsgAddrOk gv x.1 ∧ s.skipMessageAddr gv = .ok (s.advanceBits x.1.size) ∨ s.skipMessageAddr gv = .error .cellUnd := by
  obtain ⟨b, s'⟩ := x
  obtain ⟨rfl, hb, hh, hv⟩ := Reader.msgAddressInt_eq h
  have hr := Reads.ofBits hh
  rw [← hb] at hr
  refine ⟨hr, fun gv => (hv gv).imp (fun hok => ⟨?_, hok⟩) id⟩
  have hle : s.bitPos + b.size ≤ s.cell.bits.size := (haveBits_iff _ _).1 hh
  obtain ⟨c, p, r⟩ := s
  obtain ⟨n, ht, _, hloc⟩ := Local.msgAddr gv c p r _ (by simp only at hle; omega) hok
  have hn : n = b.size := by
    have := congrArg Slice.bitPos ht
    simp only [Slice.advanceBits] at this
    omega
  subst hn
  intro c' p' r' h1 h2
  refine hloc c' p' r' h2 (h1.trans hb)

/-- **The layout of a message with an internal header.** The flags, the sender, the destination, the value (its length in
bytes, the grams, the extra currencies), the extra flags (`ihr_fee`), `fwd_fee`, `created_lt`, `created_at`, then the
rest of the message; the two addresses read by `LDMSGADDR` in full, or cell_und. -/
theorem IntHeader.layout {msg : Cell} {info : IntMsgInfo} (h : IntHeader msg info) :
    ∃ (lv le lf : Nat) (rest : BitString) (restRefs : Array Cell),
      (lv < 16 ∧ info.value.grams < 2 ^ (lv * 8)) ∧ (le < 16 ∧ info.extraFlags < 2 ^ (le * 8)) ∧
      (lf < 16 ∧ info.fwdFee < 2 ^ (lf * 8)) ∧ info.createdLt < 2 ^ 64 ∧ info.createdAt < 2 ^ 32 ∧
      msg.bits = natToBits (msgFlags info.ihrDisabled info.bounce info.bounced) 4 ++ (info.src ++ (info.dest ++
        (natToBits lv 4 ++ (natToBits info.value.grams (lv * 8) ++ (#[info.value.extra.isSome] ++
        (natToBits le 4 ++ (natToBits info.extraFlags (le * 8) ++ (natToBits lf 4 ++ (natToBits info.fwdFee (lf * 8) ++
        (natToBits info.createdLt 64 ++ (natToBits info.createdAt 32 ++ rest))))))))))) ∧
      msg.refs = (Field.dict info.value.extra).refs ++ restRefs ∧
      (∀ gv, MsgAddrOk gv info.src ∧ Slice.skipMessageAddr ⟨msg, 4, 0⟩ gv = .ok ⟨msg, 4 + info.src.size, 0⟩ ∨
        Slice.skipMessageAddr ⟨msg, 4, 0⟩ gv = .error .cellUnd) ∧
      (∀ gv, MsgAddrOk gv info.dest ∧ Slice.skipMessageAddr ⟨msg, 4 + info.src.size, 0⟩ gv =
          .ok ⟨msg, 4 + info.src.size + info.dest.size, 0⟩ ∨
        Slice.skipMessageAddr ⟨msg, 4 + info.src.size, 0⟩ gv = .error .cellUnd) := by
  have hflags := (IntHeader.read h).1
  obtain ⟨rest, h⟩ := h
  simp only [Reader.intMsgInfo, Reader.bind_eq_some, Reader.bool_eq_some] at h
  obtain ⟨_, _, ⟨h1, hx⟩, h⟩ := h
  cases hx
  split at h
  · simp only [Reader.bind_eq_some, Reader.fail_eq_some] at h
    simp at h
  simp only [Reader.bind_eq_some, Reader.bool_eq_some, Reader.pure_eq_some] at h
  obtain ⟨_, _, hu, _, _, ⟨h2, hx2⟩, _, _, ⟨h3, hx3⟩, _, _, ⟨h4, hx4⟩, src, s1, hs, dest, s2, hd, v, s3, hv, ⟨ef, ec⟩, s4, he,
    fwd, s5, hf, clt, s6, hlt, cat, s7, hat, hinfo⟩ := h
  cases hu; cases hx2; cases hx3; cases hx4
  cases hinfo
  simp only [haveBits_advance, advanceBits_advanceBits] at h2 h3 h4 hs hflags ⊢
  have r0 : Reads (Slice.ofCell msg) ⟨msg, 4, 0⟩ (msg.bits.extract 0 4) #[] := by
    have := Reads.ofBits h4
    exact this
  rw [hflags] at r0
  obtain ⟨r1, a1⟩ := Reads.msgAddressInt hs
  obtain ⟨r2, a2⟩ := Reads.msgAddressInt hd
  obtain ⟨lv, l1, l2, r3⟩ := Reads.currencies hv
  obtain ⟨le, l3, l4, r4⟩ := Reads.gramsC he
  obtain ⟨lf, l5, l6, r5⟩ := Reads.grams hf
  obtain ⟨r6, l7⟩ := Reads.uint hlt
  obtain ⟨r7, l8⟩ := Reads.uint hat
  have r := r0.trans (r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans r7))))))
  have hs1 : s1 = ⟨msg, 4 + src.size, 0⟩ := by
    obtain ⟨e, _⟩ := Reader.msgAddressInt_eq hs
    exact e
  refine ⟨lv, le, lf, bitsLeft rest, refsLeft rest, ⟨l1, l2⟩, ⟨l3, l4⟩, ⟨l5, l6⟩, l7, l8, ?_, ?_, a1, by subst hs1; exact a2⟩
  · have hb := r.bits
    rw [enc_dict] at hb
    have e : bitsLeft (Slice.ofCell msg) = msg.bits := by simp [bitsLeft, Slice.ofCell]
    rw [e] at hb
    rw [natToBits_msgFlags]
    simpa only [Array.append_assoc] using hb
  · have hb := r.refs
    have e : refsLeft (Slice.ofCell msg) = msg.refs := by simp [refsLeft, Slice.ofCell]
    rw [e] at hb
    simpa only [Array.empty_append, Array.append_empty] using hb

end TvmLean.Layout
