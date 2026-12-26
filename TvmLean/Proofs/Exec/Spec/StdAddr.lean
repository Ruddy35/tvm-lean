import TvmLean.Proofs.Exec.Spec.Cell

/-!
# Specifications: standard addresses loaded and stored

In the format of `Proofs/Exec/Spec/Cell.lean` (C++ `exec_load_std_message_addr`,
`exec_load_opt_std_message_addr`, `exec_store_std_address`, `exec_store_opt_std_address`,
tonops.cpp), the address checked as the model checks it (`Slice.skipStdMessageAddr`: `addr_std$10`
without anycast; `isValidStdMsgAddr`: exactly those 267 bits, no references). Both checks are stated
as conditions on the length and the first three bits (`skipStdMessageAddr_eq`, `isValidStdMsgAddr_eq`),
what a run can decide of the data an invariant describes and split on for a slice of the message,
not as the reads one after another in `Except`:

* `LDSTDADDR{Q}`: the 267 bits as a new slice, then the rest (then -1 if quiet); if the slice is
  shorter or does not begin with `100`, cell_und, or (quiet) the slice back and 0;
* `LDOPTSTDADDR{Q}`: `addr_none$00` read as `null`, else as `LDSTDADDR`; cell_und (quiet: the slice
  back and 0) if the slice has fewer than 2 bits;
* `STSTDADDR{Q}`: the address stored (then 0 if quiet); cell_ov, or (quiet) both back and -1, if it
  is not one or the builder has no room;
* `STOPTSTDADDR{Q}`: `null` stored as `00`, a slice as `STSTDADDR`.
-/

namespace TvmLean.Spec

private theorem size_readBits_of (s : Slice) (n : Nat) (h : s.haveBits n = true) : (s.readBits n).size = n := by
  simp only [Slice.haveBits, decide_eq_true_eq] at h
  simp only [Slice.readBits, Array.size_extract]
  omega

private theorem readBits_three (s : Slice) :
    s.readBits 3 = s.readBits 2 ++ (s.advanceBits 2).readBits 1 := by
  simp only [Slice.readBits, Slice.advanceBits]
  rw [Array.extract_append_extract]
  congr 1 <;> omega

private theorem two_zero : ∀ a b : Bool, (bitsToNat #[a, b] = 0) = (#[a, b] = #[false, false]) := by decide

private theorem three_bits : ∀ a b c : Bool, (bitsToNat #[a, b, c] = 4) = (#[a, b, c] = #[true, false, false]) := by decide

private theorem size_one (x : BitString) (h : x.size = 1) : ∃ a, x = #[a] := by
  obtain ⟨l⟩ := x
  match l, h with
  | [a], _ => exact ⟨a, rfl⟩

private theorem size_two (x : BitString) (h : x.size = 2) : ∃ a b, x = #[a, b] := by
  obtain ⟨l⟩ := x
  match l, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

private theorem size_three (x : BitString) (h : x.size = 3) : ∃ a b c, x = #[a, b, c] := by
  obtain ⟨l⟩ := x
  match l, h with
  | [a, b, c], _ => exact ⟨a, b, c, rfl⟩

/-- **`addr_std$10` without anycast at the start of a slice**: 267 bits, the first three `100`; the
rest after them, or cell_und. -/
theorem skipStdMessageAddr_eq (s : Slice) :
    s.skipStdMessageAddr =
      if s.haveBits 267 = true ∧ s.readBits 3 = #[true, false, false] then .ok (s.advanceBits 267)
      else .error .cellUnd := by
  by_cases h2 : s.haveBits 2 = true
  · obtain ⟨a, b, e2⟩ := size_two _ (size_readBits_of s 2 h2)
    by_cases h3 : s.haveBits 3 = true
    · have h1 : (s.advanceBits 2).haveBits 1 = true := by
        simp only [Slice.haveBits, Slice.advanceBits, decide_eq_true_eq] at h3 ⊢; omega
      obtain ⟨c, e1⟩ := size_one _ (size_readBits_of (s.advanceBits 2) 1 h1)
      have hs : (((s.advanceBits 2).advanceBits 1).haveBits (8 + 256) = true) = (s.haveBits 267 = true) := by
        simp only [Slice.haveBits, Slice.advanceBits, decide_eq_true_eq, Nat.add_assoc, Nat.reduceAdd]
      have ha : ((s.advanceBits 2).advanceBits 1).advanceBits (8 + 256) = s.advanceBits 267 := by
        simp only [Slice.advanceBits, Nat.add_assoc]
      rw [readBits_three s, e2, e1]
      cases a <;> cases b <;> cases c <;>
        simp [Slice.skipStdMessageAddr, Slice.takeBitsAsNatCellUnd, h2, h1, e2, e1, bind, Except.bind, pure,
          Except.pure, throw, throwThe, MonadExceptOf.throw, bitsToNat, hs, ha]
    · have h267 : ¬ s.haveBits 267 = true := by
        simp only [Slice.haveBits, decide_eq_true_eq] at h3 ⊢; omega
      have h1 : ¬ (s.advanceBits 2).haveBits 1 = true := by
        simp only [Slice.haveBits, Slice.advanceBits, decide_eq_true_eq] at h3 ⊢; omega
      cases a <;> cases b <;>
        simp [Slice.skipStdMessageAddr, Slice.takeBitsAsNatCellUnd, h2, h1, e2, bind, Except.bind, pure,
          Except.pure, throw, throwThe, MonadExceptOf.throw, bitsToNat, h267]
  · have h267 : ¬ s.haveBits 267 = true := by
      simp only [Slice.haveBits, decide_eq_true_eq] at h2 ⊢; omega
    simp [Slice.skipStdMessageAddr, Slice.takeBitsAsNatCellUnd, h2, h267, bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw]

/-- The address before the rest: its 267 bits, no reference. -/
theorem prefixCell_advance (s : Slice) (n : Nat) :
    Slice.prefixCell s (s.advanceBits n) = Cell.mkOrdinary (s.readBits n) #[] := by
  show Cell.mkOrdinary (s.cell.bits.extract s.bitPos (s.bitPos + n)) (s.cell.refs.extract s.refPos s.refPos) = _
  rw [Array.extract_eq_empty_of_le (Nat.min_le_left _ _)]
  rfl

/-- **A slice that is a standard address and nothing else** (`is_valid_std_msg_addr`): 267 bits, the
first three `100`, no reference. -/
theorem isValidStdMsgAddr_eq (s : Slice) :
    (isValidStdMsgAddr s = true) =
      (s.refsRemaining = 0 ∧ s.bitsRemaining = 267 ∧ s.readBits 3 = #[true, false, false]) := by
  by_cases hb : s.bitsRemaining = 267
  · have h3 : s.haveBits 3 = true := by
      simp only [Slice.haveBits, Slice.bitsRemaining, decide_eq_true_eq] at hb ⊢; omega
    obtain ⟨a, b, c, e⟩ := size_three _ (size_readBits_of s 3 h3)
    have := three_bits a b c
    simp [isValidStdMsgAddr, hb, e, this]
  · simp [isValidStdMsgAddr, hb]

/-- `isValidStdMsgAddr` of the slice of a whole cell of bits (`LDSTDADDR` leaves one). -/
theorem isValidStdMsgAddr_ofCell (b : BitString) :
    (isValidStdMsgAddr (Slice.ofCell (Cell.mkOrdinary b #[])) = true) =
      (b.size = 267 ∧ b.extract 0 3 = #[true, false, false]) := by
  rw [isValidStdMsgAddr_eq]
  simp [Slice.refsRemaining, Slice.bitsRemaining, Slice.readBits, Slice.ofCell, Cell.mkOrdinary]

/-- `LDSTDADDR` (`q` false), `LDSTDADDRQ` (`q` true) on the stack `s sl`. -/
@[vm_spec] theorem ldStdAddr (st : VmState) (s : Stack) (sl : Slice) (q : Bool) (hs : st.stack = s.push (.slice sl)) :
    ExceptT.run (execInstr (.tonEnvOp (.ldStdAddr q))) st =
      if sl.haveBits 267 = true ∧ sl.readBits 3 = #[true, false, false] then
        (.ok (), { st with stack :=
          let s1 := (s.push (.slice (Slice.ofCell (Cell.mkOrdinary (sl.readBits 267) #[])))).push
            (.slice (sl.advanceBits 267))
          if q then s1.push (.int (.num (-1))) else s1 })
      else if q then (.ok (), { st with stack := (s.push (.slice sl)).push (.int (.num 0)) })
      else (.error .cellUnd, { st with stack := s }) := by
  by_cases h : sl.haveBits 267 = true ∧ sl.readBits 3 = #[true, false, false]
  · have e : sl.skipStdMessageAddr = .ok (sl.advanceBits 267) := by rw [skipStdMessageAddr_eq, if_pos h]
    rw [if_pos h]
    cases q <;> vm_simp [hs, e, prefixCell_advance]
  · have e : sl.skipStdMessageAddr = .error .cellUnd := by rw [skipStdMessageAddr_eq, if_neg h]
    rw [if_neg h]
    cases q <;> vm_simp [hs, e]

/-- `LDOPTSTDADDR` (`q` false), `LDOPTSTDADDRQ` (`q` true) on the stack `s sl`. -/
@[vm_spec] theorem ldOptStdAddr (st : VmState) (s : Stack) (sl : Slice) (q : Bool) (hs : st.stack = s.push (.slice sl)) :
    ExceptT.run (execInstr (.tonEnvOp (.ldOptStdAddr q))) st =
      if sl.haveBits 2 = true ∧ sl.readBits 2 = #[false, false] then
        (.ok (), { st with stack :=
          let s1 := (s.push .null).push (.slice (sl.advanceBits 2))
          if q then s1.push (.int (.num (-1))) else s1 })
      else if sl.haveBits 267 = true ∧ sl.readBits 3 = #[true, false, false] then
        (.ok (), { st with stack :=
          let s1 := (s.push (.slice (Slice.ofCell (Cell.mkOrdinary (sl.readBits 267) #[])))).push
            (.slice (sl.advanceBits 267))
          if q then s1.push (.int (.num (-1))) else s1 })
      else if q then (.ok (), { st with stack := (s.push (.slice sl)).push (.int (.num 0)) })
      else (.error .cellUnd, { st with stack := s }) := by
  by_cases h1 : sl.haveBits 2 = true
  · have hz : (bitsToNat (sl.readBits 2) = 0) = (sl.readBits 2 = #[false, false]) := by
      obtain ⟨a, b, e⟩ := size_two _ (size_readBits_of sl 2 h1)
      rw [e]
      exact two_zero a b
    by_cases h2 : sl.readBits 2 = #[false, false]
    · have h2' : bitsToNat (sl.readBits 2) = 0 := by rw [hz]; exact h2
      rw [if_pos ⟨h1, h2⟩]
      cases q <;> vm_simp [hs, h1, h2']
    · have h2' : ¬ bitsToNat (sl.readBits 2) = 0 := by rw [hz]; exact h2
      rw [if_neg (fun h => h2 h.2)]
      by_cases h : sl.haveBits 267 = true ∧ sl.readBits 3 = #[true, false, false]
      · have e : sl.skipStdMessageAddr = .ok (sl.advanceBits 267) := by rw [skipStdMessageAddr_eq, if_pos h]
        rw [if_pos h]
        cases q <;> vm_simp [hs, h1, h2', e, prefixCell_advance]
      · have e : sl.skipStdMessageAddr = .error .cellUnd := by rw [skipStdMessageAddr_eq, if_neg h]
        rw [if_neg h]
        cases q <;> vm_simp [hs, h1, h2', e]
  · have h267 : ¬ (sl.haveBits 267 = true ∧ sl.readBits 3 = #[true, false, false]) := by
      rintro ⟨h, -⟩
      simp only [Slice.haveBits, decide_eq_true_eq] at h1 h
      omega
    rw [if_neg (fun h => h1 h.1), if_neg h267]
    cases q <;> vm_simp [hs, h1]

/-- `STSTDADDR` (`q` false), `STSTDADDRQ` (`q` true) on the stack `s sl b`. -/
@[vm_spec] theorem stStdAddr (st : VmState) (s : Stack) (sl : Slice) (b : Builder) (q : Bool)
    (hs : st.stack = (s.push (.slice sl)).push (.builder b)) :
    ExceptT.run (execInstr (.tonEnvOp (.stStdAddr q))) st =
      if isValidStdMsgAddr sl = true ∧ b.canExtendBy sl.toCellRemaining.bits.size sl.toCellRemaining.refs.size = true then
        let s1 := s.push (.builder { bits := b.bits ++ sl.toCellRemaining.bits, refs := b.refs ++ sl.toCellRemaining.refs })
        (.ok (), { st with stack := if q then s1.push (.int (.num 0)) else s1 })
      else if q then (.ok (), { st with stack := ((s.push (.slice sl)).push (.builder b)).push (.int (.num (-1))) })
      else (.error .cellOv, { st with stack := s }) := by
  cases h1 : isValidStdMsgAddr sl <;>
    cases h2 : b.canExtendBy sl.toCellRemaining.bits.size sl.toCellRemaining.refs.size <;>
    cases q <;> vm_simp [hs, h1, h2]

/-- `STOPTSTDADDR` (`q` false), `STOPTSTDADDRQ` (`q` true) of `null` on the stack `s null b`. -/
@[vm_spec] theorem stOptStdAddr_null (st : VmState) (s : Stack) (b : Builder) (q : Bool)
    (hs : st.stack = (s.push .null).push (.builder b)) :
    ExceptT.run (execInstr (.tonEnvOp (.stOptStdAddr q))) st =
      if b.canExtendBy 2 then
        let s1 := s.push (.builder (b.storeBits (Array.replicate 2 false)))
        (.ok (), { st with stack := if q then s1.push (.int (.num 0)) else s1 })
      else if q then (.ok (), { st with stack := ((s.push .null).push (.builder b)).push (.int (.num (-1))) })
      else (.error .cellOv, { st with stack := s }) := by
  cases h1 : b.canExtendBy 2 <;> cases q <;> vm_simp [hs, h1]

/-- `STOPTSTDADDR{Q}` of a slice on the stack `s sl b`: as `STSTDADDR{Q}`. -/
@[vm_spec] theorem stOptStdAddr_slice (st : VmState) (s : Stack) (sl : Slice) (b : Builder) (q : Bool)
    (hs : st.stack = (s.push (.slice sl)).push (.builder b)) :
    ExceptT.run (execInstr (.tonEnvOp (.stOptStdAddr q))) st =
      if isValidStdMsgAddr sl = true ∧ b.canExtendBy sl.toCellRemaining.bits.size sl.toCellRemaining.refs.size = true then
        let s1 := s.push (.builder { bits := b.bits ++ sl.toCellRemaining.bits, refs := b.refs ++ sl.toCellRemaining.refs })
        (.ok (), { st with stack := if q then s1.push (.int (.num 0)) else s1 })
      else if q then (.ok (), { st with stack := ((s.push (.slice sl)).push (.builder b)).push (.int (.num (-1))) })
      else (.error .cellOv, { st with stack := s }) := by
  cases h1 : isValidStdMsgAddr sl <;>
    cases h2 : b.canExtendBy sl.toCellRemaining.bits.size sl.toCellRemaining.refs.size <;>
    cases q <;> vm_simp [hs, h1, h2]

end TvmLean.Spec
