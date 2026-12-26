import TvmLean.Proofs.Layout.Field

/-!
# The layout of a cell: message addresses

`LDMSGADDR` reads any `MsgAddress`; how many bits depends on the bits. On an unknown rest of a cell it
fails, or the rest starts with an address `a`, a variable, of which the run keeps `MsgAddrOk gv a`: at
global version `gv` those bits are read in full wherever they are (`skipMsg_cases`), so an address
stored back is read again as the same address (`skipMsg_ok`). The proof is that the parser is local
(`Local`, `LocalV`: what it reads depends on the bits it passes only), part by part.
-/

namespace TvmLean.Layout

open TvmLean.Contracts.Storage (MsgAddr.Valid skipMessageAddr_of_valid)

/-- A parser with a value whose result depends only on the bits it passes. -/
def LocalV {α : Type} (f : Slice → Except Excno (α × Slice)) : Prop :=
  ∀ c p r v t, p ≤ c.bits.size → f ⟨c, p, r⟩ = .ok (v, t) → ∃ n, t = ⟨c, p + n, r⟩ ∧ p + n ≤ c.bits.size ∧
    ∀ c' p' r', p' + n ≤ c'.bits.size → c'.bits.extract p' (p' + n) = c.bits.extract p (p + n) →
      f ⟨c', p', r'⟩ = .ok (v, ⟨c', p' + n, r'⟩)

/-- `LocalV` of a parser that gives the rest only. -/
def Local (f : Slice → Except Excno Slice) : Prop :=
  ∀ c p r t, p ≤ c.bits.size → f ⟨c, p, r⟩ = .ok t → ∃ n, t = ⟨c, p + n, r⟩ ∧ p + n ≤ c.bits.size ∧
    ∀ c' p' r', p' + n ≤ c'.bits.size → c'.bits.extract p' (p' + n) = c.bits.extract p (p + n) →
      f ⟨c', p', r'⟩ = .ok ⟨c', p' + n, r'⟩

/-- Two equal cuts agree on their first and last parts. -/
theorem extract_parts {b b' : BitString} {p p' n m : Nat} (h1 : p + (n + m) ≤ b.size) (h2 : p' + (n + m) ≤ b'.size)
    (h : b'.extract p' (p' + (n + m)) = b.extract p (p + (n + m))) :
    b'.extract p' (p' + n) = b.extract p (p + n) ∧
      b'.extract (p' + n) (p' + n + m) = b.extract (p + n) (p + n + m) := by
  have e1 : ∀ (x : BitString) (q : Nat), q + (n + m) ≤ x.size →
      (x.extract q (q + (n + m))).extract 0 n = x.extract q (q + n) := by
    intro x q hq
    rw [Array.extract_extract]
    congr 1 <;> omega
  have e2 : ∀ (x : BitString) (q : Nat), q + (n + m) ≤ x.size →
      (x.extract q (q + (n + m))).extract n (n + m) = x.extract (q + n) (q + n + m) := by
    intro x q hq
    rw [Array.extract_extract]
    congr 1
    omega
  exact ⟨by rw [← e1 _ _ h1, ← e1 _ _ h2, h], by rw [← e2 _ _ h1, ← e2 _ _ h2, h]⟩

theorem Local.pure : Local (fun s => .ok s) := by
  intro c p r t hp h
  cases h
  exact ⟨0, rfl, hp, fun c' p' r' _ _ => rfl⟩

theorem Local.error (e : Excno) : Local (fun _ => .error e) := by
  intro c p r t _ h; cases h

theorem LocalV.error {α : Type} (e : Excno) : LocalV (fun _ => (.error e : Except Excno (α × Slice))) := by
  intro c p r v t _ h; cases h

theorem LocalV.pure {α : Type} (v : α) : LocalV (fun s => .ok (v, s)) := by
  intro c p r v' t hp h
  cases h
  exact ⟨0, rfl, hp, fun c' p' r' _ _ => rfl⟩

theorem LocalV.bind {α : Type} {f : Slice → Except Excno (α × Slice)} {g : α → Slice → Except Excno Slice}
    (hf : LocalV f) (hg : ∀ a, Local (g a)) : Local (fun s => f s >>= fun x => g x.1 x.2) := by
  intro c p r t hp h
  cases hfs : f ⟨c, p, r⟩ with
  | error e => simp only [hfs, Bind.bind, Except.bind] at h; cases h
  | ok v =>
    obtain ⟨v, t1⟩ := v
    simp only [hfs, Bind.bind, Except.bind] at h
    obtain ⟨n, rfl, hn, hloc⟩ := hf c p r v t1 hp hfs
    obtain ⟨m, rfl, hm, hloc2⟩ := hg v c (p + n) r t hn h
    refine ⟨n + m, by rw [Nat.add_assoc], by omega, fun c' p' r' h' he => ?_⟩
    obtain ⟨e1, e2⟩ := extract_parts (by omega) h' he
    simp only [Bind.bind, Except.bind, hloc c' p' r' (by omega) e1]
    rw [hloc2 c' (p' + n) r' (by omega) e2, Nat.add_assoc]

theorem LocalV.bindV {α β : Type} {f : Slice → Except Excno (α × Slice)} {g : α → Slice → Except Excno (β × Slice)}
    (hf : LocalV f) (hg : ∀ a, LocalV (g a)) : LocalV (fun s => f s >>= fun x => g x.1 x.2) := by
  intro c p r w t hp h
  cases hfs : f ⟨c, p, r⟩ with
  | error e => simp only [hfs, Bind.bind, Except.bind] at h; cases h
  | ok v =>
    obtain ⟨v, t1⟩ := v
    simp only [hfs, Bind.bind, Except.bind] at h
    obtain ⟨n, rfl, hn, hloc⟩ := hf c p r v t1 hp hfs
    obtain ⟨m, rfl, hm, hloc2⟩ := hg v c (p + n) r w t hn h
    refine ⟨n + m, by rw [Nat.add_assoc], by omega, fun c' p' r' h' he => ?_⟩
    obtain ⟨e1, e2⟩ := extract_parts (by omega) h' he
    simp only [Bind.bind, Except.bind, hloc c' p' r' (by omega) e1]
    rw [hloc2 c' (p' + n) r' (by omega) e2, Nat.add_assoc]

theorem Local.bind {f : Slice → Except Excno Slice} {g : Slice → Except Excno Slice}
    (hf : Local f) (hg : Local g) : Local (fun s => f s >>= g) := by
  intro c p r t hp h
  cases hfs : f ⟨c, p, r⟩ with
  | error e => simp only [hfs, Bind.bind, Except.bind] at h; cases h
  | ok t1 =>
    simp only [hfs, Bind.bind, Except.bind] at h
    obtain ⟨n, rfl, hn, hloc⟩ := hf c p r t1 hp hfs
    obtain ⟨m, rfl, hm, hloc2⟩ := hg c (p + n) r t hn h
    refine ⟨n + m, by rw [Nat.add_assoc], by omega, fun c' p' r' h' he => ?_⟩
    obtain ⟨e1, e2⟩ := extract_parts (by omega) h' he
    simp only [Bind.bind, Except.bind, hloc c' p' r' (by omega) e1]
    rw [hloc2 c' (p' + n) r' (by omega) e2, Nat.add_assoc]

theorem Local.ite {P : Prop} [Decidable P] {f g : Slice → Except Excno Slice} (hf : Local f) (hg : Local g) :
    Local (fun s => if P then f s else g s) := by
  by_cases h : P <;> simp only [h, if_true, if_false] <;> assumption

/-- `n` bits as a number. -/
theorem LocalV.take (n : Nat) : LocalV (fun s => s.takeBitsAsNatCellUnd n) := by
  intro c p r v t hp h
  unfold Slice.takeBitsAsNatCellUnd at h
  by_cases hb : p + n ≤ c.bits.size
  · simp only [Slice.haveBits, hb, decide_true, if_true, Slice.readBits, Slice.advanceBits, Pure.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨n, rfl, hb, fun c' p' r' h' he => ?_⟩
    simp only [Slice.takeBitsAsNatCellUnd, Slice.haveBits, h', decide_true, if_true, Slice.readBits,
      Slice.advanceBits, Pure.pure, Except.pure, he]
  · simp only [Slice.haveBits, hb, decide_false, Bool.false_eq_true, if_false] at h
    cases h

/-- `n` bits passed. -/
theorem Local.skip (n : Nat) (e : Excno) :
    Local (fun s => if s.haveBits n = true then .ok (s.advanceBits n) else .error e) := by
  intro c p r t hp h
  by_cases hb : p + n ≤ c.bits.size
  · simp only [Slice.haveBits, hb, decide_true, if_true, Slice.advanceBits, Except.ok.injEq] at h
    subst h
    refine ⟨n, rfl, hb, fun c' p' r' h' _ => ?_⟩
    simp only [Slice.haveBits, h', decide_true, if_true, Slice.advanceBits]
  · simp only [Slice.haveBits, hb, decide_false, Bool.false_eq_true, if_false] at h
    cases h

theorem takeAnycastDepth_eq (s : Slice) : s.takeAnycastDepth =
    (s.takeBitsAsNatCellUnd 5 >>= fun x =>
      if x.1 < 1 ∨ x.1 > 30 then (.error .cellUnd : Except Excno (Nat × Slice)) else .ok (x.1, x.2)) := by
  unfold Slice.takeAnycastDepth
  cases s.takeBitsAsNatCellUnd 5 with
  | error e => rfl
  | ok x =>
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem skipMaybeAnycast_eq (s : Slice) (gv : Nat) : s.skipMaybeAnycast gv =
    (s.takeBitsAsNatCellUnd 1 >>= fun x =>
      if x.1 = 0 then (.ok x.2 : Except Excno Slice)
      else if gv ≥ 10 then .error .cellUnd
      else x.2.takeAnycastDepth >>= fun y =>
        if y.2.haveBits y.1 = true then .ok (y.2.advanceBits y.1) else .error .cellUnd) := by
  unfold Slice.skipMaybeAnycast
  cases s.takeBitsAsNatCellUnd 1 with
  | error e => rfl
  | ok x =>
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    split
    · rfl
    · split
      · rfl
      · cases x.2.takeAnycastDepth with
        | error e => rfl
        | ok y => cases h : y.2.haveBits y.1 <;> simp only [h] <;> rfl

theorem skipMessageAddr_eq (s : Slice) (gv : Nat) : s.skipMessageAddr gv =
    (s.takeBitsAsNatCellUnd 2 >>= fun x =>
      if x.1 = 0 then (.ok x.2 : Except Excno Slice)
      else if x.1 = 1 then x.2.takeBitsAsNatCellUnd 9 >>= fun y =>
        if y.2.haveBits y.1 = true then .ok (y.2.advanceBits y.1) else .error .cellUnd
      else if x.1 = 2 then x.2.skipMaybeAnycast gv >>= fun t =>
        if t.haveBits 264 = true then .ok (t.advanceBits 264) else .error .cellUnd
      else if x.1 = 3 then
        if gv ≥ 10 then .error .cellUnd
        else x.2.skipMaybeAnycast gv >>= fun t => t.takeBitsAsNatCellUnd 9 >>= fun y =>
          if y.2.haveBits (32 + y.1) = true then .ok (y.2.advanceBits (32 + y.1)) else .error .cellUnd
      else .error .cellUnd) := by
  unfold Slice.skipMessageAddr
  cases s.takeBitsAsNatCellUnd 2 with
  | error e => rfl
  | ok x =>
    obtain ⟨tag, s2⟩ := x
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    split
    · rfl
    · rfl
    · rfl
    · simp only [show ¬((3 : Nat) = 0) by decide, show ¬((3 : Nat) = 1) by decide, show ¬((3 : Nat) = 2) by decide,
        if_true, if_false]
      split <;> rfl
    · rename_i h0 h1 h2 h3
      rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3]
      rfl

theorem Local.anycast (gv : Nat) : Local (fun s => s.skipMaybeAnycast gv) := by
  have hd : LocalV (fun s : Slice => s.takeAnycastDepth) := by
    simp only [takeAnycastDepth_eq]
    refine LocalV.bindV (g := fun d s => if d < 1 ∨ d > 30 then (.error .cellUnd : Except Excno (Nat × Slice)) else .ok (d, s))
      (LocalV.take 5) (fun d => ?_)
    by_cases hd : d < 1 ∨ d > 30
    · simp only [hd, if_true]; exact LocalV.error _
    · simp only [hd, if_false]; exact LocalV.pure d
  simp only [skipMaybeAnycast_eq]
  refine LocalV.bind (g := fun b s => if b = 0 then (.ok s : Except Excno Slice) else if gv ≥ 10 then .error .cellUnd
    else s.takeAnycastDepth >>= fun y => if y.2.haveBits y.1 = true then .ok (y.2.advanceBits y.1) else .error .cellUnd)
    (LocalV.take 1) (fun b => ?_)
  refine Local.ite Local.pure (Local.ite (Local.error _) ?_)
  exact LocalV.bind (g := fun d s => if s.haveBits d = true then .ok (s.advanceBits d) else .error .cellUnd) hd
    (fun d => Local.skip d _)

/-- **`LDMSGADDR` reads its address by the address's bits only.** -/
theorem Local.msgAddr (gv : Nat) : Local (fun s => s.skipMessageAddr gv) := by
  simp only [skipMessageAddr_eq]
  refine LocalV.bind (g := fun tag s => if tag = 0 then (.ok s : Except Excno Slice)
      else if tag = 1 then s.takeBitsAsNatCellUnd 9 >>= fun y =>
        if y.2.haveBits y.1 = true then .ok (y.2.advanceBits y.1) else .error .cellUnd
      else if tag = 2 then s.skipMaybeAnycast gv >>= fun t =>
        if t.haveBits 264 = true then .ok (t.advanceBits 264) else .error .cellUnd
      else if tag = 3 then
        if gv ≥ 10 then .error .cellUnd
        else s.skipMaybeAnycast gv >>= fun t => t.takeBitsAsNatCellUnd 9 >>= fun y =>
          if y.2.haveBits (32 + y.1) = true then .ok (y.2.advanceBits (32 + y.1)) else .error .cellUnd
      else .error .cellUnd) (LocalV.take 2) (fun tag => ?_)
  refine Local.ite Local.pure (Local.ite ?_ (Local.ite ?_ (Local.ite (Local.ite (Local.error _) ?_) (Local.error _))))
  · exact LocalV.bind (g := fun d s => if s.haveBits d = true then .ok (s.advanceBits d) else .error .cellUnd)
      (LocalV.take 9) (fun d => Local.skip d _)
  · exact Local.bind (Local.anycast gv) (Local.skip 264 _)
  · exact Local.bind (Local.anycast gv) (LocalV.bind
      (g := fun d s => if s.haveBits (32 + d) = true then .ok (s.advanceBits (32 + d)) else .error .cellUnd)
      (LocalV.take 9) (fun d => Local.skip (32 + d) _))

/-- The bits `a` are one `MsgAddress` that `LDMSGADDR` reads in full at global version `gv`, wherever
they are. -/
def MsgAddrOk (gv : Nat) (a : BitString) : Prop :=
  ∀ (c : Cell) (p r : Nat), c.bits.extract p (p + a.size) = a → p + a.size ≤ c.bits.size →
    Slice.skipMessageAddr ⟨c, p, r⟩ gv = .ok ⟨c, p + a.size, r⟩

/-- **`LDMSGADDR` where the bits are known to be such an address.** -/
theorem skipMsg_ok {c : Cell} {a : BitString} {gv p q r : Nat} (ha : MsgAddrOk gv a)
    (h : c.bits.extract p q = a) (hq : q = p + a.size) (hn : q ≤ c.bits.size) :
    Slice.skipMessageAddr ⟨c, p, r⟩ gv = .ok ⟨c, q, r⟩ := by
  subst hq
  exact ha c p r h hn

/-- An address valid at every version is read at each. -/
theorem MsgAddrOk.of_valid {a : BitString} (ha : MsgAddr.Valid a) (gv : Nat) : MsgAddrOk gv a := by
  intro c p r h hn
  exact skipMessageAddr_of_valid (s := ⟨c, p, r⟩) gv ha h hn

/-- `LDMSGADDR` of a slice whose position is past the end of its cell fails. -/
theorem skipMsg_le (c : Cell) (p r gv : Nat) :
    p ≤ c.bits.size ∨ ∃ e, Slice.skipMessageAddr ⟨c, p, r⟩ gv = .error e := by
  by_cases h : p + 2 ≤ c.bits.size
  · exact Or.inl (by omega)
  · refine Or.inr ⟨.cellUnd, ?_⟩
    rw [skipMessageAddr_eq]
    simp only [Slice.takeBitsAsNatCellUnd, Slice.haveBits, h, decide_false, Bool.false_eq_true, if_false]
    rfl

/-- The bits of a cell cut at a position inside it (the slice of a message at its first read). -/
theorem view_at {b : BitString} {p : Nat} (h : p ≤ b.size) : ∃ A b' : BitString, b = A ++ b' ∧ A.size = p :=
  split_raw b p h

/-- `addr_none$00` is read at each. -/
theorem MsgAddrOk.none (gv : Nat) : MsgAddrOk gv #[false, false] := .of_valid (by decide) gv

/-- A standard address is valid at every version. -/
theorem Addr.valid (a : Addr) : MsgAddr.Valid a.bits := by
  unfold MsgAddr.Valid
  have e := a.bits_tag
  have hn : 0 + 3 ≤ a.bits.size := by rw [Addr.bits_size]; omega
  have b0 := Contracts.Storage.getElem!_of_extract (p := 0) (n := 3) (i := 0) e hn (by omega)
  have b1 := Contracts.Storage.getElem!_of_extract (p := 0) (n := 3) (i := 1) e hn (by omega)
  have b2 := Contracts.Storage.getElem!_of_extract (p := 0) (n := 3) (i := 2) e hn (by omega)
  rw [Contracts.Storage.addrLenAt_eq, Addr.bits_size]
  simp only [Nat.zero_add] at b0 b1 b2 ⊢
  rw [b0, b1, b2]
  simp only [Bool.false_eq_true, if_true, if_false, show (#[true, false, false] : BitString)[0]! = true from rfl,
    show (#[true, false, false] : BitString)[1]! = false from rfl,
    show (#[true, false, false] : BitString)[2]! = false from rfl]

theorem Addr.msgAddrOk (a : Addr) (gv : Nat) : MsgAddrOk gv a.bits := MsgAddrOk.of_valid a.valid gv

/-- **`LDMSGADDR` at the start of an unknown rest `b`**: an exception, or the rest starts with an
address, which is what is read. -/
theorem skipMsg_cases {c : Cell} {b A : BitString} {p a r gv : Nat} (hc : c.bits = A ++ b) (ha : A.size = a)
    (hp : p = a) :
    (∃ e, Slice.skipMessageAddr ⟨c, p, r⟩ gv = .error e) ∨
      ∃ (x b' : BitString), b = x ++ b' ∧ MsgAddrOk gv x ∧
        Slice.skipMessageAddr ⟨c, p, r⟩ gv = .ok ⟨c, p + x.size, r⟩ := by
  cases h : Slice.skipMessageAddr ⟨c, p, r⟩ gv with
  | error e => exact Or.inl ⟨e, rfl⟩
  | ok t =>
    subst hp ha
    have hsz : c.bits.size = A.size + b.size := by rw [hc, Array.size_append]
    obtain ⟨n, ht, hn, hloc⟩ := Local.msgAddr gv c A.size r t (by omega) h
    obtain ⟨x, b', hb, hx⟩ := split_raw b n (by omega)
    refine Or.inr ⟨x, b', hb, ?_, by rw [ht, hx]⟩
    intro c' p' r' h1 h2
    rw [hx] at h1 h2 ⊢
    refine hloc c' p' r' h2 ?_
    rw [h1, hc, hb]
    exact (cut_drop rfl (by omega : A.size = A.size + 0) rfl (cut_take hx (Nat.le_refl _) (cut_all hx (Nat.le_refl _)))).symm

/-- The address read, `t` the rest of the slice after it. -/
theorem skipMsg_ok_cases {c : Cell} {b A : BitString} {p a r gv : Nat} {t : Slice} (hc : c.bits = A ++ b) (ha : A.size = a)
    (hp : p = a) (h : Slice.skipMessageAddr ⟨c, p, r⟩ gv = .ok t) :
    ∃ (x b' : BitString), b = x ++ b' ∧ MsgAddrOk gv x ∧ t = ⟨c, p + x.size, r⟩ := by
  rcases skipMsg_cases (r := r) (gv := gv) hc ha hp with ⟨e, he⟩ | ⟨x, b', hb, hx, ht⟩
  · rw [he] at h; cases h
  · rw [ht] at h; cases h
    exact ⟨x, b', hb, hx, rfl⟩

/-- **`LDMSGADDR` where the bits are an `addr_std` without anycast**: the 267 bits read. -/
theorem skipMsg_std {c : Cell} {p r gv : Nat} (h : c.bits.extract p (p + 3) = #[true, false, false])
    (hn : p + 267 ≤ c.bits.size) : Slice.skipMessageAddr ⟨c, p, r⟩ gv = .ok ⟨c, p + 267, r⟩ := by
  have hs : (c.bits.extract p (p + 267)).size = 267 := by simp; omega
  obtain ⟨x, b', hb, -⟩ := split_addr (c.bits.extract p (p + 267))
    (by rw [Array.extract_extract, ← h]; congr 1; omega) (by omega)
  have hb' : b' = #[] := by
    apply Array.eq_empty_of_size_eq_zero
    have := congrArg Array.size hb
    rw [Array.size_append, Addr.bits_size, hs] at this
    omega
  rw [hb', Array.append_empty] at hb
  have hx := x.bits_size
  exact skipMsg_ok (x.msgAddrOk gv) hb (by rw [hx]) hn

end TvmLean.Layout
