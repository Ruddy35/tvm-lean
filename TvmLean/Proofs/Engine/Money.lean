import TvmLean.Proofs.Engine.Kept
import TvmLean.Proofs.Tx.Carries

/-!
# The engine: what a message sent carries

`carriesBy`: a proof of `Tx.Carries e mode msg` from the pieces of the message: an internal header, the destination cut out of what the run read (or written part by part),
the amount: none with the mode 64, else no more than came.
-/

namespace TvmLean.Engine

open TvmLean TvmLean.Tx Check Layout

variable {msg : Cell} {l : List Part} {T X : BitString} {s : Slice} {gv n : Nat} {e : Env}

theorem extract_head {X T : BitString} {a b : Nat} (h : b ≤ X.size) : (X ++ T).extract a b = X.extract a b := by
  apply Array.ext
  · simp only [Array.size_extract, Array.size_append]; omega
  · intro i h1 h2
    simp only [Array.size_extract, Array.size_append] at h1 h2
    simp only [Array.getElem_extract]
    exact Array.getElem_append_left (by omega)

theorem skip_ok (h : Rem msg [.bits 6] (X ++ T)) (hs : s.skipMessageAddr gv = .ok (afterAddr s gv))
    (hX : X = s.cell.bits.extract s.bitPos (afterAddr s gv).bitPos) : ∃ r, Slice.skipMessageAddr ⟨msg, 6, 0⟩ 0 = .ok r := by
  obtain ⟨A, h1, h2⟩ := h
  have hA : A.size = 6 := h2.symm
  obtain ⟨d, q, r⟩ := s
  obtain ⟨g1, g2, h4⟩ := addrSize_of hs
  obtain ⟨n, hn, hs', hl⟩ := Local.msgAddr 0 d q r _ (by simp only [afterAddr] at g2 h4; omega) (skipMessageAddr_mono hs)
  have en : addrEnd d q gv = q + n := by have := congrArg Slice.bitPos hn; exact this
  simp only [afterAddr, en] at hX h4
  have hx : X.size = n := by rw [hX, Array.size_extract]; omega
  have he : msg.bits.extract 6 (6 + X.size) = X := by rw [h1, ← hA]; exact extract_mid ..
  have he' : msg.bits.extract 6 (6 + n) = d.bits.extract q (q + n) := by rw [← hX, ← hx]; exact he
  exact ⟨_, hl msg 6 0 (by rw [h1]; simp; omega) he'⟩

theorem lt_bytes (v : Nat) : v < 2 ^ (bytesLen v * 8) := by
  have h : v < 2 ^ natLenBits v := Contracts.Storage.lt_two_pow_natLenBits v
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by unfold bytesLen; omega))

/-- The amount written after the parts `l`. -/
theorem amount_of {v : Nat} (h : Rem msg l (natToBits (bytesLen v) 4 ++ (natToBits v (bytesLen v * 8) ++ T))) (hn : bytesLen v < 16) :
    (Place.mk l .coins).amount msg = v := by
  obtain ⟨A, h1, h2⟩ := h
  unfold AtBit at h2
  have z4 : (natToBits (bytesLen v) 4).size = 4 := natToBits_size _ 4
  have zv : (natToBits v (bytesLen v * 8)).size = bytesLen v * 8 := natToBits_size _ _
  have e1 : msg.bits.extract A.size (A.size + 4) = natToBits (bytesLen v) 4 := by
    have := extract_mid A (natToBits (bytesLen v) 4) (natToBits v (bytesLen v * 8) ++ T)
    rwa [z4, ← h1] at this
  have e2 : msg.bits.extract (A.size + 4) (A.size + 4 + 8 * bytesLen v) = natToBits v (bytesLen v * 8) := by
    have := extract_mid (A ++ natToBits (bytesLen v) 4) (natToBits v (bytesLen v * 8)) T
    rw [Array.append_assoc, ← h1, Array.size_append, z4, zv] at this
    rwa [Nat.mul_comm 8]
  unfold Place.amount
  simp only [h2, e1, bitsToNat_natToBits (bytesLen v) 4, Nat.mod_eq_of_lt (show bytesLen v < 2 ^ 4 by simpa using hn)]
  rw [e2, bitsToNat_natToBits, Nat.mod_eq_of_lt (lt_bytes v)]

/-- No amount: a length of zero in the first four bits of a number that has `k` (what comes after it in the message, in one). -/
theorem amount_zero {a k : Nat} (h : Rem msg l (natToBits a k ++ T)) (hk : 4 ≤ k) (ha : a < 2 ^ (k - 4)) : (Place.mk l .coins).amount msg = 0 := by
  obtain ⟨A, h1, h2⟩ := h
  unfold AtBit at h2
  have e : natToBits a k = natToBits 0 4 ++ natToBits a (k - 4) := by
    have := natToBits_append 0 a 4 (k - 4) ha
    rw [show 4 + (k - 4) = k by omega] at this
    simpa using this
  have e1 : bitsToNat (msg.bits.extract A.size (A.size + 4)) = 0 := by
    have := extract_mid A (natToBits 0 4) (natToBits a (k - 4) ++ T)
    rw [natToBits_size, ← Array.append_assoc (xs := natToBits 0 4), ← e, ← h1] at this
    rw [this]; decide
  unfold Place.amount
  simp only [h2, e1, Nat.mul_zero, Nat.add_zero]
  rw [Array.extract_empty_of_stop_le_start (Nat.le_refl _)]
  rfl

theorem head_of (h : msg.bits = X ++ T) (hz : X.size = 6) (h0 : X.extract 0 1 = #[false]) (hs : X.extract 4 6 = #[false, false]) :
    msg.bits.extract 0 1 = #[false] ∧ msg.bits.extract 4 6 = #[false, false] := by
  rw [h]; exact ⟨by rw [extract_head (by omega)]; exact h0, by rw [extract_head (by omega)]; exact hs⟩

/-- The sender's address is read whole by `LDMSGADDR` (before version 10). -/
theorem src_skip {m : Cell} {info : IntMsgInfo} (h : IntHeader m info) : Slice.skipMessageAddr ⟨m, 4, 0⟩ 0 = .ok (afterAddr ⟨m, 4, 0⟩ 0) := by
  rcases h.read'.2.2.2 0 with h | h
  · rw [h]; unfold afterAddr addrEnd; rw [h]
  · exact absurd h.1 (by decide)

/-- The sender's address, as the parameters of the message give it, is the bits of the message there. -/
theorem src_cut {m : Cell} {info : IntMsgInfo} (h : IntHeader m info) :
    info.src = (Slice.mk m 4 0).cell.bits.extract (Slice.mk m 4 0).bitPos (afterAddr ⟨m, 4, 0⟩ 0).bitPos := by
  rcases h.read'.2.2.2 0 with h' | h'
  · have : (afterAddr ⟨m, 4, 0⟩ 0).bitPos = 4 + info.src.size := by unfold afterAddr addrEnd; rw [h']
    rw [this]; exact h.read'.2.2.1.symm
  · exact absurd h'.1 (by decide)

theorem whole_cell (b : BitString) (rs : Array Cell) : (Slice.toCellRemaining ⟨Cell.mkOrdinary b rs, 0, 0⟩).bits = b := by
  simp [Slice.toCellRemaining, Cell.mkOrdinary]

/-- Bits that begin as a standard address of the right length are one. -/
theorem std_valid {a : BitString} (hn : a.size = 267) (h : a.extract 0 3 = #[true, false, false]) : Contracts.Storage.MsgAddr.Valid a := by
  unfold Contracts.Storage.MsgAddr.Valid
  have e : a.extract 0 (0 + 3) = #[true, false, false] := h
  have hn' : 0 + 3 ≤ a.size := by omega
  have b0 := Contracts.Storage.getElem!_of_extract (p := 0) (n := 3) (i := 0) e hn' (by omega)
  have b1 := Contracts.Storage.getElem!_of_extract (p := 0) (n := 3) (i := 1) e hn' (by omega)
  have b2 := Contracts.Storage.getElem!_of_extract (p := 0) (n := 3) (i := 2) e hn' (by omega)
  rw [Contracts.Storage.addrLenAt_eq, hn]
  simp only [Nat.zero_add] at b0 b1 b2 ⊢
  rw [b0, b1, b2]
  simp only [Bool.false_eq_true, if_true, if_false, show (#[true, false, false] : BitString)[0]! = true from rfl,
    show (#[true, false, false] : BitString)[1]! = false from rfl,
    show (#[true, false, false] : BitString)[2]! = false from rfl]

theorem std_size {s : Slice} (h : StdAt s) : s.bitPos + 267 ≤ s.cell.bits.size := by
  have h1 := h.1
  unfold Slice.haveBits at h1
  exact of_decide_eq_true h1

/-- An address read as a standard one (`LDSTDADDR`) is one `LDMSGADDR` reads. -/
theorem std_skips {s : Slice} (h : StdAt s) : s.skipMessageAddr 0 = .ok ⟨s.cell, s.bitPos + 267, s.refPos⟩ := by
  have hb := std_size h
  have hn : (s.readBits 267).size = 267 := by simp [Slice.readBits]; omega
  have ht : (s.readBits 267).extract 0 3 = #[true, false, false] := by
    rw [← h.2]
    simp only [Slice.readBits, Array.extract_extract]
    congr 1
    omega
  have := Layout.MsgAddrOk.of_valid (std_valid hn ht) 0 s.cell s.bitPos s.refPos (by rw [hn]; rfl) (by rw [hn]; exact hb)
  rwa [hn] at this
theorem std_skip {s : Slice} (h : StdAt s) : s.skipMessageAddr 0 = .ok (afterAddr s 0) := by
  have h' := std_skips h
  rw [← skip_afterAddr h']; exact h'
/-- Cut out as so many bits it is what lies between where it starts and where it ends. -/
theorem std_cut {s : Slice} (h : StdAt s) (rs : Array Cell) :
    (Slice.toCellRemaining ⟨Cell.mkOrdinary (s.readBits 267) rs, 0, 0⟩).bits = s.cell.bits.extract s.bitPos (afterAddr s 0).bitPos := by
  rw [whole_cell, ← skip_afterAddr (std_skips h)]; rfl

/-! ## From the term of the message -/

open Lean Meta

/-- `a < 16`: the length of an amount that was written. -/
def shortLength? (a : Expr) : MetaM (Option Expr) := do
  let ty ← mkLt a (toExpr 16)
  if let some h ← hyp? ty then return some h
  if a.hasFVar then return none
  let .lit (.natVal n) ← kwhnf a | return none
  if n < 16 then return some (← mkDecideProof ty) else return none

/-- An address written in a message, `y` its bits: where it was read (`s`, by the version `gv`), that `LDMSGADDR` reads it there, and that `y` is its bits. -/
def written? (header? : Option (Expr × Expr × Expr)) (y : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let (``Cell.bits, #[c]) := y.getAppFnArgs | return none
  let (``Slice.toCellRemaining, #[t]) := c.getAppFnArgs | return none
  if let some (s, gv) := cut? (mkApp2 (mkConst ``Slice.readBits) t (toExpr 0)) then
    let some hsk ← skipped? s gv | return none
    return some (s, gv, hsk, mkAppN (mkConst ``cut_bits) #[s, gv, hsk])
  let (``Slice.mk, #[c, _, _]) := t.getAppFnArgs | return none
  let c := match c.getAppFnArgs with
    | (``Slice.cell, #[t]) => match t.getAppFnArgs with | (``Slice.ofCell, #[c]) => c | _ => c
    | _ => c
  let (``Cell.mkOrdinary, #[b, rs]) := c.getAppFnArgs | return none
  -- a standard one, as so many bits
  if let (``Slice.readBits, #[s, n]) := b.getAppFnArgs then if n.nat? == some 267 then
    if let some h ← hyp? (mkApp (mkConst ``StdAt) s) then
      return some (s, toExpr 0, mkApp2 (mkConst ``std_skip) s h, mkExpectedPropHint (mkApp3 (mkConst ``std_cut) s h rs) (← mkEq y
        (← mkAppM ``Array.extract #[mkApp (mkConst ``Cell.bits) (mkApp (mkConst ``Slice.cell) s), mkApp (mkConst ``Slice.bitPos) s,
          mkApp (mkConst ``Slice.bitPos) (mkApp2 (mkConst ``afterAddr) s (toExpr 0))])))
  -- the sender's, as the parameters of the message give it
  let some (m, info, h) := header? | return none
  let src := mkApp (mkConst ``IntMsgInfo.src) info
  unless b == (← envReduce src) do return none
  let ty ← mkEq y src
  let hy := mkApp2 (mkConst ``whole_cell) b rs
  let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) (← inferType hy) ty | return none
  let zero := toExpr 0
  return some (mkApp3 (mkConst ``Slice.mk) m (toExpr 4) zero, zero, mkApp3 (mkConst ``src_skip) m info h,
    ← mkEqTrans (mkExpectedPropHint hy ty) (mkApp3 (mkConst ``src_cut) m info h))

/-- What a message the run has put together begins with: a header without a source, then an address the run read. -/
structure MsgHead where
  /-- `msg.bits.extract 0 1 = #[false]`, `msg.bits.extract 4 6 = #[false, false]` -/
  internal : Expr
  noSource : Expr
  /-- `∃ r, Slice.skipMessageAddr ⟨msg, 6, 0⟩ 0 = .ok r` -/
  read : Expr
  /-- the bits of the destination, and what follows them -/
  dest : Expr
  rest : Expr
  /-- the slice the address was cut out of, by which version, that it was read there, that the bits are its -/
  cut : Expr × Expr × Expr × Expr
  /-- `Rem msg [.bits 6] (dest ++ rest)` -/
  at6 : Expr

/-- The head of the message `msg`. -/
def headOf (header? : Option (Expr × Expr × Expr)) (msg : Expr) : MetaM (Option MsgHead) := do
  let (``Builder.finalize, #[b]) := msg.getAppFnArgs | return none
  let empty ← mkAppOptM ``List.toArray #[mkConst ``Bool, ← mkAppOptM ``List.nil #[mkConst ``Bool]]
  let some (T, h) ← pieces msg b empty (mkApp3 (mkConst ``pieces_start) msg b (← mkEqRefl msg)) 1000 | return none
  -- the flags and the empty source: six bits written out
  let (``HAppend.hAppend, #[_, _, _, _, x, T₁]) := T.getAppFnArgs | return none
  if x.hasFVar then return none
  let size ← mkAppM ``Array.size #[x]
  let .lit (.natVal 6) ← kwhnf size | return none
  let some hz ← sameBy? size (toExpr 6) | return none
  let some h0 ← sameBy? (← mkAppM ``Array.extract #[x, toExpr 0, toExpr 1]) (← mkAppM ``List.toArray #[toExpr [false]]) | return none
  let some hs ← sameBy? (← mkAppM ``Array.extract #[x, toExpr 4, toExpr 6]) (← mkAppM ``List.toArray #[toExpr [false, false]]) | return none
  let hhead := mkAppN (mkConst ``head_of) #[msg, T₁, x, h, hz, h0, hs]
  let r₁ := mkExpectedPropHint (mkAppN (mkConst ``Rem.bits) #[msg, toExpr ([] : List Part), T₁, x, toExpr 6, mkAppN (mkConst ``rem_start) #[msg, T, h], hz])
    (mkApp3 (mkConst ``Rem) msg (toExpr [Part.bits 6]) T₁)
  -- the destination: an address the run read
  let (``HAppend.hAppend, #[_, _, _, _, y, T₂]) := T₁.getAppFnArgs | return none
  let some (s, gv, hsk, hX) ← written? header? y | return none
  return some { internal := ← mkAppM ``And.left #[hhead], noSource := ← mkAppM ``And.right #[hhead], read := mkAppN (mkConst ``skip_ok) #[msg, T₂, y, s, gv, r₁, hsk, hX],
                dest := y, rest := T₂, cut := (s, gv, hsk, hX), at6 := r₁ }
where
  sameBy? (a b : Expr) : MetaM (Option Expr) := do
    let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) a b | return none
    return some (mkExpectedPropHint (← mkEqRefl b) (← mkEq a b))

/-- A proof of `Carries e mode msg`; `value`: what the message brought, as the run has it; `header?`: of the message that came (`About`). -/
def carriesBy (header? : Option (Expr × Expr × Expr)) (e value mode msg : Expr) : MetaM (Option Expr) := do
  let some m := (match ← kwhnf mode with | .lit (.natVal m) => some m | v => v.nat?) | return none
  unless m &&& 0x80 == 0 do return none
  let some H ← headOf header? msg | return none
  let same := headOf.sameBy?
  let (y, T₂, (s, gv, hsk, hX)) := (H.dest, H.rest, H.cut)
  let l₂ := toExpr [Part.bits 6, Part.msgAddr]
  let r₂ := mkExpectedPropHint (mkAppN (mkConst ``Rem.addr) #[msg, toExpr [Part.bits 6], T₂, y, s, gv, H.at6, hsk, hX]) (mkApp3 (mkConst ``Rem) msg l₂ T₂)
  -- the amount
  let (``HAppend.hAppend, #[_, _, _, _, z, T₃]) := T₂.getAppFnArgs | return none
  let (``natToBits, #[a, k]) := z.getAppFnArgs | return none
  let amount := mkApp2 (mkConst ``Place.amount) (mkApp2 (mkConst ``Place.mk) l₂ (mkConst ``Part.coins)) msg
  let some (v, ha) ← (do
    if a.isAppOfArity ``bytesLen 1 then
      let (``HAppend.hAppend, #[_, _, _, _, w, T₄]) := T₃.getAppFnArgs | return none
      let (``natToBits, #[v, _]) := w.getAppFnArgs | return none
      unless v == a.appArg! do return none
      let some hn ← shortLength? a | return none
      return some (v, mkAppN (mkConst ``amount_of) #[msg, l₂, T₄, v, r₂, hn])
    -- zeros, the first four of them the length
    if a.hasFVar then return none
    let .lit (.natVal i) ← kwhnf a | return none
    let some n := k.nat? | return none
    unless 4 ≤ n && i < 2 ^ (n - 4) do return none
    let r₂ := mkExpectedPropHint r₂ (mkApp3 (mkConst ``Rem) msg l₂ (← mkAppM ``HAppend.hAppend #[mkApp2 (mkConst ``natToBits) (toExpr i) k, T₃]))
    let hi ← mkDecideProof (← mkLt (toExpr i) (← mkAppM ``HPow.hPow #[toExpr 2, ← mkAppM ``HSub.hSub #[k, toExpr 4]]))
    return some (toExpr 0, mkAppN (mkConst ``amount_zero) #[msg, l₂, T₃, toExpr i, k, r₂, ← mkDecideProof (← mkLe (toExpr 4) k), hi]) : MetaM (Option (Expr × Expr))) | return none
  -- `amount = 0`, or `amount ≤ value`
  let amount0 ← mkEq amount (toExpr 0)
  let and' (x : Nat) : MetaM Expr := do mkEq (← mkAppM ``HAnd.hAnd #[mode, toExpr x]) (toExpr 0)
  let value' := mkApp (mkConst ``Env.value) e
  let le ← mkLe amount value'
  let right := mkAnd (← and' 0xc0) le
  let zero? ← same v (toExpr 0)
  let hm ← if let some h0 := zero? then
      pure (mkApp3 (mkConst ``Or.inl) amount0 right (← mkEqTrans ha h0))
    else
      unless m &&& 0xc0 == 0 do return none
      let some hv ← omegaLinked? (← mkLe v value) | return none
      let some hc ← same (← mkAppM ``HAnd.hAnd #[mode, toExpr 0xc0]) (toExpr 0) | return none
      let hle ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.le_of_eq #[ha], hv]
      pure (mkApp3 (mkConst ``Or.inr) amount0 right (mkApp4 (mkConst ``And.intro) (← and' 0xc0) le hc (mkExpectedPropHint hle le)))
  let some h80 ← same (← mkAppM ``HAnd.hAnd #[mode, toExpr 0x80]) (toExpr 0) | return none
  let hall := mkApp4 (mkConst ``And.intro) (← and' 0x80) (mkOr amount0 right) h80 hm
  return some (mkAppN (mkConst ``Tx.carries_of) #[e, mode, msg, H.internal, H.noSource, H.read, hall])

end TvmLean.Engine
