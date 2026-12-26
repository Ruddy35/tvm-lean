import TvmLean.Proofs.Engine.RulesMsg

/-!
# The engine: the other rules the wallets need
-/

namespace TvmLean.Engine

open TvmLean Framed

/-! ## Integers -/

/-- `NOT`: of a truth value the other. -/
def wNot : Wp := fun _ K _ s => popK s.stack fun v l => match v with
  | .flag p d => K (s.setStack (.flag (¬p) (@instDecidableNot p d) :: l))
  | v => finK v fun n => Fits n → K (s.setStack (.int (-n - 1) :: l))
theorem not_rule : Rule .not_ wNot := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw
  have key : ∀ (m : Int) (S : Stack), x.stack = S.push (.int (.num m)) → (Fits m) →
      ExceptT.run (execInstr .not_) x = (.ok (), { x with stack := S.push (.int (.num (-m - 1))) }) := fun m S hs hf => Spec.not_ x S m hf hs
  have bad : ∀ (m : Int) (S : Stack), x.stack = S.push (.int (.num m)) → ¬Fits m →
      Out x₀ R (ExceptT.run (execInstr .not_) x) (fun _ y => Next Γ x₀ R n y) := by
    intro m S hs hf
    vm_open
    have hp : ExceptT.run VM.popInt x = (.ok (.num m), { x with stack := S }) := by
      rw [VM.run_popInt]; simp only [hs]; rw [dif_pos (by simp)]; simp only [VM.back_push, Array.pop_push]
    rw [VM.run_bind, hp, VM.bindRes_ok]
    have e : intToBitsTwos m 257 = .error .rangeChk := by
      rw [show (257 : Nat) = 256 + 1 from rfl, intToBitsTwos_eq, if_pos]
      unfold Fits at hf; omega
    simp only [e]
    exact h.err (e := .rangeChk) (by decide) S
  unfold wNot at hw
  cases hl : s.stack with
  | nil =>
    vm_open
    exact Out.bind (Out.popInt h (F := fun _ _ => False) (by rw [hl]; trivial) fun _ _ h => h.elim)
  | cons v l =>
    rw [hl] at hw
    have hs : x.stack = (denStack l).push v.den := by rw [h.den.stack, hl]; rfl
    have fin : ∀ m : Int, v.den = .int (.num m) → (Fits m → K (s.setStack (.int (-m - 1) :: l))) →
        Out x₀ R (ExceptT.run (execInstr .not_) x) (fun _ y => Next Γ x₀ R n y) := by
      intro m hv hw
      rw [hv] at hs
      by_cases hf : Fits m
      · rw [key m _ hs hf]
        exact Here.next (h.setStack (.int (-m - 1) :: l)) (hK _ (hw hf))
      · exact bad m _ hs hf
    have type : popIntK s.stack (fun _ _ => False) → Out x₀ R (ExceptT.run (execInstr .not_) x) (fun _ y => Next Γ x₀ R n y) := by
      intro hw
      vm_open
      exact Out.bind (Out.popInt h hw fun _ _ h => h.elim)
    cases v with
    | flag p d =>
      have hf : Fits (if p then -1 else 0) := by unfold Fits; split <;> omega
      rw [key _ _ hs hf]
      have e : (denStack l).push (.int (.num (-(if p then -1 else 0) - 1))) = denStack (.flag (¬p) (@instDecidableNot p d) :: l) := by
        show _ = (denStack l).push _
        congr 3
        by_cases hp : p <;> simp [hp]
      rw [e]
      exact Here.next (h.setStack _) (hK _ hw)
    | int m => exact fin m rfl hw
    | nan => exact hw.elim
    | any v => cases v with
      | int i => cases i with
        | num m => exact fin m rfl (hw.1 m rfl)
        | nan => exact absurd rfl hw.2
      | _ => exact type (by rw [hl]; exact ⟨fun _ e => (by cases e), fun e => (by cases e)⟩)
    | _ => exact type (by rw [hl]; trivial)

theorem drop2_rule : Rule .drop2 (wBlkdrop 2) := by
  refine block_rule (w := fun l f => splitK l 2 fun _ d => f d) 2 (fun l => l.drop 2) (fun l f h hd => splitK_eq h hd) (fun x l hs hk => ?_)
    (fun x l hs hk => ?_)
  · vm_open; rw [VM.run_ite, if_pos (by rw [hs, denStack_size]; exact hk), hs, VM.run_modify]; simp only [hs, denStack_drop hk]
  · vm_open; rw [VM.run_ite, if_neg (by rw [hs, denStack_size]; exact hk)]; rfl

/-! ## Slices -/

def wLoadSliceFixed (prefetch : Bool) (k : Nat) : Wp := fun _ K _ s => popSliceK s.stack fun c b o r l =>
  b + (o + k) ≤ c.bits.size → match prefetch with
    | true => K (s.setStack (.slice (Cell.mkOrdinary (Slice.readBits ⟨c, b + o, r⟩ k) #[]) 0 0 0 :: l))
    | false => K (s.setStack (.slice c b (o + k) r :: .slice (Cell.mkOrdinary (Slice.readBits ⟨c, b + o, r⟩ k) #[]) 0 0 0 :: l))
theorem loadSliceFixed_rule (prefetch : Bool) (k : Nat) : Rule (.loadSliceFixed prefetch false k) (wLoadSliceFixed prefetch k) := by
  rule_start
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  refine Out.ite (fun hb => ?_) (fun _ => hh.err' (e := .cellUnd) (by decide))
  have hw := hw (by simpa [Slice.haveBits, Nat.add_assoc] using hb)
  refine Out.bind (Out.push hh (.slice (Cell.mkOrdinary (Slice.readBits ⟨c, b + o, r⟩ k) #[]) 0 0 0) fun hh => ?_)
  cases prefetch with
  | true => exact Out.bind (Out.pure (Out.pure (Here.next hh (hK _ (by last)))))
  | false =>
    have e : Value.slice (Slice.advanceBits ⟨c, b + o, r⟩ k) = (SVal.slice c b (o + k) r).den := by
      simp only [SVal.den, Slice.advanceBits, Nat.add_assoc]
    rw [e]
    refine Out.bind (Out.push hh (.slice c b (o + k) r) fun hh => ?_)
    exact Out.pure (Here.next hh (hK _ (by last)))

/-- `SDSKIPLAST`. -/
def wSdskiplast : Wp := fun _ K _ s => popNatK s.stack 1023 fun k l => popSliceK l fun c b o r l =>
  k ≤ c.bits.size - (b + o) → K (s.setStack (.slice (Cell.mkOrdinary (Slice.readBits ⟨c, b + o, r⟩ (c.bits.size - (b + o) - k)) (c.refs.extract r)) 0 0 0 :: l))
theorem sdskiplast_rule : Rule .sdskiplast wSdskiplast := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popNat'
  intro k l y _ hw hh
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  refine Out.ite (fun hb => ?_) (fun _ => hh.err' (e := .cellUnd) (by decide))
  have hw := hw hb
  exact Out.pushLast (K := K) hK hh (.slice _ 0 0 0) rfl (by last)

/-- The zeros at the end of a slice. -/
def trailing (c : Cell) (p : Nat) : Nat := countWhile (c.bits.size - p) (fun i => c.bits[c.bits.size - 1 - i]! == false) 0
def wSdCntTrail0 : Wp := fun _ K _ s => popSliceK s.stack fun c b o _ l => K (s.setStack (.int (Int.ofNat (trailing c (b + o))) :: l))
theorem sdCntTrail0_rule : Rule .sdCntTrail0 wSdCntTrail0 := by
  rule_start
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  exact Out.smallLast (K := K) hK hh (.int _) rfl (by last)

/-- `SDBEGINS`, `SDBEGINSQ` of the bits `t`. -/
def wSdBegins (quiet : Bool) (t : Slice) : Wp := fun _ K K' s => popSliceK s.stack fun c b o r l =>
  let k := (t.readBits t.bitsRemaining).size
  let p := (Slice.haveBits ⟨c, b + o, r⟩ k && Slice.readBits ⟨c, b + o, r⟩ k == t.readBits t.bitsRemaining) = true
  match quiet with
  | false => p → K (s.setStack (.slice c (b + o + k) 0 r :: l))
  | true => (p → K' (s.setStack (.int (-1) :: .slice c (b + o + k) 0 r :: l))) ∧ (¬p → K' (s.setStack (.int 0 :: .slice c b o r :: l)))
theorem sdBegins_rule (quiet : Bool) (t : Slice) : Rule (.sdBeginsConst quiet t) (wSdBegins quiet t) := by
  rule_start
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  cases quiet with
  | false =>
    refine Out.ite (fun hp => ?_) (fun hp => hh.err' (e := .cellUnd) (by decide))
    have hw := hw hp
    refine Out.bind (Out.push hh (.slice c (b + o + (t.readBits t.bitsRemaining).size) 0 r) fun hh => ?_)
    exact Out.pure (Here.next hh (hK _ (by last)))
  | true =>
    refine Out.ite (fun hp => ?_) (fun hp => ?_)
    · have hw := hw.1 hp
      refine Out.bind (Out.push hh (.slice c (b + o + (t.readBits t.bitsRemaining).size) 0 r) fun hh => ?_)
      exact Out.smallLast (K := K') hK' hh (.int (-1)) rfl (by last)
    · have hw := hw.2 hp
      refine Out.bind (Out.push hh (.slice c b o r) fun hh => ?_)
      exact Out.smallLast (K := K') hK' hh (.int 0) rfl (by last)

/-- `SKIPDICT`. -/
def wSkipdict : Wp := fun _ K _ s => popSliceK s.stack fun c b o r l =>
  b + (o + 1) ≤ c.bits.size → r + dictRefs c (b + o) r ≤ c.refs.size → K (s.setStack (.slice c b (o + 1) (r + dictRefs c (b + o) r) :: l))
theorem skipdict_rule : Rule .skipdict wSkipdict := by
  rule_start
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  refine Out.ite (fun _ => hh.err' (e := .cellUnd) (by decide)) (fun h1 => ?_)
  refine Out.bind (Out.pure ?_)
  refine Out.ite (fun _ => hh.err' (e := .cellUnd) (by decide)) (fun h2 => ?_)
  refine Out.bind (Out.pure ?_)
  have hw := hw (by simpa [Slice.haveBits, Nat.add_assoc] using h1) (by simpa [Slice.haveRefs, dictRefs] using h2)
  exact Out.pushLast (K := K) hK hh (.slice c b (o + 1) (r + dictRefs c (b + o) r)) (by simp only [SVal.den, Nat.add_assoc]; rfl) (by last)

/-! ## Actions -/

def wSetCode : Wp := fun _ K _ s => popCellK s.stack fun c l => K ((s.setStack l).setC5 (OutAction.setCode s.c5 c))
theorem setCode_rule : Rule (.tonEnvOp .setCode) wSetCode := by
  rule_start
  pop_next Out.popCell'
  intro c l y hw hh
  refine Out.bind (Out.gas hh _ fun y hh => ?_)
  rw [run_get_bind]
  refine Out.bind (Out.newCell hh ?_)
  have e : y.regs.c5 = s.c5 := by rw [hh.den.regs, SState.regs, setStack_c5]
  rw [e]
  exact Here.next (hh.setC5 (OutAction.setCode s.c5 c)) (hK _ hw)

end TvmLean.Engine
