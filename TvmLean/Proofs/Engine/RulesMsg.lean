import TvmLean.Proofs.Engine.RulesFlow

/-!
# The engine: rules of addresses, amounts, the parameters of the environment, flags of missing values
-/

namespace TvmLean.Engine

open TvmLean Framed

/-! ## Parameters: `MYADDR`, `BALANCE`, `MYCODE`, ... -/

theorem balance_rule : Rule (.tonEnvOp .balance) (wGetParam 7) := by
  rule_start
  exact getParam_sound hK h hw

theorem c7Param {i : Nat} {Γ : Ctx} {n : Nat} {K : SState → Prop} (hK : ∀ s, K s → Later Γ n s)
    {s : SState} {x₀ : VmState} {R : Array BitString} {x : VmState} (h : Here Γ x₀ R s x) (hw : wGetParam i Γ K K s) :
    Out x₀ R (ExceptT.run (VM.pushC7Param i) x) (fun _ y => Next Γ x₀ R n y) := by
  unfold VM.pushC7Param
  rw [run_get_bind]
  exact getParam_sound hK h hw

theorem myAddr_rule : Rule (.tonEnvOp .myAddr) (wGetParam 8) := by rule_start; exact c7Param hK h hw
theorem myCode_rule : Rule (.tonEnvOp .myCode) (wGetParam 10) := by rule_start; exact c7Param hK h hw
theorem incomingValue_rule : Rule (.tonEnvOp .incomingValue) (wGetParam 11) := by rule_start; exact c7Param hK h hw
theorem prevBlocks_rule : Rule (.tonEnvOp .prevBlocksInfoTuple) (wGetParam 13) := by rule_start; exact c7Param hK h hw
theorem storageFees_rule : Rule (.tonEnvOp .storageFees) (wGetParam 12) := by rule_start; exact c7Param hK h hw
theorem blockLt_rule : Rule (.tonEnvOp .blockLt) (wGetParam 4) := by rule_start; exact c7Param hK h hw
theorem lTime_rule : Rule (.tonEnvOp .lTime) (wGetParam 5) := by rule_start; exact c7Param hK h hw
theorem randSeed_rule : Rule (.tonEnvOp .randSeed) (wGetParam 6) := by rule_start; exact c7Param hK h hw

/-! ## Addresses -/

/-- `LDMSGADDR`: the address, then what follows it. -/
def wLdMsgAddr : Wp := fun Γ K _ s => popSliceK s.stack fun c b o r l =>
  ∀ rest : Slice, Slice.skipMessageAddr ⟨c, b + o, r⟩ Γ.gv = .ok rest →
    K (s.setStack (.slice rest.cell rest.bitPos 0 rest.refPos :: .slice (Slice.prefixCell ⟨c, b + o, r⟩ rest) 0 0 0 :: l))
theorem ldMsgAddr_rule : Rule (.tonEnvOp (.ldMsgAddr false)) wLdMsgAddr := by
  rule_start
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  rw [run_get_bind, show y.globalVersion = Γ.gv from hh.den.gv]
  cases e : Slice.skipMessageAddr ⟨c, b + o, r⟩ Γ.gv with
  | error e' =>
    have := Slice.skipMessageAddr_error e
    subst this
    exact hh.err' (e := .cellUnd) (by decide)
  | ok rest =>
    have hw := hw rest e
    refine Out.bind (Out.push hh (.slice (Slice.prefixCell ⟨c, b + o, r⟩ rest) 0 0 0) fun hh => ?_)
    refine Out.bind (Out.push hh (.slice rest.cell rest.bitPos 0 rest.refPos) fun hh => ?_)
    exact Out.pure (Here.next hh (hK _ (by last)))

/-- `REWRITESTDADDR`: a workchain and an address. -/
def wRewriteStd : Wp := fun _ K _ s => popK s.stack fun _ l => ∀ wc a : Int, K (s.setStack (.int a :: .int wc :: l))
theorem rewriteStdAddr_rule : Rule (.tonEnvOp (.rewriteStdAddr false)) wRewriteStd := by
  refine steps_rule (rewriteStdAddr_eq false) (Steps.rewriteStdAddr false) ?_
  rintro Γ K K' s hw s' ⟨s0, v, h, wc, a, rfl⟩
  obtain ⟨v1, l, e, rfl, _⟩ := denStack_push h
  unfold wRewriteStd at hw
  rw [e] at hw
  exact ⟨.int a :: .int wc :: l, rfl, Or.inl (hw wc a)⟩

/-! ## Amounts -/

/-- The length in bytes of an amount at the start of a slice. -/
def gramsLen (c : Cell) (p r : Nat) : Nat := bitsToNat (Slice.readBits ⟨c, p, r⟩ 4)

theorem Out.pushNum_bind {Γ : Ctx} {x₀ : VmState} {R : Array BitString} {s : SState} {x : VmState} (h : Here Γ x₀ R s x) (n : Int) (v : IntVal)
    (hv : v = .num n) {f : Unit → VM Unit} {Q : Unit → VmState → Prop}
    (k : ∀ y, Here Γ x₀ R (s.setStack (.int n :: s.stack)) y → Out x₀ R (ExceptT.run (f ()) y) Q) :
    Out x₀ R (ExceptT.run (VM.pushIntQuiet v false >>= f) x) Q := by
  subst hv
  exact Out.bind (Out.pushNum h n fun _ hh => k _ hh)

/-- `LDGRAMS`. -/
def wLdGrams : Wp := fun _ K _ s => popSliceK s.stack fun c b o r l =>
  b + (o + 4) ≤ c.bits.size → b + (o + 4) + gramsLen c (b + o) r * 8 ≤ c.bits.size →
    K (s.setStack (.slice c (b + (o + 4) + gramsLen c (b + o) r * 8) 0 r ::
      .int (Int.ofNat (bitsToNat (Slice.readBits ⟨c, b + (o + 4), r⟩ (gramsLen c (b + o) r * 8)))) :: l))
theorem ldGrams_rule : Rule (.tonEnvOp .ldGrams) wLdGrams := by
  rule_start
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  by_cases h4 : Slice.haveBits ⟨c, b + o, r⟩ 4 = true
  · have e : Slice.takeBitsAsNatCellUnd ⟨c, b + o, r⟩ 4 = .ok (gramsLen c (b + o) r, ⟨c, b + (o + 4), r⟩) := by
      rw [Slice.takeBitsAsNatCellUnd, if_pos h4]
      simp only [Slice.advanceBits, Nat.add_assoc]; rfl
    rw [e]
    refine Out.bind (Out.pure ?_)
    have h4' : b + (o + 4) ≤ c.bits.size := by simpa [Slice.haveBits, Nat.add_assoc] using h4
    refine Out.ite (fun hb => ?_) (fun _ => hh.err' (e := .cellUnd) (by decide))
    have hw := hw h4' (by simpa [Slice.haveBits] using hb)
    generalize hN : Int.ofNat (bitsToNat _) = N
    refine Out.pushNum_bind hh N _ rfl fun y hh => ?_
    subst hN
    exact Out.pushLast (K := K) hK hh (.slice c (b + (o + 4) + gramsLen c (b + o) r * 8) 0 r) rfl (by last)
  · have e : Slice.takeBitsAsNatCellUnd ⟨c, b + o, r⟩ 4 = .error .cellUnd := by
      rw [Slice.takeBitsAsNatCellUnd, if_neg h4]; rfl
    rw [e]
    exact hh.err' (e := .cellUnd) (by decide)

/-- The length in bytes of a number. -/
def bytesLen (n : Nat) : Nat := (natLenBits n + 7) / 8

/-- `STGRAMS`. -/
def wStGrams : Wp := fun _ K _ s => popIntK s.stack fun i l => popBuilderK l fun b l => match i with
  | .nan => True
  | .num n => 0 ≤ n → bytesLen n.toNat < 16 → b.canExtendBy (4 + bytesLen n.toNat * 8) = true →
    K (s.setStack (.builder (b.storeBits (natToBits (bytesLen n.toNat) 4 ++ natToBits n.toNat (bytesLen n.toNat * 8))) :: l))
theorem stGrams_rule : Rule (.tonEnvOp .stGrams) wStGrams := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popInt'
  intro i l y hw hh
  pop_next Out.popBuilder'
  intro b l y hw hh
  cases i with
  | nan => exact hh.err' (e := .rangeChk) (by decide)
  | num n =>
    refine Out.ite (fun _ => hh.err' (e := .rangeChk) (by decide)) (fun h0 => ?_)
    refine Out.bind (Out.pure ?_)
    refine Out.ite (fun _ => hh.err' (e := .rangeChk) (by decide)) (fun h1 => ?_)
    refine Out.bind (Out.pure ?_)
    refine Out.ite (fun _ => hh.err' (e := .cellOv) (by decide)) (fun h2 => ?_)
    refine Out.bind (Out.pure ?_)
    have h1 : (natLenBits n.toNat + 7) / 8 < 16 := by omega
    have hw := hw (by omega) h1 (by simpa [bytesLen] using h2)
    exact Out.pushLast (K := K) hK hh (.builder _) rfl (by last)

/-! ## Flags of missing values -/

/-- `NULLSWAPIF`, `NULLROTRIF`, ...: under the integer on top, `d` values lower, `n` nulls if it is zero (`neg`) or not. -/
def nullsK (n : Nat) (l : List SVal) (f : List SVal → Prop) : Prop := match n with
  | 0 => f l
  | n + 1 => nullsK n (.null :: l) f

def wNullSwap (cond : Bool) (cnt : Nat) : Wp := fun _ _ K' s => popFinK s.stack fun x l => match cond with
  | true => (x ≠ 0 → nullsK cnt l fun l => K' (s.setStack (.int x :: l))) ∧ (x = 0 → K' (s.setStack (.int x :: l)))
  | false => (x = 0 → nullsK cnt l fun l => K' (s.setStack (.int x :: l))) ∧ (x ≠ 0 → K' (s.setStack (.int x :: l)))

theorem nulls1 {cond : Bool} {Γ : Ctx} {n : Nat} {K' : SState → Prop} (hK' : ∀ s, K' s → Later Γ n s)
    {s : SState} {x₀ : VmState} {R : Array BitString} {x : VmState} (h : Here Γ x₀ R s x) (hw : ∃ K, wNullSwap cond 1 Γ K K' s) :
    Out x₀ R (ExceptT.run (VM.execNullSwapIf cond 0 1) x) (fun _ y => Next Γ x₀ R n y) := by
  obtain ⟨_, hw⟩ := hw
  unfold VM.execNullSwapIf
  rw [run_get_bind]
  refine Out.ite (fun _ => h.err' (e := .stkUnd) (by decide)) (fun _ => ?_)
  refine Out.bind (Out.pure ?_)
  pop_next Out.popFin'
  intro i l y hw hh
  have last' : ∀ {l' : List SVal} {y : VmState}, Here Γ x₀ R (s.setStack l') y → K' (s.setStack (.int i :: l')) →
      Out x₀ R (ExceptT.run (VM.push (.int (.num i))) y) (fun _ y => Next Γ x₀ R n y) := fun hh hw =>
    Out.pushLast (K := K') hK' hh (.int i) rfl (by last)
  unfold wNullSwap at hw
  have nul : ∀ {y : VmState}, Here Γ x₀ R (s.setStack l) y → K' (s.setStack (.int i :: .null :: l)) →
      Out x₀ R (ExceptT.run (VM.push .null >>= fun _ => VM.push (.int (.num i))) y) (fun _ y => Next Γ x₀ R n y) := by
    intro y hh hw
    refine Out.bind (Out.push hh .null fun hh => ?_)
    exact Out.pushLast (K := K') hK' hh (.int i) rfl (by last)
  simp only [Std.Range.forIn_eq_forIn_range', Std.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.range', List.forIn_cons, List.forIn_nil,
    bind_assoc, pure_bind]
  cases cond with
  | true =>
    simp only [if_true]
    refine Out.ite (fun hx => ?_) (fun hx => ?_)
    · exact nul hh (hw.1 (by simpa using hx))
    · exact last' hh (hw.2 (by simpa using hx))
  | false =>
    simp only [Bool.false_eq_true, if_false]
    refine Out.ite (fun hx => ?_) (fun hx => ?_)
    · exact nul hh (hw.1 (by simpa using hx))
    · exact last' hh (hw.2 (by simpa using hx))

theorem nullSwapIf_rule : Rule .nullSwapIf (wNullSwap true 1) := by rule_start; exact nulls1 hK' h ⟨_, hw⟩
theorem nullSwapIfNot_rule : Rule .nullSwapIfNot (wNullSwap false 1) := by rule_start; exact nulls1 hK' h ⟨_, hw⟩

end TvmLean.Engine
