import TvmLean.Proofs.Engine.RulesDict
import TvmLean.Proofs.Engine.RulesMsg
import TvmLean.Proofs.Exec.Spec.Fees
import TvmLean.Proofs.Exec.Spec.InMsgAny
import TvmLean.Proofs.Exec.FramedExtraBalance

/-!
# The engine: the fees by the configuration's prices

`GETGASFEE`, `GETSTORAGEFEE`, `GETFORWARDFEE` and the others of version 6: the arguments off the stack, some integer
on it. (What it is, a function of the prices in `c7`, is not said: any.)
-/

namespace TvmLean.Engine

open TvmLean Framed TvmLean.Spec

/-- `n` values off the stack, an integer on it. -/
def FeeOk (n : Nat) (s s' : Stack) : Prop :=
  match n with
  | 0 => ∃ i : Int, s' = s.push (.int (.num i))
  | n + 1 => ∃ (s0 : Stack) (a : Value), s = s0.push a ∧ FeeOk n s0 s'

theorem errReal_take (s : Slice) (n : Nat) : ErrReal (s.takeBitsAsNatCellUnd n) := by
  intro e h
  unfold Slice.takeBitsAsNatCellUnd at h
  split at h
  · cases h
  · cases h; decide

theorem errReal_parseMsg (s : Slice) : ErrReal (Fee.parseMsg s) := by
  unfold Fee.parseMsg
  repeat' first
    | exact ErrReal.pure _
    | exact ErrReal.throw (by decide)
    | refine ErrReal.bind (errReal_take _ _) fun _ => ?_
    | refine ErrReal.bind ?_ fun _ => ?_
    | refine ErrReal.ite ?_ ?_
    | split

theorem errReal_parseGas (s : Slice) : ErrReal (Fee.parseGas s) := by
  unfold Fee.parseGas
  repeat' first
    | exact ErrReal.pure _
    | exact ErrReal.throw (by decide)
    | refine ErrReal.bind (errReal_take _ _) fun _ => ?_
    | refine ErrReal.bind ?_ fun _ => ?_
    | refine ErrReal.ite ?_ ?_
    | split

/-- A closed computation of the VM. -/
theorem Steps.liftReal {α : Type} {x : Except Excno α} (h : ErrReal x) : Steps (liftM x : VM α) (fun _ s s' => s' = s) := by
  cases hx : x with
  | ok a => exact Steps.pure_end (fun _ => rfl)
  | error e => exact Steps.throw e (h e hx) _

theorem Steps.unpackedConfig : Steps VM.getUnpackedConfigTuple (fun _ s s' => s' = s) := by
  unfold VM.getUnpackedConfigTuple
  refine Steps.mono (Steps.bind Steps.get fun u => (?_ : Steps _ (fun _ s s' => s' = s))) ?_
  · repeat' first
      | exact Steps.throw _ (by decide) _
      | exact Steps.throw_bind (by decide)
      | exact Steps.pure_end (fun _ => rfl)
      | (rw [pure_bind])
      | split
  · rintro _ s s'' ⟨_, s1, h1, h2⟩
    rw [h2, h1]

theorem Steps.msgPrices (m : Bool) : Steps (Fee.getMsgPrices m) (fun _ s s' => s' = s) := by
  unfold Fee.getMsgPrices
  refine Steps.mono (Steps.bind Steps.unpackedConfig fun u => (?_ : Steps _ (fun _ s s' => s' = s))) ?_
  · dsimp only
    split
    · split
      · exact Steps.pure_end (fun _ => rfl)
      · rename_i e h
        exact Steps.throw _ (errReal_parseMsg _ _ h) _
    all_goals exact Steps.throw _ (by decide) _
  · rintro _ s s'' ⟨_, s1, h1, h2⟩
    rw [h2, h1]

theorem Steps.gasPrices (m : Bool) : Steps (Fee.getGasPrices m) (fun _ s s' => s' = s) := by
  unfold Fee.getGasPrices
  refine Steps.mono (Steps.bind Steps.unpackedConfig fun u => (?_ : Steps _ (fun _ s s' => s' = s))) ?_
  · dsimp only
    split
    · split
      · exact Steps.pure_end (fun _ => rfl)
      · rename_i e h
        exact Steps.throw _ (errReal_parseGas _ _ h) _
    all_goals exact Steps.throw _ (by decide) _
  · rintro _ s s'' ⟨_, s1, h1, h2⟩
    rw [h2, h1]

/-- The end of a fee: it pushes an integer. -/
theorem Steps.pushFee (i : Int) : Steps (VM.pushIntQuiet (.num i) false) (fun _ s s' => FeeOk 0 s s') :=
  Steps.pushIntQuiet_end fun _ => ⟨_, rfl⟩

/-- A pop, then the rest of a fee. -/
theorem Steps.popFee {α : Type} {m : VM α} {f : α → VM Unit} {n : Nat} (hm : Steps m (fun _ s s' => ∃ v, s = s'.push v))
    (hf : ∀ a, Steps (f a) (fun _ s s' => FeeOk n s s')) : Steps (m >>= f) (fun _ s s' => FeeOk (n + 1) s s') :=
  Steps.mono (Steps.bind hm hf) (by
    rintro _ s s'' ⟨_, s1, ⟨v, h1⟩, h2⟩
    exact ⟨s1, v, h1, h2⟩)

theorem Steps.keepFee {α : Type} {m : VM α} {f : α → VM Unit} {n : Nat} (hm : Steps m (fun _ s s' => s' = s))
    (hf : ∀ a, Steps (f a) (fun _ s s' => FeeOk n s s')) : Steps (m >>= f) (fun _ s s' => FeeOk n s s') :=
  Steps.mono (Steps.bind hm hf) (by
    rintro _ s s'' ⟨_, s1, h1, h2⟩
    rw [h1] at h2; exact h2)

theorem Steps.popBool : Steps VM.popBool (fun _ s s' => ∃ v, s = s'.push v) := by
  unfold VM.popBool
  refine Steps.mono (Steps.bind Steps.popInt' fun i => (?_ : Steps _ (fun _ s s' => s' = s))) ?_
  · cases i with
    | nan => exact Steps.throw _ (by decide) _
    | num n => exact Steps.pure_end (fun _ => rfl)
  · rintro _ s s'' ⟨_, s1, ⟨v, h1⟩, h2⟩
    exact ⟨v, by rw [h2]; exact h1⟩

theorem Steps.popFinite : Steps VM.popIntFinite (fun _ s s' => ∃ v, s = s'.push v) := by steps_pop

theorem errReal_take' (s : Slice) (n : Nat) : ErrReal (Fee.take s n) := by unfold Fee.take; exact errReal_take s n

theorem Steps.pushSmallFee (i : Int) : Steps (VM.pushSmallInt i) (fun _ s s' => FeeOk 0 s s') :=
  Steps.mono (Steps.push (.int (.num i))) fun _ _ _ h => ⟨i, h⟩

macro "steps_fee" : tactic => `(tactic| (
  dsimp only
  repeat' first
    | with_reducible exact Steps.pushFee _
    | with_reducible exact Steps.pushSmallFee _
    | with_reducible exact Steps.throw _ (by decide) _
    | with_reducible exact Steps.throw_bind (by decide)
    | with_reducible refine Steps.popFee (Steps.popNatUpTo _) fun _ => ?_
    | with_reducible refine Steps.popFee Steps.popBool fun _ => ?_
    | with_reducible refine Steps.popFee Steps.popFinite fun _ => ?_
    | with_reducible refine Steps.keepFee Steps.get fun _ => ?_
    | with_reducible refine Steps.keepFee (Steps.checkUnderflow _) fun _ => ?_
    | with_reducible refine Steps.keepFee (Steps.msgPrices _) fun _ => ?_
    | with_reducible refine Steps.keepFee (Steps.gasPrices _) fun _ => ?_
    | with_reducible refine Steps.keepFee Steps.unpackedConfig fun _ => ?_
    | with_reducible refine Steps.keepFee (Steps.liftReal (errReal_take' _ _)) fun _ => ?_
    | rw [pure_bind]
    | split
    | dsimp only))

theorem Steps.gasFee : Steps Fee.gasFeeProg (fun _ s s' => FeeOk 2 s s') := by unfold Fee.gasFeeProg; steps_fee
theorem Steps.gasFeeSimple : Steps Fee.gasFeeSimpleProg (fun _ s s' => FeeOk 2 s s') := by unfold Fee.gasFeeSimpleProg; steps_fee
theorem Steps.forwardFee : Steps Fee.forwardFeeProg (fun _ s s' => FeeOk 3 s s') := by unfold Fee.forwardFeeProg; steps_fee
theorem Steps.forwardFeeSimple : Steps Fee.forwardFeeSimpleProg (fun _ s s' => FeeOk 3 s s') := by unfold Fee.forwardFeeSimpleProg; steps_fee
theorem Steps.originalFwdFee : Steps Fee.originalFwdFeeProg (fun _ s s' => FeeOk 2 s s') := by unfold Fee.originalFwdFeeProg; steps_fee

theorem Steps.storageFee : Steps Fee.storageFeeProg (fun _ s s' => FeeOk 4 s s') := by unfold Fee.storageFeeProg; steps_fee

/-! ## The rules -/

def wFee (n : Nat) : Wp := fun _ K _ s => underK s.stack n fun l => ∀ i : Int, K (s.setStack (.int i :: l))

theorem feeOk_under {n : Nat} {l : List SVal} {s' : Stack} {f : List SVal → Prop} (h : FeeOk n (denStack l) s') (hw : underK l n f) :
    ∃ (l' : List SVal) (i : Int), s' = denStack (.int i :: l') ∧ f l' := by
  induction n generalizing l with
  | zero =>
    obtain ⟨i, h⟩ := h
    exact ⟨l, i, h, by simpa only [underK] using hw⟩
  | succ n ih =>
    obtain ⟨s0, a, h, hf⟩ := h
    obtain ⟨v, l', rfl, rfl, _⟩ := denStack_push h
    exact ih hf hw

theorem fee_rule {i : Instr} {m : VM Unit} {n : Nat} (e : ∀ x, ExceptT.run (execInstr i) x = ExceptT.run m x)
    (hm : Steps m (fun _ s s' => FeeOk n s s')) : Rule i (wFee n) := by
  refine steps_rule e hm ?_
  intro _ K K' s hw s' h
  obtain ⟨l', i, rfl, hf⟩ := feeOk_under h hw
  exact ⟨_, rfl, Or.inl (hf i)⟩

theorem getGasFee_rule : Rule (.tonEnvOp .getGasFee) (wFee 2) := fee_rule Spec.getGasFee Steps.gasFee
theorem getGasFeeSimple_rule : Rule (.tonEnvOp .getGasFeeSimple) (wFee 2) := fee_rule Spec.getGasFeeSimple Steps.gasFeeSimple
theorem getStorageFee_rule : Rule (.tonEnvOp .getStorageFee) (wFee 4) := fee_rule Spec.getStorageFee Steps.storageFee
theorem getForwardFee_rule : Rule (.tonEnvOp .getForwardFee) (wFee 3) := fee_rule Spec.getForwardFee Steps.forwardFee
theorem getForwardFeeSimple_rule : Rule (.tonEnvOp .getForwardFeeSimple) (wFee 3) := fee_rule Spec.getForwardFeeSimple Steps.forwardFeeSimple
theorem getOriginalFwdFee_rule : Rule (.tonEnvOp .getOriginalFwdFee) (wFee 2) := fee_rule Spec.getOriginalFwdFee Steps.originalFwdFee

theorem duePayment_rule : Rule (.tonEnvOp .duePayment) (wGetParam 15) := by
  rule_start
  first | exact c7Param hK h hw | exact getParam_sound hK h hw
theorem getPrecompiledGas_rule : Rule (.tonEnvOp .getPrecompiledGas) (wGetParam 16) := by
  rule_start
  first | exact c7Param hK h hw | exact getParam_sound hK h hw

/-- `INMSGPARAM`: the parameter of the message, a value of `c7`. -/
def wInMsgParam (i : Nat) : Wp := fun _ K _ s =>
  let c7 := (denList s.c7).toArray
  inMsgOk c7 i = true → K (s.setStack (.any (inMsgValue c7 i) :: s.stack))

theorem inMsgParam_rule (i : Nat) : Rule (.tonEnvOp (.inMsgParam i)) (wInMsgParam i) := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw
  rw [Spec.inMsgParam_any, show x.regs.c7 = (denList s.c7).toArray by rw [h.den.regs]; rfl]
  split
  · rename_i hok
    rw [← VM.run_push]
    exact Out.pushLast (K := K) hK h _ rfl (hw hok)
  · split
    · exact h.err' (e := .rangeChk) (by decide)
    · exact h.err' (e := .typeChk) (by decide)

/-- `RAWRESERVE`: the mode up to 31 (15 before version 4). -/
def wRawReserve : Wp := fun _ K _ s => popNatK s.stack 31 fun mode l => popFinK l fun x l =>
  0 ≤ x → (natLenBits x.toNat + 7) / 8 < 16 → K ((s.setStack l).setC5 (OutAction.reserve mode x.toNat s.c5))

theorem popNatK_le {l : List SVal} {a b : Nat} {f : Nat → List SVal → Prop} (hab : a ≤ b) (h : popNatK l b f) : popNatK l a f := by
  have hn : ∀ i l, natK i b (fun n => f n l) → natK i a (fun n => f n l) := by
    intro i l h
    match i with
    | .nan => trivial
    | .num (.ofNat n) => exact fun hn => h (Nat.le_trans hn hab)
    | .num (.negSucc _) => trivial
  unfold popNatK popIntK at h ⊢
  cases l with
  | nil => trivial
  | cons v l =>
    simp only at h ⊢
    unfold ivK at h ⊢
    cases v <;> first | exact hn _ _ h | exact ⟨fun n e => hn _ _ (h.1 n e), fun e => hn _ _ (h.2 e)⟩ | trivial

theorem rawReserve_rule : Rule (.tonEnvOp .rawReserve) wRawReserve := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  rw [run_get_bind]
  unfold wRawReserve at hw
  have hb : (if x.globalVersion ≥ 4 then 31 else 15) ≤ 31 := by split <;> decide
  refine Out.bind (Out.popNat' h rfl (popNatK_le hb hw) ?_)
  intro mode l y _ hw hh
  refine Out.bind (Out.popFin' hh (setStack_stack _) hw ?_)
  intro n l y hw hh
  rw [setStack_setStack] at hh
  by_cases h0 : n < 0
  · rw [if_pos h0]; exact Out.bind (hh.err' (e := .rangeChk) (by decide))
  rw [if_neg h0, pure_bind]
  by_cases h1 : (natLenBits n.toNat + 7) / 8 ≥ 16
  · rw [if_pos h1]; exact Out.bind (hh.err' (e := .cellOv) (by decide))
  rw [if_neg h1, pure_bind]
  split
  · exact Out.bind (hh.err' (e := .cellOv) (by decide))
  rw [pure_bind]
  refine Out.bind (Out.gas hh _ fun y hh => ?_)
  rw [run_get_bind]
  refine Out.bind (Out.newCell hh ?_)
  have e : y.regs.c5 = s.c5 := by rw [hh.den.regs, SState.regs, setStack_c5]
  rw [e]
  exact Here.next (hh.setC5 (OutAction.reserve mode n.toNat s.c5)) (hK _ (hw (by omega) (by omega)))

/-- An instruction of two finite integers (of an operand that is not one nothing is said) with an integer result. -/
def wFin2 (f : Int → Int → Int) : Wp := fun _ K _ s => popK s.stack fun v l => finK v fun b => popK l fun v l => finK v fun a =>
  Fits (f a b) → K (s.setStack (.int (f a b) :: l))

theorem finK_pop {l : List SVal} {f : Int → List SVal → Prop} (h : popK l fun v l => finK v fun a => f a l) :
    popIntK l fun i l => ∃ a, i = .num a ∧ f a l := by
  cases l with
  | nil => trivial
  | cons v l => exact finK_ivK h

theorem fin2_rule {i : Instr} (f : Int → Int → Int) (g : IntVal → IntVal → VM Unit)
    (e : ∀ x, ExceptT.run (execInstr i) x = ExceptT.run (VM.checkUnderflow 2 >>= fun _ => VM.popInt >>= fun y => VM.popInt >>= fun x => g x y) x)
    (e1 : ∀ a b, g (.num a) (.num b) = VM.pushIntQuiet (.num (f a b)) false) : Rule i (wFin2 f) := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw
  rw [e]
  refine Out.bind (Out.checkUnderflow h ?_)
  refine Out.bind (Out.popInt' h rfl (finK_pop hw) ?_)
  rintro i l y ⟨b, rfl, hw⟩ hh
  refine Out.bind (Out.popInt' hh (setStack_stack _) (finK_pop hw) ?_)
  rintro i l y ⟨a, rfl, hw⟩ hh
  rw [setStack_setStack] at hh
  rw [e1]
  refine Out.intLast (K := K) hK hh ?_
  intro hf
  simp only [setStack_setStack, setStack_stack]
  exact hw hf

/-- `MULRSHIFT#`, `MULMODPOW2#` with the rounding `r`. -/
theorem mulShrConst_rule (r : Int) (hr : (r == 2) = false) (z : Nat) :
    Rule (.mulShrModConst 1 r z) (wFin2 fun a b => rshiftPow2Round (a * b) z r) := by
  refine fin2_rule _ ?f (fun x => ?h) ?a
  case h => (vm_open; simp only [hr, Bool.or_false]; rfl)
  case a => (intro a b; rfl)
theorem mulModPow2Const_rule (r : Int) (hr : (r == 2) = false) (z : Nat) :
    Rule (.mulShrModConst 2 r z) (wFin2 fun a b => modPow2Round (a * b) z r) := by
  refine fin2_rule _ ?f (fun x => ?h) ?a
  case h => (vm_open; simp only [hr, Bool.or_false]; rfl)
  case a => (intro a b; rfl)

end TvmLean.Engine
