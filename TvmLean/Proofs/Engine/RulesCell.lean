import TvmLean.Proofs.Engine.RulesInt
import TvmLean.Proofs.Exec.Spec.Cell
import TvmLean.Proofs.Exec.Spec.CellRest
import TvmLean.Proofs.Exec.Spec.CellExt
import TvmLean.Proofs.Exec.Spec.CellLoad
import TvmLean.Proofs.Exec.Spec.TonEnv
import TvmLean.Proofs.Exec.Spec.Crypto
import TvmLean.Proofs.Exec.Spec.CryptoCheck
import TvmLean.Proofs.Exec.Spec.SendMsg
import TvmLean.Proofs.Exec.Spec.Actions
import TvmLean.Proofs.Exec.Spec.Ctr

/-!
# The engine: rules of cells, slices, builders, of the registers, of messages
-/

namespace TvmLean.Engine

open TvmLean Framed

section
variable {Γ : Ctx} {x₀ : VmState} {R : Array BitString} {s : SState} {x : VmState} {n : Nat} {K : SState → Prop}

/-- The stack after a handler's pops and pushes, written out. -/
theorem Out.stackLast (hK : ∀ s, K s → Later Γ n s) (h : Here Γ x₀ R s x) {l : List SVal} {st : Stack} (e : st = denStack l)
    (hw : K (s.setStack l)) : Out x₀ R (.ok (), { x with stack := st }) (fun _ y => Next Γ x₀ R n y) := by
  subst e
  exact Here.next (h.setStack l) (hK _ hw)

/-- `VM.popNatUpTo`. -/
def natK (i : IntVal) (max : Nat) (f : Nat → Prop) : Prop :=
  match i with
  | .nan => True
  | .num n => match n with
    | .ofNat n => n ≤ max → f n
    | .negSucc _ => True

theorem natK_num {n : Int} {max : Nat} {f : Nat → Prop} (h : natK (.num n) max f) (h0 : 0 ≤ n) (h1 : n.toNat ≤ max) : f n.toNat := by
  unfold natK at h
  simp only at h
  split at h
  · exact h h1
  · omega

end

/-- The next pop of a handler: `h` the state, `hw` what is left to prove. -/
macro "pop_next " t:term : tactic => `(tactic| refine Out.bind ($t (by assumption) (by first | exact setStack_stack _ | rfl) (by assumption) ?_))

section
variable {Γ : Ctx} {x₀ : VmState} {R : Array BitString} {s : SState} {x : VmState} {n : Nat}

theorem Out.popInt' {l : List SVal} {F : IntVal → List SVal → Prop} (h : Here Γ x₀ R s x) (hl : s.stack = l) (hw : popIntK l F)
    {Q : IntVal → VmState → Prop} (k : ∀ i l y, F i l → Here Γ x₀ R (s.setStack l) y → Q i y) :
    Out x₀ R (ExceptT.run VM.popInt x) Q := Out.popInt h (hl ▸ hw) fun i l h1 h2 => k i l _ h1 h2
theorem Out.popCell' {l : List SVal} {F : Cell → List SVal → Prop} (h : Here Γ x₀ R s x) (hl : s.stack = l) (hw : popCellK l F)
    {Q : Cell → VmState → Prop} (k : ∀ i l y, F i l → Here Γ x₀ R (s.setStack l) y → Q i y) :
    Out x₀ R (ExceptT.run VM.popCell x) Q := Out.popCell h (hl ▸ hw) fun i l h1 h2 => k i l _ h1 h2
theorem Out.popSlice' {l : List SVal} {F : Cell → Nat → Nat → Nat → List SVal → Prop} (h : Here Γ x₀ R s x) (hl : s.stack = l) (hw : popSliceK l F)
    {Q : Slice → VmState → Prop} (k : ∀ c b o r l y, F c b o r l → Here Γ x₀ R (s.setStack l) y → Q ⟨c, b + o, r⟩ y) :
    Out x₀ R (ExceptT.run VM.popSlice x) Q := Out.popSlice h (hl ▸ hw) fun c b o r l h1 h2 => k c b o r l _ h1 h2
theorem Out.popBuilder' {l : List SVal} {F : Builder → List SVal → Prop} (h : Here Γ x₀ R s x) (hl : s.stack = l) (hw : popBuilderK l F)
    {Q : Builder → VmState → Prop} (k : ∀ i l y, F i l → Here Γ x₀ R (s.setStack l) y → Q i y) :
    Out x₀ R (ExceptT.run VM.popBuilder x) Q := Out.popBuilder h (hl ▸ hw) fun i l h1 h2 => k i l _ h1 h2
theorem Out.popCont' {l : List SVal} {F : SCont → List SVal → Prop} (h : Here Γ x₀ R s x) (hl : s.stack = l) (hw : popContK l F)
    {Q : Continuation → VmState → Prop} (k : ∀ (i : SCont) l y, F i l → Here Γ x₀ R (s.setStack l) y → Q i.den y) :
    Out x₀ R (ExceptT.run VM.popCont x) Q := Out.popCont h (hl ▸ hw) fun i l h1 h2 => k i l _ h1 h2
theorem Out.popBool' {l : List SVal} {F : (p : Prop) → Decidable p → List SVal → Prop} (h : Here Γ x₀ R s x) (hl : s.stack = l)
    (hw : popBoolK l F) {Q : Bool → VmState → Prop}
    (k : ∀ (p : Prop) (d : Decidable p) l y, F p d l → Here Γ x₀ R (s.setStack l) y → Q (@decide p d) y) :
    Out x₀ R (ExceptT.run VM.popBool x) Q := Out.popBool h (hl ▸ hw) fun p d l h1 h2 => k p d l _ h1 h2
theorem Out.pop' {l : List SVal} {F : SVal → List SVal → Prop} (h : Here Γ x₀ R s x) (hl : s.stack = l) (hw : popK l F)
    {Q : Value → VmState → Prop} (k : ∀ (i : SVal) l y, F i l → Here Γ x₀ R (s.setStack l) y → Q i.den y) :
    Out x₀ R (ExceptT.run VM.pop x) Q := Out.pop h (hl ▸ hw) fun i l h1 h2 => k i l _ h1 h2

/-- `VM.popNatUpTo`. -/
def popNatK (l : List SVal) (max : Nat) (f : Nat → List SVal → Prop) : Prop := popIntK l fun i l => natK i max fun n => f n l

theorem Out.popNat' {max : Nat} {l : List SVal} {F : Nat → List SVal → Prop} (h : Here Γ x₀ R s x) (hl : s.stack = l) (hw : popNatK l max F)
    {Q : Nat → VmState → Prop} (k : ∀ i l y, i ≤ max → F i l → Here Γ x₀ R (s.setStack l) y → Q i y) :
    Out x₀ R (ExceptT.run (VM.popNatUpTo max) x) Q := by
  unfold VM.popNatUpTo
  refine Out.bind (Out.popInt' h hl hw ?_)
  intro i l y hw hh
  cases i with
  | nan => exact hh.err' (e := .rangeChk) (by decide)
  | num n =>
    simp only
    by_cases h0 : n < 0
    · rw [if_pos h0]; exact hh.err' (e := .rangeChk) (by decide)
    · rw [if_neg h0]
      by_cases h1 : n.toNat > max
      · rw [if_pos h1]; exact hh.err' (e := .rangeChk) (by decide)
      · rw [if_neg h1]
        exact k _ l y (by omega) (natK_num hw (by omega) (by omega)) hh

/-- Gas charged. -/
theorem Out.gas (h : Here Γ x₀ R s x) (a : Int) {Q : Unit → VmState → Prop} (k : ∀ y, Here Γ x₀ R s y → Q () y) :
    Out x₀ R (ExceptT.run (modify fun st : VmState => st.consumeGas a : VM Unit) x) Q := k _ (h.gas _)

/-- The depth of a new cell checked: out of gas, if its charge exhausted the gas, or too deep. -/
theorem Out.newCell (h : Here Γ x₀ R s x) {refs : Array Cell} {Q : Unit → VmState → Prop} (k : Q () x) :
    Out x₀ R (ExceptT.run (VM.checkNewCellDepth refs) x) Q := by
  rw [VM.run_checkNewCellDepth]
  split
  · exact k
  · split
    · exact h.err' (e := .outOfGas) (by decide)
    · exact h.err' (e := .cellOv) (by decide)

end

/-! ## Loads -/

/-- `LDU n`. -/
def wLdu (k : Nat) : Wp := fun _ K _ s => match k with
  | 0 => False
  | _ => popSliceK s.stack fun c b o r l => b + (o + k) ≤ c.bits.size →
    K (s.setStack (.slice c b (o + k) r :: .int (Int.ofNat (bitsToNat (Slice.readBits ⟨c, b + o, r⟩ k))) :: l))

theorem ldu_rule (k : Nat) : Rule (.ldu k) (wLdu k) := by
  rule_start
  cases k with
  | zero => exact hw.elim
  | succ k =>
    rw [if_neg (by simp)]
    refine Out.bind (Out.pure ?_)
    pop_next Out.popSlice'
    intro c b o r l y hw hh
    refine Out.ite (fun hb => ?_) (fun _ => hh.err' (by decide))
    have hb : b + (o + (k + 1)) ≤ c.bits.size := by simpa [Slice.haveBits, Nat.add_assoc] using hb
    refine Out.bind (Out.push hh (.int (Int.ofNat (bitsToNat (Slice.readBits ⟨c, b + o, r⟩ (k + 1))))) fun hh => ?_)
    exact Out.pushLast (K := K) hK hh (.slice c b (o + (k + 1)) r) (by simp only [SVal.den, Slice.advanceBits, Nat.add_assoc]) (by simpa only [setStack_setStack, setStack_stack] using hw hb)

/-- `LDREF`. -/
def wLdref : Wp := fun _ K _ s => popSliceK s.stack fun c b o r l => r + 1 ≤ c.refs.size →
  K (s.setStack (.slice c b o (r + 1) :: .cell c.refs[r]! :: l))

theorem ldref_rule : Rule .ldref wLdref := by
  rule_start
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  refine Out.ite (fun hb => ?_) (fun _ => hh.err' (by decide))
  have hb : r + 1 ≤ c.refs.size := by simpa [Slice.haveRefs] using hb
  refine Out.bind (Out.push hh (.cell c.refs[r]!) fun hh => ?_)
  exact Out.pushLast (K := K) hK hh (.slice c b o (r + 1)) rfl (by simpa only [setStack_setStack, setStack_stack] using hw hb)

/-- `CTOS`. -/
def wCtos : Wp := fun Γ K _ s => popCellK s.stack fun c l => ∀ c', Loaded Γ.libs Γ.gv c c' → K (s.setStack (.slice c' 0 0 0 :: l))

theorem ctos_rule : Rule .ctos wCtos := by
  rule_start
  pop_next Out.popCell'
  intro c l y hw hh
  refine Out.bind (Out.loadAny hh c fun c' y hl hh => ?_)
  exact Out.pushLast (K := K) hK hh (.slice c' 0 0 0) rfl (by simpa only [setStack_setStack, setStack_stack] using hw c' hl)

/-- `ENDS`. -/
def wEnds : Wp := fun _ K _ s => popSliceK s.stack fun c b o r l => (c.bits.size ≤ b + o ∧ c.refs.size ≤ r) → K (s.setStack l)

theorem ends_rule : Rule .ends wEnds := by
  rule_start
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  refine Out.ite (fun hb => ?_) (fun _ => hh.err' (by decide))
  refine Out.pure (hh.next (hK _ (hw ?_)))
  simpa [Slice.bitsRemaining, Slice.refsRemaining, Nat.sub_eq_zero_iff_le] using hb

/-- `SREFS`. -/
def wSrefs : Wp := fun _ K _ s => popSliceK s.stack fun c _ _ r l => K (s.setStack (.int (Int.ofNat (c.refs.size - r)) :: l))

theorem srefs_rule : Rule .srefs wSrefs := by
  rule_start
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  exact Out.smallLast (K := K) hK hh (.int (Int.ofNat (c.refs.size - r))) rfl (by simpa only [setStack_setStack, setStack_stack] using hw)

/-! ## Builders -/

def wNewc : Wp := fun _ K _ s => K (s.setStack (.builder Builder.empty :: s.stack))
theorem newc_rule : Rule .newc wNewc := by
  rule_start
  exact Out.pushLast (K := K) hK h (.builder Builder.empty) rfl hw

/-- What is left at the end of a rule: `hw` with the stack set at once. -/
macro "last" : tactic => `(tactic| (simp only [setStack_setStack, setStack_stack]; assumption))

/-- `ENDC`. -/
def wEndc : Wp := fun _ K _ s => popBuilderK s.stack fun b l => K (s.setStack (.cell b.finalize :: l))
theorem endc_rule : Rule .endc wEndc := by
  rule_start
  pop_next Out.popBuilder'
  intro b l y hw hh
  refine Out.bind (Out.gas hh _ fun y hh => ?_)
  refine Out.bind (Out.newCell hh ?_)
  exact Out.pushLast (K := K) hK hh (.cell b.finalize) rfl (by last)

/-- `STU n`. -/
def wStu (k : Nat) : Wp := fun _ K _ s => match k with
  | 0 => False
  | _ => popBuilderK s.stack fun b l => popIntK l fun i l => match i with
    | .nan => True
    | .num n => (b.bits.size + k ≤ 1023 ∧ b.refs.size ≤ 4) → (0 ≤ n ∧ n < 2 ^ k) →
      K (s.setStack (.builder (b.storeBits (natToBits n.toNat k)) :: l))

theorem intPow2_eq (k : Nat) : intPow2 k = 2 ^ k := rfl

theorem stu_rule (k : Nat) : Rule (.stu k) (wStu k) := by
  rule_start
  cases k with
  | zero => exact hw.elim
  | succ k =>
    rw [if_neg (by simp)]
    refine Out.bind (Out.pure ?_)
    refine Out.bind (Out.checkUnderflow h ?_)
    pop_next Out.popBuilder'
    intro b l y hw hh
    pop_next Out.popInt'
    intro i l y hw hh
    refine Out.ite (fun _ => hh.err' (e := .cellOv) (by decide)) (fun hb => ?_)
    refine Out.bind (Out.pure ?_)
    cases i with
    | nan => exact hh.err' (e := .rangeChk) (by decide)
    | num n =>
      refine Out.ite (fun _ => hh.err' (e := .rangeChk) (by decide)) (fun hn => ?_)
      refine Out.bind (Out.pure ?_)
      have hb : b.bits.size + (k + 1) ≤ 1023 ∧ b.refs.size ≤ 4 := by simpa [Builder.canExtendBy] using hb
      have hn : 0 ≤ n ∧ n < 2 ^ (k + 1) := by
        rw [intPow2_eq] at hn
        simp only [decide_eq_true_eq] at hn
        omega
      have hw := hw hb hn
      exact Out.pushLast (K := K) hK hh (.builder _) rfl (by last)

/-! ## The environment -/

def wAccept : Wp := fun _ K _ s => K s
theorem accept_rule : Rule (.tonEnvOp .accept) wAccept := by
  rule_start
  exact Here.next (h.gas _) (hK _ hw)

theorem setcp0_rule : Rule (.setcp 0) wAccept := by
  rule_start
  rw [if_pos trivial]
  exact Here.next (h.same rfl rfl rfl h.den.cp.symm rfl rfl rfl rfl rfl rfl rfl) (hK _ hw)

def wDictPushConst (d : Cell) (k : Nat) : Wp := fun _ K _ s => K (s.setStack (.int (Int.ofNat k) :: .cell d :: s.stack))
theorem dictPushConst_rule (d : Cell) (k : Nat) : Rule (.dictPushConst d k) (wDictPushConst d k) := by
  rule_start
  refine Out.bind (Out.push h (.cell d) fun hh => ?_)
  exact Out.smallLast (K := K) hK hh (.int (Int.ofNat k)) rfl (by last)

/-! ## Registers -/

/-- `PUSH c4`, `PUSH c5`. -/
def wPushCtr (k : Nat) : Wp := fun _ K _ s => match k with
  | 4 => K (s.setStack (.cell s.c4 :: s.stack))
  | 5 => K (s.setStack (.cell s.c5 :: s.stack))
  | 0 => K (s.setStack (.cont s.c0 :: s.stack))
  | 1 => K (s.setStack (.cont s.c1 :: s.stack))
  | 3 => K (s.setStack (.cont s.c3 :: s.stack))
  | 7 => K (s.setStack (.tuple s.c7 :: s.stack))
  | _ => False

theorem pushCtr_rule (k : Nat) : Rule (.pushCtr k) (wPushCtr k) := by
  rule_start
  have hr := h.den.regs
  unfold wPushCtr at hw
  split at hw
  · refine Out.pushLast (K := K) hK h (.cell s.c4) ?_ hw
    rw [hr]; rfl
  · refine Out.pushLast (K := K) hK h (.cell s.c5) ?_ hw
    rw [hr]; rfl
  · refine Out.pushLast (K := K) hK h (.cont s.c0) ?_ hw
    rw [hr]; rfl
  · refine Out.pushLast (K := K) hK h (.cont s.c1) ?_ hw
    rw [hr]; rfl
  · refine Out.pushLast (K := K) hK h (.cont s.c3) ?_ hw
    rw [hr]; rfl
  · refine Out.pushLast (K := K) hK h (.tuple s.c7) ?_ hw
    rw [hr]; rfl
  · exact hw.elim

/-- `POP c0`, `POP c3`, `POP c4`, `POP c5`: the code that a call by a number runs in (`c3`) may be another from then on. -/
def wPopCtr (k : Nat) : Wp := fun _ K _ s => match k with
  | 0 => popContK s.stack fun c l => K ((s.setStack l).setC0 c)
  | 3 => popContK s.stack fun c l => K ((s.setStack l).setC3 c)
  | 4 => popCellK s.stack fun c l => K ((s.setStack l).setC4 c)
  | 5 => popCellK s.stack fun c l => K ((s.setStack l).setC5 c)
  | _ => False

/-- `VM.pop` where a cell is asked for by what follows. -/
theorem Out.popAsCell {Γ : Ctx} {x₀ : VmState} {R : Array BitString} {s : SState} {x : VmState} {f : Value → VM Unit}
    {Q : Unit → VmState → Prop} {F : Cell → List SVal → Prop} (h : Here Γ x₀ R s x) (hw : popCellK s.stack F)
    (hf : ∀ v y, (∀ c, v ≠ .cell c) → ExceptT.run (f v) y = (.error .typeChk, y))
    (k : ∀ c l y, F c l → Here Γ x₀ R (s.setStack l) y → Out x₀ R (ExceptT.run (f (.cell c)) y) Q) :
    Out x₀ R (ExceptT.run (VM.pop >>= f) x) Q := by
  refine Out.bind (Out.pop h (F := fun v l => popCellK (v :: l) F) (by unfold popCellK at hw ⊢; exact hw) ?_)
  intro v l hw hh
  have he : (∀ c, v.den ≠ .cell c) → Out x₀ R (ExceptT.run (f v.den) { x with stack := denStack l }) Q := fun hv => by
    rw [hf _ _ hv]; exact hh.err' (e := .typeChk) (by decide)
  cases v with
  | cell c => exact k c l _ hw hh
  | maybe o => cases o with
    | none => exact he (by intro c; simp [SVal.den])
    | some c => exact k c l _ (hw c rfl) hh
  | any v => cases v with
    | cell c => exact k c l _ (hw c rfl) hh
    | _ => exact he (by intro c; simp [SVal.den])
  | _ => exact he (by intro c; simp [SVal.den])

/-- `VM.pop` where a continuation is asked for by what follows. -/
theorem Out.popAsCont {Γ : Ctx} {x₀ : VmState} {R : Array BitString} {s : SState} {x : VmState} {f : Value → VM Unit}
    {Q : Unit → VmState → Prop} {F : SCont → List SVal → Prop} (h : Here Γ x₀ R s x) (hw : popContK s.stack F)
    (hf : ∀ v y, (∀ c, v ≠ .cont c) → ExceptT.run (f v) y = (.error .typeChk, y))
    (k : ∀ (c : SCont) l y, F c l → Here Γ x₀ R (s.setStack l) y → Out x₀ R (ExceptT.run (f (.cont c.den)) y) Q) :
    Out x₀ R (ExceptT.run (VM.pop >>= f) x) Q := by
  refine Out.bind (Out.pop h (F := fun v l => popContK (v :: l) F) (by unfold popContK at hw ⊢; exact hw) ?_)
  intro v l hw hh
  have he : (∀ c, v.den ≠ .cont c) → Out x₀ R (ExceptT.run (f v.den) { x with stack := denStack l }) Q := fun hv => by
    rw [hf _ _ hv]; exact hh.err' (e := .typeChk) (by decide)
  cases v with
  | cont c => exact k c l _ hw hh
  | maybe o => cases o <;> exact he (by intro c; simp [SVal.den])
  | any v => cases v with
    | cont c => exact k (.any c) l _ (hw c rfl) hh
    | _ => exact he (by intro c; simp [SVal.den])
  | _ => exact he (by intro c; simp [SVal.den])

theorem popCtr_rule (k : Nat) : Rule (.popCtr k) (wPopCtr k) := by
  rule_start
  unfold wPopCtr at hw
  split at hw
  · refine Out.popAsCont h hw ?_ ?_
    · intro v y hv
      cases v <;> first | exact absurd rfl (hv _) | rfl
    · intro c l y hw hh
      exact Here.next (hh.setC0 c) (hK _ hw)
  · refine Out.popAsCont h hw ?_ ?_
    · intro v y hv
      cases v <;> first | exact absurd rfl (hv _) | rfl
    · intro c l y hw hh
      exact Here.next (hh.setC3 c) (hK _ hw)
  · refine Out.popAsCell h hw ?_ ?_
    · intro v y hv
      cases v <;> first | exact absurd rfl (hv _) | rfl
    · intro c l y hw hh
      exact Here.next (hh.setC4 c) (hK _ hw)
  · refine Out.popAsCell h hw ?_ ?_
    · intro v y hv
      cases v <;> first | exact absurd rfl (hv _) | rfl
    · intro c l y hw hh
      exact Here.next (hh.setC5 c) (hK _ hw)
  · exact hw.elim

/-! ## Exceptions -/

/-- `THROWIF`, `THROWIFNOT`: a condition `q` that holds of the truth of the top where the exception is thrown. -/
def wThrowIf (neg : Bool) (e : Int) : Wp := fun _ K K' s => popBoolK s.stack fun p _ l =>
  match decide (2 ≤ e) with
  | true => match neg with
    | false => ¬p → K (s.setStack l)
    | true => p → K (s.setStack l)
  | false => match neg with
    | false => (p → K' ((s.setStack l).thrown e)) ∧ (¬p → K' (s.setStack l))
    | true => (¬p → K' ((s.setStack l).thrown e)) ∧ (p → K' (s.setStack l))

theorem throwIf_sound {neg : Bool} {e : Int} {Γ : Ctx} {n : Nat} {K K' : SState → Prop} (hK : ∀ s, K s → Later Γ n s)
    (hK' : ∀ s, K' s → Later Γ n s) {s : SState} (hH : s.Handled Γ n) {x₀ : VmState} {R : Array BitString} {x : VmState} (h : Here Γ x₀ R s x)
    (hw : wThrowIf neg e Γ K K' s) :
    Out x₀ R (ExceptT.run (VM.popBool >>= fun b => if b = neg then pure () else VM.throwToHandler fun st => st.throwException e) x)
      (fun _ y => Next Γ x₀ R n y) := by
  refine Out.bind (Out.popBool h hw ?_)
  intro p d l hw hh
  have ht : 2 ≤ e → ∀ K : SState → Prop, throwK e K (s.setStack l) := fun he K => by
    unfold throwK; rw [decide_eq_true he]; trivial
  have ht' : ¬2 ≤ e → ∀ {K : SState → Prop}, K ((s.setStack l).thrown e) → throwK e K (s.setStack l) := fun he K h => by
    unfold throwK; rw [decide_eq_false he]; exact h
  by_cases he : 2 ≤ e
  · rw [decide_eq_true he] at hw
    cases neg with
    | false =>
      refine Out.ite (fun hp => Out.pure (hh.next (hK _ (hw (by simpa using hp))))) (fun _ => Out.throwToHandler hK (hH.setStack l) hh (ht he K))
    | true =>
      refine Out.ite (fun hp => Out.pure (hh.next (hK _ (hw (by simpa using hp))))) (fun _ => Out.throwToHandler hK (hH.setStack l) hh (ht he K))
  · rw [decide_eq_false he] at hw
    cases neg with
    | false =>
      refine Out.ite (fun hp => Out.pure (hh.next (hK' _ (hw.2 (by simpa using hp)))))
        (fun hp => Out.throwToHandler hK' (hH.setStack l) hh (ht' he (hw.1 (by simpa using hp))))
    | true =>
      refine Out.ite (fun hp => Out.pure (hh.next (hK' _ (hw.2 (by simpa using hp)))))
        (fun hp => Out.throwToHandler hK' (hH.setStack l) hh (ht' he (hw.1 (by simpa using hp))))

theorem throwIfNot_rule (e : Int) : Rule (.throwIfNot e) (wThrowIf true e) := by
  rule_start
  exact throwIf_sound hK hK' hH h hw

theorem throwIf_rule (e : Int) : Rule (.throwIf e) (wThrowIf false e) := by
  rule_start
  have := throwIf_sound hK hK' hH h hw
  have e2 : (fun b : Bool => if b = false then (pure () : VM Unit) else VM.throwToHandler fun st => st.throwException e) =
      fun b => if b = true then (VM.throwToHandler fun st => st.throwException e) else pure () := by
    funext b; cases b <;> rfl
  rw [e2] at this
  exact this

/-- `THROW`. -/
def wThrow (e : Int) : Wp := fun _ K _ s => throwK e K s
theorem throw_rule (e : Int) : Rule (.throw e) (wThrow e) := by
  rule_start
  exact Out.throwToHandler hK hH h hw

/-- An exception with an argument, of a number the code gives. -/
theorem Out.throwArgToHandler {Γ : Ctx} {x₀ : VmState} {R : Array BitString} {s : SState} {x : VmState} {n : Nat} (h : Here Γ x₀ R s x)
    (hH : s.Handled Γ n) {e : Int} (he : 2 ≤ e ∧ e ≤ 65535) (v : SVal) :
    Out x₀ R (ExceptT.run (VM.throwToHandler fun st => st.throwExceptionArg e v.den) x) (fun _ y => Next Γ x₀ R n y) :=
  Out.raised h e v (later_raised hH he.1 (Or.inr he.2))

/-- `THROWARG` with an exception number from 2 on. -/
def wThrowArg (e : Int) : Wp := fun _ _ _ s => match decide (2 ≤ e ∧ e ≤ 65535) with
  | true => match Nat.blt s.ch 8 with
    | true => True
    | false => False
  | false => False

theorem throwArg_rule (e : Int) : Rule (.throwArg e) (wThrowArg e) := by
  rule_start
  unfold wThrowArg at hw
  by_cases he : 2 ≤ e ∧ e ≤ 65535
  case neg => rw [decide_eq_false he] at hw; exact hw.elim
  rw [decide_eq_true he] at hw
  simp only at hw
  split at hw
  · rename_i hch
    have hch : s.ch < 8 := Nat.le_of_ble_eq_true hch
    refine Out.bind (Out.pop (F := fun _ _ => True) h (by unfold popK; split <;> trivial) ?_)
    intro v l _ hh
    exact Out.throwArgToHandler hh (hH.setStack _) he v
  · exact hw.elim

/-! ## Messages, signatures, hashes, the slice of so many bits -/

def wSendRawMsg : Wp := fun _ K _ s => popNatK s.stack 255 fun mode l => popCellK l fun msg l =>
  K ((s.setStack l).setC5 (OutAction.sendMsg mode s.c5 msg))

theorem setStack_c5 (s : SState) (l : List SVal) : (s.setStack l).c5 = s.c5 := by cases s; rfl

theorem sendRawMsg_rule : Rule (.tonEnvOp .sendRawMsg) wSendRawMsg := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popNat'
  intro mode l y _ hw hh
  pop_next Out.popCell'
  intro msg l y hw hh
  refine Out.bind (Out.gas hh _ fun y hh => ?_)
  rw [run_get_bind]
  refine Out.bind (Out.newCell hh ?_)
  rw [setStack_setStack] at hh
  have e : y.regs.c5 = s.c5 := by rw [hh.den.regs, SState.regs, setStack_c5]
  rw [e]
  exact Here.next (hh.setC5 (OutAction.sendMsg mode s.c5 msg)) (hK _ hw)

/-- `CHKSIGNU`. -/
def wChkSignU : Wp := fun Γ K _ s => popIntK s.stack fun k l => popSliceK l fun c b o r l => popIntK l fun h l => numsK h k fun h k =>
  0 ≤ h → 0 ≤ k → b + (o + 512) ≤ c.bits.size →
    K (s.setStack (.flag (TvmLean.chkSignU Γ.gv h.toNat k.toNat (Slice.readBits ⟨c, b + o, r⟩ 512) = true) inferInstance :: l))

/-- `HASHSU`. -/
def wHashSU : Wp := fun _ K _ s => popSliceK s.stack fun c b o r l =>
  Fits (Int.ofNat (cellHash (Slice.toCellRemaining ⟨c, b + o, r⟩))) → K (s.setStack (.int (Int.ofNat (cellHash (Slice.toCellRemaining ⟨c, b + o, r⟩))) :: l))

theorem hashSU_rule : Rule (.cryptoOp .hashSU) wHashSU := by
  rule_start
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  refine Out.bind (Out.gas hh _ fun y hh => ?_)
  refine Out.bind (Out.newCell hh ?_)
  have e : ∀ c : Cell, IntVal.num (Int.ofNat (bytesToNatBE c.hashBytes)) = .num (Int.ofNat (cellHash c)) := fun c => by rw [cellHash_eq]
  rw [e]
  refine Out.intLast (K := K) hK hh ?_
  intro hf
  simp only [setStack_setStack, setStack_stack]
  exact hw hf

/-- `LDSLICEX`, `PLDSLICEX`. -/
def wLoadSliceX (prefetch : Bool) : Wp := fun _ K _ s => popNatK s.stack 1023 fun k l => popSliceK l fun c b o r l =>
  b + (o + k) ≤ c.bits.size → match prefetch with
    | true => K (s.setStack (.slice (Cell.mkOrdinary (Slice.readBits ⟨c, b + o, r⟩ k) #[]) 0 0 0 :: l))
    | false => K (s.setStack (.slice c b (o + k) r :: .slice (Cell.mkOrdinary (Slice.readBits ⟨c, b + o, r⟩ k) #[]) 0 0 0 :: l))

theorem loadSliceX_rule (prefetch : Bool) : Rule (.loadSliceX prefetch false) (wLoadSliceX prefetch) := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popNat'
  intro k l y _ hw hh
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  refine Out.ite (fun hb => ?_) (fun _ => hh.err' (e := .cellUnd) (by decide))
  have hw := hw (by simpa [Slice.haveBits, Nat.add_assoc] using hb)
  refine Out.bind (Out.push hh (.slice (Cell.mkOrdinary (Slice.readBits ⟨c, b + o, r⟩ k) #[]) 0 0 0) fun hh => ?_)
  cases prefetch with
  | true =>
    exact Out.pure (Here.next hh (hK _ (by last)))
  | false =>
    have e : Value.slice (Slice.advanceBits ⟨c, b + o, r⟩ k) = (SVal.slice c b (o + k) r).den := by
      simp only [SVal.den, Slice.advanceBits, Nat.add_assoc]
    rw [e]
    refine Out.bind (Out.push hh (.slice c b (o + k) r) fun hh => ?_)
    exact Out.pure (Here.next hh (hK _ (by last)))

end TvmLean.Engine
