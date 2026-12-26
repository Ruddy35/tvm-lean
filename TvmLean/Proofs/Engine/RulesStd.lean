import TvmLean.Proofs.Engine.RulesDex
import TvmLean.Proofs.Engine.RulesRest
import TvmLean.Proofs.Exec.Spec.StdAddr
import TvmLean.Proofs.Exec.Spec.CryptoBls
import TvmLean.Proofs.Exec.Spec.CellConst
import TvmLean.Proofs.Exec.Spec.CellCmp
import TvmLean.Proofs.Exec.Spec.CellCut
import TvmLean.Proofs.Exec.Spec.CellExt

/-!
# The engine: the instructions of current compilers

Standard addresses (`LDSTDADDR`, `STSTDADDR`, `LDOPTSTDADDR`, `STOPTSTDADDR`), `HASHBU`, `BTOS`, `SDBEGINSX`, `STREFR`, `STUR`: from their
specifications (TvmLean/Proofs/Exec/Spec/), the values popped.
-/

namespace TvmLean.Engine

open TvmLean Framed

set_option hygiene false in
/-- The specification `e` of the instruction on the stack with what was popped put back, as the result of the program left. -/
macro "use_spec " e:ident : tactic => `(tactic| (
  simp only [Exec.reduceExecInstrRun, Exec.reduceInnerDispatchRun, run_get_bind] at $e:ident
  try rw [VM.run_bind, VM.run_checkUnderflow, if_neg (by simp), VM.bindRes_ok] at $e:ident
  rw [VM.run_bind] at $e:ident
  simp only [VM.run_popSlice, VM.run_popBuilder, VM.run_popInt, VM.run_popCell, VM.run_pop, VM.back_push, Array.pop_push, VM.bindRes_ok, VM.run_bind,
    Array.size_push, Nat.zero_lt_succ, dif_pos] at $e:ident
  refine Eq.subst (motive := fun m => Out x₀ R m _) (Eq.symm $e) ?_))

/-- The depth of a cell checked that is not made (`HASHBU`, `BTOS`). -/
theorem Out.novmCell {Γ : Ctx} {x₀ : VmState} {R : Array BitString} {s : SState} {x : VmState} (h : Here Γ x₀ R s x) {refs : Array Cell}
    {Q : Unit → VmState → Prop} (k : Q () x) : Out x₀ R (ExceptT.run (VM.checkNovmCellDepth refs) x) Q := by
  unfold VM.checkNovmCellDepth
  rw [VM.run_ite]
  split
  · exact h.err' (e := .cellOv) (by decide)
  · exact k

/-- What makes 267 bits a standard address: `addr_std$10`, no `anycast`. -/
def StdAt (sl : Slice) : Prop := sl.haveBits 267 = true ∧ sl.readBits 3 = #[true, false, false]

/-- `LDSTDADDR`. -/
def wLdStdAddr : Wp := fun _ K _ s => popSliceK s.stack fun c b o r l => StdAt ⟨c, b + o, r⟩ →
  K (s.setStack (.slice c b (o + 267) r :: .slice (Cell.mkOrdinary (Slice.readBits ⟨c, b + o, r⟩ 267) #[]) 0 0 0 :: l))

theorem ldStdAddr_rule : Rule (.tonEnvOp (.ldStdAddr false)) wLdStdAddr := by
  rule_start
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  have e := Spec.ldStdAddr { y with stack := y.stack.push (.slice ⟨c, b + o, r⟩) } y.stack ⟨c, b + o, r⟩ false rfl
  use_spec e
  refine Out.iteRes (fun h1 => ?_) (fun _ => hh.err' (e := .cellUnd) (by decide))
  exact Here.next (hh.setStack' (l := .slice c b (o + 267) r :: .slice (Cell.mkOrdinary (Slice.readBits ⟨c, b + o, r⟩ 267) #[]) 0 0 0 :: l)
    (by rw [hh.den.stack, setStack_stack]; simp [denStack, SVal.den, Slice.advanceBits, Slice.ofCell, Nat.add_assoc])) (hK _ (by simpa only [setStack_setStack] using hw h1))

/-- `LDOPTSTDADDR`: null (`addr_none$00`) or the address. -/
def wLdOptStdAddr : Wp := fun _ _ K' s => popSliceK s.stack fun c b o r l =>
  ((Slice.haveBits ⟨c, b + o, r⟩ 2 = true ∧ Slice.readBits ⟨c, b + o, r⟩ 2 = #[false, false]) →
    K' (s.setStack (.slice c b (o + 2) r :: .null :: l))) ∧
  (StdAt ⟨c, b + o, r⟩ → K' (s.setStack (.slice c b (o + 267) r :: .slice (Cell.mkOrdinary (Slice.readBits ⟨c, b + o, r⟩ 267) #[]) 0 0 0 :: l)))

theorem ldOptStdAddr_rule : Rule (.tonEnvOp (.ldOptStdAddr false)) wLdOptStdAddr := by
  rule_start
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  have e := Spec.ldOptStdAddr { y with stack := y.stack.push (.slice ⟨c, b + o, r⟩) } y.stack ⟨c, b + o, r⟩ false rfl
  use_spec e
  refine Out.iteRes (fun h1 => ?_) (fun _ => ?_)
  · exact Here.next (hh.setStack' (l := .slice c b (o + 2) r :: .null :: l)
      (by rw [hh.den.stack, setStack_stack]; rfl)) (hK' _ (by simpa only [setStack_setStack] using hw.1 h1))
  refine Out.iteRes (fun h1 => ?_) (fun _ => hh.err' (e := .cellUnd) (by decide))
  exact Here.next (hh.setStack' (l := .slice c b (o + 267) r :: .slice (Cell.mkOrdinary (Slice.readBits ⟨c, b + o, r⟩ 267) #[]) 0 0 0 :: l)
    (by rw [hh.den.stack, setStack_stack]; simp [denStack, SVal.den, Slice.advanceBits, Slice.ofCell, Nat.add_assoc])) (hK' _ (by simpa only [setStack_setStack] using hw.2 h1))

/-- `STSTDADDR`. -/
def wStStdAddr : Wp := fun _ K _ s => popBuilderK s.stack fun b l => popSliceK l fun c p o r l =>
  isValidStdMsgAddr ⟨c, p + o, r⟩ = true → Room b ⟨c, p + o, r⟩ → K (s.setStack (.builder (storeSlice b ⟨c, p + o, r⟩) :: l))

theorem stStdAddr_rule : Rule (.tonEnvOp (.stStdAddr false)) wStStdAddr := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popBuilder'
  intro b l y hw hh
  pop_next Out.popSlice'
  intro c p o r l y hw hh
  have e := Spec.stStdAddr { y with stack := (y.stack.push (.slice ⟨c, p + o, r⟩)).push (.builder b) } y.stack ⟨c, p + o, r⟩ b false rfl
  use_spec e
  rw [setStack_setStack] at hh
  refine Out.iteRes (fun h1 => ?_) (fun _ => hh.err' (e := .cellOv) (by decide))
  exact Here.next (hh.setStack' (l := .builder (storeSlice b ⟨c, p + o, r⟩) :: l)
    (by rw [hh.den.stack, setStack_stack]; rfl)) (hK _ (by simpa only [setStack_setStack] using hw h1.1 h1.2))

/-- `HASHBU`. -/
def wHashbu : Wp := fun _ K _ s => popBuilderK s.stack fun b l => K (s.setStack (.int (cellHash b.finalize) :: l))
theorem hashbu_rule : Rule (.cellExt .hashbu) wHashbu := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popBuilder'
  intro b l y hw hh
  refine Out.bind (Out.novmCell hh ?_)
  have e : ∀ c : Cell, IntVal.num (Int.ofNat (bytesToNatBE c.hashBytes)) = .num (Int.ofNat (cellHash c)) := fun c => by rw [cellHash_eq]
  rw [e]
  refine Out.intLast (K := K) hK hh ?_
  intro _
  simp only [setStack_setStack, setStack_stack]
  exact hw

/-- `BTOS`. -/
def wBtos : Wp := fun _ K _ s => popBuilderK s.stack fun b l => K (s.setStack (.slice b.finalize 0 0 0 :: l))
theorem btos_rule : Rule (.cellExt .btos) wBtos := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popBuilder'
  intro b l y hw hh
  refine Out.bind (Out.novmCell hh ?_)
  exact Out.pushLast (K := K) hK hh (.slice b.finalize 0 0 0) rfl (by simpa only [setStack_setStack, setStack_stack] using hw)

/-- `STREFR`: the cell under nothing, the builder below it. -/
def wStrefR : Wp := fun _ K _ s => popCellK s.stack fun c l => popBuilderK l fun b l => b.canExtendBy 0 1 = true →
  K (s.setStack (.builder { b with refs := b.refs.push c } :: l))
theorem strefR_rule : Rule (.cellOp (.strefR false)) wStrefR := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popCell'
  intro c l y hw hh
  pop_next Out.popBuilder'
  intro b l y hw hh
  refine Out.ite (fun h1 => ?_) (fun _ => hh.err' (e := .cellOv) (by decide))
  refine Out.bind (Out.push hh (.builder { b with refs := b.refs.push c }) fun hh => ?_)
  exact Out.pure (Here.next hh (hK _ (by simpa only [setStack_setStack, setStack_stack] using hw h1)))

/-- `STOPTSTDADDR`: null as `addr_none$00`, or the address. -/
def wStOptStdAddr : Wp := fun _ K _ s => popBuilderK s.stack fun b l => match l with
  | [] => True
  | v :: l => match v with
    | .null => b.canExtendBy 2 = true → K (s.setStack (.builder (b.storeBits #[false, false]) :: l))
    | .slice c p o r => isValidStdMsgAddr ⟨c, p + o, r⟩ = true → Room b ⟨c, p + o, r⟩ → K (s.setStack (.builder (storeSlice b ⟨c, p + o, r⟩) :: l))
    | _ => False

theorem stOptStdAddr_rule : Rule (.tonEnvOp (.stOptStdAddr false)) wStOptStdAddr := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popBuilder'
  intro b l y hw hh
  have hw' : popK l fun v l => match v with
      | .null => b.canExtendBy 2 = true → K (s.setStack (.builder (b.storeBits #[false, false]) :: l))
      | .slice c p o r => isValidStdMsgAddr ⟨c, p + o, r⟩ = true → Room b ⟨c, p + o, r⟩ → K (s.setStack (.builder (storeSlice b ⟨c, p + o, r⟩) :: l))
      | _ => False := by
    cases l with
    | nil => trivial
    | cons v l => cases v <;> first | exact hw | exact hw.elim
  refine Out.bind (Out.pop' hh (setStack_stack _) hw' ?_)
  intro v l y hw hh
  rw [setStack_setStack] at hh
  cases v with
  | null =>
    refine Out.ite (fun _ => hh.err' (e := .cellOv) (by decide)) (fun h1 => ?_)
    refine Out.bind (Out.push hh (.builder (b.storeBits #[false, false])) fun hh => ?_)
    exact Out.pure (Here.next hh (hK _ (by simpa only [setStack_setStack, setStack_stack] using hw (by simpa using h1))))
  | slice c p o r =>
    refine Out.ite (fun h1 => ?_) (fun _ => hh.err' (e := .cellOv) (by decide))
    simp only [Bool.and_eq_true] at h1
    refine Out.bind (Out.push hh (.builder (storeSlice b ⟨c, p + o, r⟩)) fun hh => ?_)
    exact Out.pure (Here.next hh (hK _ (by simpa only [setStack_setStack, setStack_stack] using hw h1.1 h1.2)))
  | _ => exact hw.elim

/-- `SDBEGINSX`, `SDBEGINSXQ`: as `SDBEGINS` with the bits of the slice on top. -/
def wSdBeginsX (quiet : Bool) : Wp := fun Γ K K' s => popSliceK s.stack fun c b o r l => wSdBegins quiet ⟨c, b + o, r⟩ Γ K K' (s.setStack l)

theorem sdBeginsX_rule (quiet : Bool) : Rule (.sdBeginsX quiet) (wSdBeginsX quiet) := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popSlice'
  intro c' b' o' r' l y hw hh
  generalize (⟨c', b' + o', r'⟩ : Slice) = t at hw ⊢
  unfold wSdBegins at hw
  rw [setStack_stack] at hw
  refine Out.bind (Out.popSlice' hh (setStack_stack _) hw ?_)
  intro c b o r l y hw hh
  simp only [setStack_setStack] at hw hh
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

/-- `STUR k`: `STU` with the builder under the integer. -/
def wStur (k : Nat) : Wp := fun _ K _ s => match k with
  | 0 => False
  | _ => popIntK s.stack fun i l => popBuilderK l fun b l => match i with
    | .nan => True
    | .num n => (b.bits.size + k ≤ 1023 ∧ b.refs.size ≤ 4) → (0 ≤ n ∧ n < 2 ^ k) → K (s.setStack (.builder (b.storeBits (natToBits n.toNat k)) :: l))

theorem stur_rule (k : Nat) : Rule (.stIntFixed true true false k) (wStur k) := by
  rule_start
  cases k with
  | zero => exact hw.elim
  | succ k =>
    refine Out.bind (Out.checkUnderflow h ?_)
    simp only [if_true, bind_assoc, pure_bind]
    pop_next Out.popInt'
    intro i l y hw hh
    pop_next Out.popBuilder'
    intro b l y hw hh
    rw [setStack_setStack] at hh
    refine Out.ite (fun _ => hh.err' (e := .cellOv) (by decide)) (fun hb => ?_)
    cases i with
    | nan => exact hh.err' (e := .rangeChk) (by decide)
    | num n =>
      refine Out.ite (fun _ => hh.err' (e := .rangeChk) (by decide)) (fun hn => ?_)
      have hb : b.bits.size + (k + 1) ≤ 1023 ∧ b.refs.size ≤ 4 := by simpa [Builder.canExtendBy] using hb
      have hn : 0 ≤ n ∧ n < 2 ^ (k + 1) := by
        rw [intPow2_eq] at hn
        simpa using hn
      have hw := hw hb hn
      refine Out.bind (Out.push hh (.builder (b.storeBits (natToBits n.toNat (k + 1)))) fun hh => ?_)
      exact Out.pure (Here.next hh (hK _ (by simpa only [setStack_setStack, setStack_stack] using hw)))

/-- A builder appended to a builder. -/
def storeB (b b' : Builder) : Builder := { bits := b.bits ++ b'.bits, refs := b.refs ++ b'.refs }

/-- `STB`, `STBR`: the builder that is appended under the other, or on it. -/
def wStb (rev : Bool) : Wp := fun _ K _ s => popBuilderK s.stack fun a l => popBuilderK l fun b l => match rev with
  | true => b.canExtendBy a.bits.size a.refs.size = true → K (s.setStack (.builder (storeB b a) :: l))
  | false => a.canExtendBy b.bits.size b.refs.size = true → K (s.setStack (.builder (storeB a b) :: l))

theorem stb_rule (rev : Bool) : Rule (.stb rev false) (wStb rev) := by
  cases rev <;>
  · rule_start
    refine Out.bind (Out.checkUnderflow h ?_)
    simp only [if_true, Bool.false_eq_true, if_false]
    pop_next Out.popBuilder'
    intro a l y hw hh
    pop_next Out.popBuilder'
    intro b l y hw hh
    rw [setStack_setStack] at hh
    refine Out.ite (fun h1 => ?_) (fun _ => hh.err' (e := .cellOv) (by decide))
    refine Out.bind (Out.push hh (.builder (storeB _ _)) fun hh => ?_)
    exact Out.pure (Here.next hh (hK _ (by simpa only [setStack_setStack, setStack_stack] using hw h1)))

end TvmLean.Engine
