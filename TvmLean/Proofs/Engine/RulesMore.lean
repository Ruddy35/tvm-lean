import TvmLean.Proofs.Engine.RulesCell
import TvmLean.Proofs.Exec.Spec.Loop
import TvmLean.Proofs.Exec.Spec.LoopEnd
import TvmLean.Proofs.Exec.Spec.Dispatch

/-!
# The engine: rules of signatures, of the environment, of loops and calls
-/

namespace TvmLean.Engine

open TvmLean Framed

/-- `CHKSIGNU`. -/
theorem chkSignU_rule : Rule (.cryptoOp .chkSignU) wChkSignU := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popInt'
  intro ik l y hw hh
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  pop_next Out.popInt'
  intro ih l y hw hh
  cases ih with
  | nan => exact hh.err' (e := .rangeChk) (by decide)
  | num a =>
    cases ik with
    | nan =>
      have he : ∀ y', y' = y → Err x₀ R .rangeChk y' := fun y' e => by rw [e]; exact hh.err' (by decide)
      have he' : ∀ y', y' = y → Err x₀ R .cellUnd y' := fun y' e => by rw [e]; exact hh.err' (by decide)
      rw [exportUInt256BE_num, prefetchBytesCellUnd_64]
      by_cases h1 : 0 ≤ a ∧ a.toNat < 2 ^ 256
      · by_cases h2 : (Slice.haveBits ⟨c, b + o, r⟩ 512) = true
        · rw [if_pos h1, if_pos h2]; exact he _ rfl
        · rw [if_pos h1, if_neg h2]; exact he' _ rfl
      · rw [if_neg h1]; exact he _ rfl
    | num k =>
      have e := Spec.chkSignU { y with stack := ((y.stack.push (.int (.num a))).push (.slice ⟨c, b + o, r⟩)).push (.int (.num k)) }
        y.stack a ⟨c, b + o, r⟩ k rfl
      simp only [Exec.reduceExecInstrRun, Exec.reduceInnerDispatchRun, run_get_bind] at e
      rw [VM.run_bind, VM.run_checkUnderflow, if_neg (by simp), VM.bindRes_ok, VM.run_bind, VM.run_popInt] at e
      simp only [VM.back_push, Array.pop_push, VM.bindRes_ok, VM.run_bind, VM.run_popSlice, VM.run_popInt, Array.size_push, Nat.zero_lt_succ, dif_pos] at e
      refine Eq.subst (motive := fun m => Out x₀ R m _) e.symm ?_
      refine Out.iteRes (fun h1 => ?_) (fun _ => hh.err' (e := .rangeChk) (by decide))
      refine Out.iteRes (fun h2 => ?_) (fun _ => hh.err' (e := .cellUnd) (by decide))
      refine Out.iteRes (fun h3 => ?_) (fun _ => hh.err' (e := .rangeChk) (by decide))
      have hw := hw h1.1 h3.1 (by simpa [Slice.haveBits, Nat.add_assoc] using h2)
      rw [setStack_setStack, setStack_setStack] at hh
      let v : SVal := .flag (TvmLean.chkSignU Γ.gv a.toNat k.toNat (Slice.readBits ⟨c, b + o, r⟩ 512) = true) inferInstance
      have e1 : y.stack.push (.int (.num (if TvmLean.chkSignU y.globalVersion a.toNat k.toNat (Slice.readBits ⟨c, b + o, r⟩ 512) = true then -1 else 0))) =
          denStack (v :: l) := by rw [show y.globalVersion = Γ.gv from hh.den.gv, hh.den.stack, setStack_stack]; rfl
      have hh := hh.setStack (v :: l)
      rw [← e1, setStack_setStack] at hh
      exact Here.next hh.chkSgn (hK _ hw)

/-! ## The environment: `c7` -/

/-- The value at depth `k` of a list from the left. -/
def nthK (l : List SVal) (k : Nat) (f : SVal → Prop) : Prop :=
  match l with
  | [] => True
  | v :: l => match k with
    | 0 => f v
    | k + 1 => nthK l k f

theorem nthK_get {l : List SVal} {k : Nat} {f : SVal → Prop} (h : nthK l k f) (hk : k < l.length) :
    ∃ v, l[k]? = some v ∧ f v := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    cases k with
    | zero => exact ⟨a, rfl, h⟩
    | succ k => exact ih h (by simpa using hk)

/-- `GETPARAM i`: the parameters a tuple written out, or any value (`c7` or its first entry). -/
def wGetParam (i : Nat) : Wp := fun _ K _ s =>
  match s.c7 with
  | [] => True
  | p :: _ => match p with
    | .tuple l => nthK l i fun v => K (s.setStack (v :: s.stack))
    | .any w => ∀ ps, w = .tuple ps → i < ps.size → K (s.setStack (.any ps[i]! :: s.stack))
    | _ => True

theorem denList_get (l : List SVal) (k : Nat) (v : SVal) (h : l[k]? = some v) : (denList l).toArray[k]! = v.den := by
  rw [denList_eq]
  simp [getElem!_def, h]

theorem getParam_sound {i : Nat} {Γ : Ctx} {n : Nat} {K : SState → Prop} (hK : ∀ s, K s → Later Γ n s)
    {s : SState} {x₀ : VmState} {R : Array BitString} {x : VmState} (h : Here Γ x₀ R s x) (hw : wGetParam i Γ K K s) :
    Out x₀ R (ExceptT.run (if 0 < x.regs.c7.size then
        match x.regs.c7[0]! with
        | .tuple params => if 255 < params.size then do
              throw Excno.typeChk
              if i < params.size then VM.push params[i]! else throw Excno.rangeChk
            else do
              pure PUnit.unit
              if i < params.size then VM.push params[i]! else throw Excno.rangeChk
        | _ => throw .typeChk
      else throw .rangeChk : VM Unit) x) (fun _ y => Next Γ x₀ R n y) := by
  have hr : x.regs.c7 = (denList s.c7).toArray := by rw [h.den.regs]; rfl
  rw [hr]
  unfold wGetParam at hw
  split at hw
  · rename_i e; rw [e]; exact h.err' (e := .rangeChk) (by decide)
  · rename_i p l e
    rw [e, if_pos (by simp [denList])]
    rw [show (denList (p :: l)).toArray[0]! = p.den from denList_get _ 0 p rfl]
    have key : ∀ ps : Array Value, (i < ps.size → ∃ v : SVal, ps[i]! = v.den ∧ K (s.setStack (v :: s.stack))) →
        Out x₀ R (ExceptT.run (if 255 < ps.size then do
              throw Excno.typeChk
              if i < ps.size then VM.push ps[i]! else throw Excno.rangeChk
            else do
              pure PUnit.unit
              if i < ps.size then VM.push ps[i]! else throw Excno.rangeChk : VM Unit) x) (fun _ y => Next Γ x₀ R n y) := by
      intro ps hps
      refine Out.ite (fun _ => h.err' (e := .typeChk) (by decide)) (fun _ => ?_)
      refine Out.bind (Out.pure ?_)
      refine Out.ite (fun hi => ?_) (fun _ => h.err' (e := .rangeChk) (by decide))
      obtain ⟨v, e1, e2⟩ := hps hi
      exact Out.pushLast (K := K) hK h v e1 e2
    have he : ∀ y, y = x → Err x₀ R .typeChk y := fun y e => by rw [e]; exact h.err' (by decide)
    cases p with
    | tuple l' =>
      refine key _ (fun hi => ?_)
      obtain ⟨v, e1, e2⟩ := nthK_get hw (by simpa [denList_eq] using hi)
      exact ⟨v, denList_get _ _ _ e1, e2⟩
    | any w =>
      cases w with
      | tuple ps => exact key ps (fun hi => ⟨.any ps[i]!, rfl, hw ps rfl hi⟩)
      | _ => exact he _ rfl
    | maybe o => cases o <;> exact he _ rfl
    | _ => exact he _ rfl

theorem now_rule : Rule (.tonEnvOp .now) (wGetParam 3) := by
  rule_start
  exact getParam_sound hK h hw
theorem getParam_rule (i : Nat) : Rule (.tonEnvOp (.getParam i)) (wGetParam i) := by
  rule_start
  exact getParam_sound hK h hw

/-! ## Calls and branches -/

def wIf (neg : Bool) : Wp := fun _ _ K' s => popContK s.stack fun k l => popBoolK l fun p _ l => match neg with
  | false => (p → callK k K' (s.setStack l)) ∧ (¬p → K' (s.setStack l))
  | true => (¬p → callK k K' (s.setStack l)) ∧ (p → K' (s.setStack l))

theorem if_rule : Rule .if_ (wIf false) := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popCont'
  intro k l y hw hh
  pop_next Out.popBool'
  intro p d l y hw hh
  rw [setStack_setStack] at hh
  refine Out.ite (fun hp => ?_) (fun hp => ?_)
  · exact Out.call hK' hh (setStack_inCode hc) (hw.1 (by simpa using hp))
  · exact Out.pure (hh.next (hK' _ (hw.2 (by simpa using hp))))

theorem ifnot_rule : Rule .ifnot (wIf true) := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popCont'
  intro k l y hw hh
  pop_next Out.popBool'
  intro p d l y hw hh
  rw [setStack_setStack] at hh
  refine Out.ite (fun hp => ?_) (fun hp => ?_)
  · exact Out.call hK' hh (setStack_inCode hc) (hw.1 (by simpa using hp))
  · exact Out.pure (hh.next (hK' _ (hw.2 (by simpa using hp))))

/-- A continuation made current as it is (`IFNOTJMP`): not one with values of its own. -/
def enterAsIsK (k : SCont) (K : SState → Prop) (s : SState) : Prop :=
  match k with
  | .any _ => False
  | .clo _ _ _ _ _ => False
  | k => K (s.setCc k)

def wIfJmp (neg : Bool) : Wp := fun _ _ K' s => popContK s.stack fun k l => popBoolK l fun p _ l => match neg with
  | false => (p → jumpK k K' (s.setStack l)) ∧ (¬p → K' (s.setStack l))
  | true => (¬p → enterAsIsK k K' (s.setStack l)) ∧ (p → K' (s.setStack l))

theorem ifjmp_rule : Rule .ifjmp (wIfJmp false) := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popCont'
  intro k l y hw hh
  pop_next Out.popBool'
  intro p d l y hw hh
  rw [setStack_setStack] at hh
  refine Out.ite (fun hp => ?_) (fun hp => ?_)
  · exact Out.jump hK' hh (hw.1 (by simpa using hp))
  · exact Out.pure (hh.next (hK' _ (hw.2 (by simpa using hp))))

theorem ifnotjmp_rule : Rule .ifnotjmp (wIfJmp true) := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popCont'
  intro k l y hw hh
  pop_next Out.popBool'
  intro p d l y hw hh
  rw [setStack_setStack] at hh
  refine Out.ite (fun hp => ?_) (fun hp => ?_)
  · have hw := hw.1 (by simpa using hp)
    have hj : K' ((s.setStack l).setCc k) := by cases k <;> first | exact hw | exact hw.elim
    exact Here.next (hh.setCc k) (hK' _ hj)
  · exact Out.pure (hh.next (hK' _ (hw.2 (by simpa using hp))))

def wExecute : Wp := fun _ K _ s => popContK s.stack fun k l => callK k K (s.setStack l)
theorem execute_rule : Rule .execute wExecute := by
  rule_start
  pop_next Out.popCont'
  intro k l y hw hh
  exact Out.call hK hh (setStack_inCode hc) hw

def wJmpx : Wp := fun _ K _ s => popContK s.stack fun k l => jumpK k K (s.setStack l)
theorem jmpx_rule : Rule .jmpx wJmpx := by
  rule_start
  pop_next Out.popCont'
  intro k l y hw hh
  exact Out.jump hK hh hw

/-- `RET`. -/
def wRet : Wp := fun _ K _ s => jumpK s.c0 K (s.setC0 (.quit 0))
theorem ret_sound {Γ : Ctx} {n : Nat} {K : SState → Prop} (hK : ∀ s, K s → Later Γ n s)
    {s : SState} {x₀ : VmState} {R : Array BitString} {x : VmState} (h : Here Γ x₀ R s x) (hw : jumpK s.c0 K (s.setC0 (.quit 0))) :
    Out x₀ R (ExceptT.run VM.ret x) (fun _ y => Next Γ x₀ R n y) := by
  rw [VM.run_ret, show x.regs.c0 = s.c0.den by rw [h.den.regs]; rfl]
  exact Out.jump (k := s.c0) hK (h.setC0 (.quit 0)) hw

theorem ret_rule : Rule .ret wRet := by
  rule_start
  exact ret_sound hK h hw

/-- `IFRET`, `IFNOTRET`. -/
def wIfRet (neg : Bool) : Wp := fun _ _ K' s => popBoolK s.stack fun p _ l => match neg with
  | false => (p → jumpK s.c0 K' ((s.setStack l).setC0 (.quit 0))) ∧ (¬p → K' (s.setStack l))
  | true => (¬p → jumpK s.c0 K' ((s.setStack l).setC0 (.quit 0))) ∧ (p → K' (s.setStack l))

theorem setStack_c0 (s : SState) (l : List SVal) : (s.setStack l).c0 = s.c0 := by cases s; rfl

theorem ifret_rule : Rule .ifret (wIfRet false) := by
  rule_start
  pop_next Out.popBool'
  intro p d l y hw hh
  refine Out.ite (fun hp => ?_) (fun hp => ?_)
  · exact ret_sound hK' hh (by rw [setStack_c0]; exact hw.1 (by simpa using hp))
  · exact Out.pure (hh.next (hK' _ (hw.2 (by simpa using hp))))

theorem ifnotret_rule : Rule .ifnotret (wIfRet true) := by
  rule_start
  pop_next Out.popBool'
  intro p d l y hw hh
  refine Out.ite (fun hp => ?_) (fun hp => ?_)
  · exact ret_sound hK' hh (by rw [setStack_c0]; exact hw.1 (by simpa using hp))
  · exact Out.pure (hh.next (hK' _ (hw.2 (by simpa using hp))))

/-- `WHILE`. -/
def wWhile : Wp := fun _ _ K' s => popContK s.stack fun body l => popContK l fun cond l => match cond.hasC0? with
  | some false => K' (((s.setStack l).setC0 (.whileCond cond body s.ret)).setCc cond)
  | _ => False

theorem while_rule : Rule .while_ wWhile := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popCont'
  intro body l y hw hh
  pop_next Out.popCont'
  intro cond l y hw hh
  rw [setStack_setStack] at hh
  split at hw
  · rename_i hk
    have hr := hh.retCont (setStack_inCode hc)
    have hcc := hh.den.cc
    have hin := setStack_inCode (l := l) hc
    have hret : (s.setStack l).ret = s.ret := by cases s; rfl
    rw [hret] at hr
    obtain ⟨r, c, hin⟩ := hin
    rw [hin] at hcc
    rw [VM.run_bind, VM.run_extractCc_1]
    have e : y.cc = .ordinary r (.quit 0) OrdCregs.empty OrdCdata.empty := hcc
    have hla : loopAfter r y.regs.c0 = s.ret.den := by rw [← hr]; unfold loopAfter VmState.retCont; rw [e]
    rw [e]
    simp only [VM.bindRes_ok, run_get_bind, hasC0?_den hk, Bool.false_eq_true, if_false, hla]
    exact Here.next ((hh.setC0 (.whileCond cond body s.ret)).setCc cond) (hK' _ hw)
  · exact hw.elim

end TvmLean.Engine
