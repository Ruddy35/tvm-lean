import TvmLean.Proofs.Engine.RulesDict
import TvmLean.Proofs.Engine.RulesMisc
import TvmLean.Proofs.Engine.RulesMore

/-!
# The engine: rules of branches, returns, loops, saved registers, addresses, amounts, tuples
-/

namespace TvmLean.Engine

open TvmLean Framed

/-! ## Branches -/

def wIfElse : Wp := fun _ _ K' s => popContK s.stack fun k0 l => popContK l fun k1 l => popBoolK l fun p _ l =>
  (p → callK k1 K' (s.setStack l)) ∧ (¬p → callK k0 K' (s.setStack l))
theorem ifelse_rule : Rule .ifelse wIfElse := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popCont'
  intro k0 l y hw hh
  pop_next Out.popCont'
  intro k1 l y hw hh
  pop_next Out.popBool'
  intro p d l y hw hh
  rw [setStack_setStack, setStack_setStack] at hh
  refine Out.ite (fun hp => ?_) (fun hp => ?_)
  · exact Out.call hK' hh (setStack_inCode hc) (hw.1 (by simpa using hp))
  · exact Out.call hK' hh (setStack_inCode hc) (hw.2 (by simpa using hp))

def SState.setC1 : SState → SCont → SState
  | ⟨l, c0, _, c2, c3, c4, c5, c7, cc, ch⟩, k => ⟨l, c0, k, c2, c3, c4, c5, c7, cc, ch⟩

/-- After `c1` is set no exception is raised: the handler of the instruction would find another `c1`. -/
theorem Here.setC1 {Γ : Ctx} {x₀ : VmState} {R : Array BitString} {s : SState} {x : VmState} (h : Here Γ x₀ R s x) (k : SCont) :
    Here Γ { x₀ with regs := { x₀.regs with c1 := k.den } } R (s.setC1 k) { x with regs := { x.regs with c1 := k.den } } := by
  have h2 := h.den.regs
  obtain ⟨hd, he, hc, hm, hr, hs⟩ := h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := he
  refine ⟨⟨hd.stack, ?_, hd.cc, hd.cp, hd.gv, hd.libs, hd.mll, hd.chain, hd.com⟩, ⟨e1, e2, e3, e4, e5, e6, rfl⟩, hc, hm, hr, hs⟩
  cases s
  simp only [h2]; rfl

/-- `RETALT`. -/
def wRetAlt : Wp := fun _ K _ s => jumpK s.c1 K (s.setC1 (.quit 1))
theorem run_retAlt (st : VmState) :
    ExceptT.run VM.retAlt st = ExceptT.run (VM.jump st.regs.c1) { st with regs := { st.regs with c1 := .quit 1 } } := by
  simp [VM.retAlt, VM.run_bind, VM.run_get, VM.bindRes_ok, VM.run_set]
theorem retAlt_rule : Rule .retAlt wRetAlt := by
  rule_start
  rw [run_retAlt, show x.regs.c1 = s.c1.den by rw [h.den.regs]; rfl]
  have := Out.jump (k := s.c1) hK (h.setC1 (.quit 1)) hw
  exact Out.jump_ok hw (h.setC1 (.quit 1)).den.stack this

/-! ## Loops -/

def wUntil : Wp := fun _ _ K' s => popContK s.stack fun body l => match body.hasC0? with
  | some false => K' (((s.setStack l).setC0 (.untilBody body s.ret)).setCc body)
  | _ => False
theorem until_rule : Rule .until wUntil := by
  rule_start
  pop_next Out.popCont'
  intro body l y hw hh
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
    exact Here.next ((hh.setC0 (.untilBody body s.ret)).setCc body) (hK' _ hw)
  · exact hw.elim

/-- `AGAIN`. -/
def wAgain : Wp := fun _ _ K' s => popContK s.stack fun body l => K' ((s.setStack l).setCc (.againBody body))
theorem again_rule : Rule (.contExt (.again false)) wAgain := by
  rule_start
  refine Out.bind (Out.pure ?_)
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popCont'
  intro body l y hw hh
  exact Here.next (hh.setCc (.againBody body)) (hK' _ hw)

/-- `AGAINEND`: the rest of the code forever. -/
def wAgainEnd : Wp := fun _ _ K' s => match s with
  | ⟨_, _, _, _, _, _, _, _, cc, _⟩ => K' (s.setCc (.againBody cc))
theorem againEnd_rule : Rule (.contExt (.againEnd false)) wAgainEnd := by
  rule_start
  have hcc := h.den.cc
  obtain ⟨r, c, hin⟩ := hc
  rw [hin] at hcc
  refine Out.bind (Out.pure ?_)
  rw [VM.run_bind, VM.run_extractCc_0, show x.cc = .ordinary r (.quit 0) OrdCregs.empty OrdCdata.empty from hcc]
  have hw : K' (s.setCc (.againBody (.code r c .none))) := by cases s; subst hin; exact hw
  exact Here.next (h.setCc (.againBody (.code r c .none))) (hK' _ hw)

/-! ## Saved registers -/

/-- A register saved in the registers of a continuation, where none is yet. -/
def SRegs.def1 (r : SRegs) (k : SCont) : Option SRegs :=
  match r with
  | .none => some (.mk Option.none (some k) Option.none Option.none Option.none Option.none Option.none)
  | .mk c0 c1 c2 c3 c4 c5 c7 => match c1 with
    | Option.none => some (.mk c0 (some k) c2 c3 c4 c5 c7)
    | some _ => Option.none

/-- The continuation `k` with registers saved by `f` in it (`Continuation.forceCdata`, `define_c1`). -/
def SCont.save (k : SCont) (f : SRegs → Option SRegs) : Option SCont :=
  match k with
  | .any _ => none
  | .code t c r => match f r with
    | some r => some (.code t c r)
    | none => none
  | .env k r => match f r with
    | some r => some (.env k r)
    | none => none
  | .clo t c r l na => match f r with
    | some r => some (.clo t c r l na)
    | none => none
  | k => match f .none with
    | some r => some (.env k r)
    | none => none

theorem den_none : SRegs.none.den = OrdCregs.empty := by rw [SRegs.den.eq_def]
theorem denOpt_none : denOpt Option.none = Option.none := by rw [denOpt.eq_def]
theorem denOpt_some (k : SCont) : denOpt (some k) = some k.den := by rw [denOpt.eq_def]

theorem def1_den {r r' : SRegs} {k1 : SCont} (h : r.def1 k1 = some r') : r.den.c1 = none ∧ r'.den = { r.den with c1 := some k1.den } := by
  cases r with
  | none =>
    cases h
    rw [den_none]
    refine ⟨rfl, ?_⟩
    rw [SRegs.den.eq_def]
    simp only [denOpt_none, denOpt_some]
    rfl
  | mk c0 c1 c2 c3 c4 c5 c7 => cases c1 with
    | none =>
      cases h
      constructor
      · rw [SRegs.den.eq_def]; exact denOpt_none
      · rw [SRegs.den.eq_def, SRegs.den.eq_def]
        simp only [denOpt_some]
    | some => cases h

theorem save_defineC1 {k k1 k' : SCont} (h : k.save (·.def1 k1) = some k') : k.den.defineC1 k1.den = k'.den := by
  have gen : ∀ {k : SCont}, (match SRegs.def1 .none k1 with | some r => some (SCont.env k r) | none => none) = some k' →
      k.den.forceCdata = .envelope k.den OrdCregs.empty OrdCdata.empty → k.den.defineC1 k1.den = k'.den := by
    intro k h hf
    cases h
    have h2 := (def1_den (r := .none) (k1 := k1) rfl).2
    simp only [SCont.den]
    rw [h2, den_none]
    unfold Continuation.defineC1
    simp only [hf]
    rfl
  cases k with
  | any => cases h
  | code t c r =>
    simp only [SCont.save] at h
    split at h
    · rename_i hr; cases h; obtain ⟨h1, h2⟩ := def1_den hr
      simp only [SCont.den, Continuation.defineC1, Continuation.forceCdata, h1, h2]
    · cases h
  | env k r =>
    simp only [SCont.save] at h
    split at h
    · rename_i hr; cases h; obtain ⟨h1, h2⟩ := def1_den hr
      simp only [SCont.den, Continuation.defineC1, Continuation.forceCdata, h1, h2]
    · cases h
  | clo t c r l na =>
    simp only [SCont.save] at h
    split at h
    · rename_i hr; cases h; obtain ⟨h1, h2⟩ := def1_den hr
      simp only [SCont.den, Continuation.defineC1, Continuation.forceCdata, h1, h2]
    · cases h
  | _ => exact gen h (by simp only [SCont.den, Continuation.forceCdata])

/-- `SAMEALTSAVE`: `c1` saved in `c0`, and `c1` the same continuation. -/
def wSameAltSave : Wp := fun _ K _ s => match s.c0.save (·.def1 s.c1) with
  | some k => K ((s.setC0 k).setC1 k)
  | none => False
theorem sameAltSave_rule : Rule .sameAltSave wSameAltSave := by
  rule_start
  unfold wSameAltSave at hw
  split at hw
  · rename_i k hk
    have e := save_defineC1 hk
    have h0 : x.regs.c0 = s.c0.den := by rw [h.den.regs]; rfl
    have h1 : x.regs.c1 = s.c1.den := by rw [h.den.regs]; rfl
    rw [h0, h1, e]
    obtain ⟨s', hs, hl⟩ := Here.next ((h.setC0 k).setC1 k) (hK _ hw)
    exact ⟨s', ⟨hs.den, hs.com, hs.mll₀, hs.refused, hs.missed⟩, hl⟩
  · exact hw.elim

end TvmLean.Engine
