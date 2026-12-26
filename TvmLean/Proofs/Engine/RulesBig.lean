import TvmLean.Proofs.Engine.RulesDex
import TvmLean.Proofs.Engine.RulesStd
import TvmLean.Proofs.Engine.RulesLast
import TvmLean.Proofs.Engine.RulesFlow
import TvmLean.Proofs.Exec.FramedDictMut
import TvmLean.Proofs.Exec.Spec.ArithShiftMod
import TvmLean.Proofs.Exec.Spec.ArithShift
import TvmLean.Proofs.Exec.Spec.ArithShlDiv

/-!
# The engine: instructions of the big contracts

`CHKSIGNS`, `ABS`, shifts by a number on the stack, `BLESS`, continuations with saved registers (`SETCONTCTR`, `BOOLOR`), a loop of a
known count (`REPEAT`), `TRY`, dictionaries that give back what they lose (`DICTDELGET`).
-/

namespace TvmLean.Engine

open TvmLean Framed

/-! ## Signatures -/

/-- `CHKSIGNS`. -/
def wChkSignS : Wp := fun Γ K _ s => popK s.stack fun v l => finK v fun k => popSliceK l fun c b o r l => popSliceK l fun c' b' o' r' l =>
  0 ≤ k → b + (o + 512) ≤ c.bits.size →
    K (s.setStack (.flag (TvmLean.chkSignS Γ.gv (Slice.readBits ⟨c', b' + o', r'⟩ ((c'.bits.size - (b' + o')) / 8 * 8)) k.toNat
      (Slice.readBits ⟨c, b + o, r⟩ 512) = true) inferInstance :: l))

theorem chkSignS_rule : Rule (.cryptoOp .chkSignS) wChkSignS := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  refine Out.bind (Out.popInt' h rfl (finK_pop hw) ?_)
  rintro i l y ⟨k, rfl, hw⟩ hh
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  pop_next Out.popSlice'
  intro c' b' o' r' l y hw hh
  have e := Spec.chkSignS { y with stack := ((y.stack.push (.slice ⟨c', b' + o', r'⟩)).push (.slice ⟨c, b + o, r⟩)).push (.int (.num k)) }
    y.stack ⟨c', b' + o', r'⟩ ⟨c, b + o, r⟩ k rfl
  simp only [Exec.reduceExecInstrRun, Exec.reduceInnerDispatchRun, run_get_bind] at e
  rw [VM.run_bind, VM.run_checkUnderflow, if_neg (by simp), VM.bindRes_ok, VM.run_bind, VM.run_popInt] at e
  simp only [VM.back_push, Array.pop_push, VM.bindRes_ok, VM.run_bind, VM.run_popSlice, VM.run_popInt, Array.size_push, Nat.zero_lt_succ, dif_pos] at e
  refine Eq.subst (motive := fun m => Out x₀ R m _) e.symm ?_
  refine Out.iteRes (fun _ => hh.err' (e := .cellUnd) (by decide)) (fun _ => ?_)
  refine Out.iteRes (fun _ => hh.err' (e := .rangeChk) (by decide)) (fun _ => ?_)
  refine Out.iteRes (fun _ => ?_) (fun _ => hh.err' (e := .cellUnd) (by decide))
  refine Out.iteRes (fun h2 => ?_) (fun _ => hh.err' (e := .cellUnd) (by decide))
  refine Out.iteRes (fun h3 => ?_) (fun _ => hh.err' (e := .rangeChk) (by decide))
  have hw := hw h3.1 (by simpa [Slice.haveBits, Nat.add_assoc] using h2)
  rw [setStack_setStack, setStack_setStack] at hh
  let v : SVal := .flag (TvmLean.chkSignS Γ.gv (Slice.readBits ⟨c', b' + o', r'⟩ ((c'.bits.size - (b' + o')) / 8 * 8)) k.toNat
      (Slice.readBits ⟨c, b + o, r⟩ 512) = true) inferInstance
  have e1 : y.stack.push (.int (.num (if TvmLean.chkSignS y.globalVersion (Slice.readBits ⟨c', b' + o', r'⟩
      (Slice.bitsRemaining ⟨c', b' + o', r'⟩ / 8 * 8)) k.toNat (Slice.readBits ⟨c, b + o, r⟩ 512) = true then -1 else 0))) =
      denStack (v :: l) := by rw [show y.globalVersion = Γ.gv from hh.den.gv, hh.den.stack, setStack_stack]; rfl
  have hh := hh.setStack (v :: l)
  rw [← e1, setStack_setStack] at hh
  exact Here.next hh.chkSgn (hK _ hw)

/-! ## Arithmetic -/

theorem abs_rule : Rule (.abs false) (wFin fun a => if a < 0 then -a else a) := by
  refine fin_rule _ ?f (fun x => ?h) ?a ?b
  case h => (vm_open; rfl)
  case b => rfl
  case a =>
    intro a
    show (if a < 0 then VM.pushIntQuiet (.num (-a)) false else VM.pushIntQuiet (.num a) false) = _
    split <;> rfl

/-- As `wFin`; a NaN is not taken. -/
def wFinK (f : Int → Int) : Wp := fun _ K _ s => popK s.stack fun v l => finK v fun a => Fits (f a) → K (s.setStack (.int (f a) :: l))

/-- `MODPOW2#` with the rounding `rm`. -/
theorem modPow2Const_rule (rm : Int) (hrm : rm = -1 ∨ rm = 0 ∨ rm = 1) (z : Nat) :
    Rule (.arithExt (.shrMod false false 2 rm false (some z))) (wFinK fun a => modPow2Round a z rm) := by
  rcases hrm with rfl | rfl | rfl <;>
  · rule_start
    simp only [Bool.false_and, Bool.false_eq_true, if_false, pure_bind]
    rw [run_get_bind]
    refine Out.ite (fun _ => Out.bind (h.err' (e := .stkUnd) (by decide))) (fun _ => ?_)
    rw [run_get_bind]
    div_pop hw hh
    refine Out.ite (fun hf => absurd hf (by simp)) (fun _ => ?_)
    refine Out.ite (fun hf => absurd hf (by simp)) (fun _ => ?_)
    refine Out.ite (fun hf => absurd hf (by simp)) (fun _ => ?_)
    refine Out.intLast (K := K) hK hh ?_
    intro hf
    simp only [setStack_setStack, setStack_stack]
    exact hw hf

/-- `LSHIFT#DIV` with the rounding `rm`. -/
def wShlDivConst (rm : Int) (z : Nat) : Wp := fun _ K _ s => popK s.stack fun v l => finK v fun y => popK l fun v l => finK v fun x =>
  divK K s l 1 y (divModRound (x * intPow2 z) y rm)

theorem shlDivConst_rule (rm : Int) (hrm : rm = -1 ∨ rm = 0 ∨ rm = 1) (z : Nat) :
    Rule (.arithExt (.shlDivMod 1 rm false false (some z))) (wShlDivConst rm z) := by
  rcases hrm with rfl | rfl | rfl <;>
  · rule_start
    simp only [Bool.false_and, Bool.false_eq_true, if_false, pure_bind]
    rw [run_get_bind]
    refine Out.ite (fun _ => Out.bind (h.err' (e := .stkUnd) (by decide))) (fun _ => ?_)
    rw [run_get_bind]
    refine Out.ite (fun _ => Out.bind (h.err' (e := .rangeChk) (by decide))) (fun _ => ?_)
    div_pop hw hh
    div_pop hw hh
    simp only [setStack_setStack] at hh
    refine Out.ite (fun _ => divNan_out (K := K) hK hh _) (fun _ => ?_)
    refine Out.ite (fun _ => divNan_out (K := K) hK hh _) (fun hy => ?_)
    refine Out.ite (fun hf => absurd hf (by simp)) (fun _ => ?_)
    exact divK_out (K := K) (d := 1) hK hh hy (by simpa only [Int.add_zero] using hw)

/-! ## Continuations -/

/-- `BLESS`. -/
def wBless : Wp := fun _ K _ s => popSliceK s.stack fun c b o r l => K (s.setStack (.cont (.code ⟨c, b + o, r⟩ (.unk _) .none) :: l))
theorem bless_rule : Rule .bless wBless := by
  rule_start
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  exact Out.pushLast (K := K) hK hh (.cont (.code ⟨c, b + o, r⟩ (.unk _) .none)) rfl (by last)

/-- `s` with the value `v` in the register `i`, if the register holds such values. -/
def SState.withReg (s : SState) (i : Nat) (v : SVal) : Option SState :=
  match s with
  | ⟨l, c0, c1, c2, c3, c4, c5, c7, cc, ch⟩ => match i, v with
    | 1, .cont k => some ⟨l, c0, k, c2, c3, c4, c5, c7, cc, ch⟩
    | 2, .cont k => some ⟨l, c0, c1, k, c3, c4, c5, c7, cc, ch⟩
    | 3, .cont k => some ⟨l, c0, c1, c2, k, c4, c5, c7, cc, ch⟩
    | 4, .cell c => some ⟨l, c0, c1, c2, c3, c, c5, c7, cc, ch⟩
    | 5, .cell c => some ⟨l, c0, c1, c2, c3, c4, c, c7, cc, ch⟩
    | 7, .tuple t => some ⟨l, c0, c1, c2, c3, c4, c5, t, cc, ch⟩
    | _, _ => none

theorem withReg_val {s s' : SState} {i : Nat} {v : SVal} (h : s.withReg i v = some s') : regVal s' i = v.den := by
  obtain ⟨l, c0, c1, c2, c3, c4, c5, c7, cc, ch⟩ := s
  unfold SState.withReg at h
  simp only at h
  split at h <;> first | (cases h; done) | (cases h; simp only [regVal, SVal.den])

/-- `SETCONTCTR`: the value under the continuation is saved in it as its register `k`. -/
def wSetContCtr (k : Nat) : Wp := fun _ K _ s => popContK s.stack fun c l => popK l fun v l => match s.withReg (k &&& 15) v with
  | some s' => match c.save (·.defAt (k &&& 15) s') with
    | some c' => K (s.setStack (.cont c' :: l))
    | none => False
  | none => False

theorem setContCtr_rule (k : Nat) : Rule (.setContCtr k) (wSetContCtr k) := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popCont'
  intro c l y hw hh
  pop_next Out.pop'
  intro v l y hw hh
  split at hw
  · rename_i s' hs'
    split at hw
    · rename_i c' hc'
      have e := save_define (v := regVal s' (k &&& 15)) (silent := decide (y.globalVersion ≥ 14)) (fun r r' h => defAt_den _ h) hc'
      rw [withReg_val hs'] at e
      rw [run_get_bind]
      generalize hD : c.den.defineCtr _ _ _ = D
      have hd : D = .ok c'.den := by rw [← hD]; exact e
      rw [hd]
      simp only [pure_bind]
      exact Out.pushLast (K := K) hK hh (.cont c') rfl (by last)
    · exact hw.elim
  · exact hw.elim

/-- The registers `r` with `c1` saved, unless it is. -/
def SRegs.withC1 (r : SRegs) (k : SCont) : SRegs :=
  match r with
  | .none => .mk Option.none (some k) Option.none Option.none Option.none Option.none Option.none
  | .mk c0 c1 c2 c3 c4 c5 c7 => match c1 with
    | Option.none => .mk c0 (some k) c2 c3 c4 c5 c7
    | some k' => .mk c0 (some k') c2 c3 c4 c5 c7

theorem withC1_den (r : SRegs) (k : SCont) :
    (r.withC1 k).den = { r.den with c1 := some (r.den.c1.getD k.den) } := by
  cases r with
  | none =>
    simp only [SRegs.withC1]
    rw [den_none, SRegs.den.eq_def]; simp only [denOpt_none, denOpt_some]; rfl
  | mk c0 c1 c2 c3 c4 c5 c7 =>
    cases c1 <;> (simp only [SRegs.withC1]; (first | rw [SRegs.den.eq_def, SRegs.den.eq_def] | rw [SRegs.den.eq_def]); simp only [denOpt_none, denOpt_some, Option.getD])

/-- As `withC1`, for `c2` and `c0`. -/
def SRegs.withC2 (r : SRegs) (k : SCont) : SRegs :=
  match r with
  | .none => .mk Option.none Option.none (some k) Option.none Option.none Option.none Option.none
  | .mk c0 c1 c2 c3 c4 c5 c7 => match c2 with
    | Option.none => .mk c0 c1 (some k) c3 c4 c5 c7
    | some k' => .mk c0 c1 (some k') c3 c4 c5 c7
@[inherit_doc SRegs.withC2] def SRegs.withC0 (r : SRegs) (k : SCont) : SRegs :=
  match r with
  | .none => .mk (some k) Option.none Option.none Option.none Option.none Option.none Option.none
  | .mk c0 c1 c2 c3 c4 c5 c7 => match c0 with
    | Option.none => .mk (some k) c1 c2 c3 c4 c5 c7
    | some k' => .mk (some k') c1 c2 c3 c4 c5 c7

theorem withC2_den (r : SRegs) (k : SCont) : (r.withC2 k).den = { r.den with c2 := some (r.den.c2.getD k.den) } := by
  cases r with
  | none =>
    simp only [SRegs.withC2]
    rw [den_none, SRegs.den.eq_def]; simp only [denOpt_none, denOpt_some]; rfl
  | mk c0 c1 c2 c3 c4 c5 c7 =>
    cases c2 <;> (simp only [SRegs.withC2]; (first | rw [SRegs.den.eq_def, SRegs.den.eq_def] | rw [SRegs.den.eq_def]); simp only [denOpt_none, denOpt_some, Option.getD])

theorem withC0_den (r : SRegs) (k : SCont) : (r.withC0 k).den = { r.den with c0 := some (r.den.c0.getD k.den) } := by
  cases r with
  | none =>
    simp only [SRegs.withC0]
    rw [den_none, SRegs.den.eq_def]; simp only [denOpt_none, denOpt_some]; rfl
  | mk c0 c1 c2 c3 c4 c5 c7 =>
    cases c0 <;> (simp only [SRegs.withC0]; (first | rw [SRegs.den.eq_def, SRegs.den.eq_def] | rw [SRegs.den.eq_def]); simp only [denOpt_none, denOpt_some, Option.getD])

/-- `k` with the saved registers `f` makes of its own. -/
def SCont.saveAll (k : SCont) (f : SRegs → SRegs) : Option SCont := k.save fun r => some (f r)

theorem saveAll_defineC1 {k k' c1 : SCont} (h : k.saveAll (·.withC1 c1) = some k') : k.den.defineC1 c1.den = k'.den := by
  unfold SCont.saveAll at h
  cases k with
  | any => cases h
  | code t c r => cases h; simp only [SCont.den, Continuation.defineC1, Continuation.forceCdata, withC1_den]; generalize r.den = q; rcases q with ⟨_, _ | _⟩ <;> rfl
  | env k r => cases h; simp only [SCont.den, Continuation.defineC1, Continuation.forceCdata, withC1_den]; generalize r.den = q; rcases q with ⟨_, _ | _⟩ <;> rfl
  | clo t c r l na => cases h; simp only [SCont.den, Continuation.defineC1, Continuation.forceCdata, withC1_den]; generalize r.den = q; rcases q with ⟨_, _ | _⟩ <;> rfl
  | _ => cases h; simp only [SCont.den, Continuation.defineC1, Continuation.forceCdata, withC1_den]; rfl

/-! ## `TRY` -/

theorem saveAll_defineC2 {k k' c2 : SCont} (h : k.saveAll (·.withC2 c2) = some k') : k.den.defineC2 c2.den = k'.den := by
  unfold SCont.saveAll at h
  cases k with
  | any => cases h
  | code t c r => cases h; simp only [SCont.den, Continuation.defineC2, Continuation.forceCdata, withC2_den]; generalize r.den = q; rcases q with ⟨_, _, _ | _⟩ <;> rfl
  | env k r => cases h; simp only [SCont.den, Continuation.defineC2, Continuation.forceCdata, withC2_den]; generalize r.den = q; rcases q with ⟨_, _, _ | _⟩ <;> rfl
  | clo t c r l na => cases h; simp only [SCont.den, Continuation.defineC2, Continuation.forceCdata, withC2_den]; generalize r.den = q; rcases q with ⟨_, _, _ | _⟩ <;> rfl
  | _ => cases h; simp only [SCont.den, Continuation.defineC2, Continuation.forceCdata, withC2_den]; rfl

theorem saveAll_defineC0 {k k' c0 : SCont} (h : k.saveAll (·.withC0 c0) = some k') : k.den.defineC0 c0.den = k'.den := by
  unfold SCont.saveAll at h
  cases k with
  | any => cases h
  | code t c r => cases h; simp only [SCont.den, Continuation.defineC0, Continuation.forceCdata, withC0_den]; generalize r.den = q; rcases q with ⟨_ | _⟩ <;> rfl
  | env k r => cases h; simp only [SCont.den, Continuation.defineC0, Continuation.forceCdata, withC0_den]; generalize r.den = q; rcases q with ⟨_ | _⟩ <;> rfl
  | clo t c r l na => cases h; simp only [SCont.den, Continuation.defineC0, Continuation.forceCdata, withC0_den]; generalize r.den = q; rcases q with ⟨_ | _⟩ <;> rfl
  | _ => cases h; simp only [SCont.den, Continuation.defineC0, Continuation.forceCdata, withC0_den]; rfl

/-- What a `TRY` saves: the code after it with `c0`, `c1`, `c2`. -/
def SState.tryRet (s : SState) : Option SCont :=
  match s with
  | ⟨_, c0, c1, c2, _, _, _, _, cc, _⟩ => match cc with
    | .code r c _ => some (.code r c (.mk (some c0) (some c1) (some c2) none none none none))
    | _ => none

/-- `TRY`: the body with the handler in `c2`, both going on after it. -/
def wTry : Wp := fun _ _ K' s => popContK s.stack fun h l => popContK l fun b l => match s.tryRet with
  | none => False
  | some k => match h.saveAll (·.withC2 s.c2) with
    | none => False
    | some h => match h.saveAll (·.withC0 k) with
      | none => False
      | some h => match s with
        | ⟨_, _, _, _, c3, c4, c5, c7, _, ch⟩ => K' ⟨l, k, .quit 1, h, c3, c4, c5, c7, b, ch⟩

theorem try_rule : Rule .try_ wTry := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popCont'
  intro hd l y hw hh
  pop_next Out.popCont'
  intro b l y hw hh
  obtain ⟨st, c0, c1, c2, c3, c4, c5, c7, cc, ch⟩ := s
  obtain ⟨r, c, hc⟩ := hc
  simp only at hc
  subst hc
  simp only [SState.tryRet] at hw
  split at hw
  · exact hw.elim
  · rename_i h1 e1
    split at hw
    · exact hw.elim
    · rename_i h2 e2
      have hr := hh.den.regs
      have hcc : y.cc = .ordinary r (.quit 0) OrdCregs.empty OrdCdata.empty := hh.den.cc
      rw [run_get_bind, hcc]
      have h0 : y.regs.c0 = c0.den := by rw [hr]; rfl
      have h1' : y.regs.c1 = c1.den := by rw [hr]; rfl
      have h2' : y.regs.c2 = c2.den := by rw [hr]; rfl
      have hk : Continuation.ordinary r (.quit 0) { OrdCregs.empty with c0 := some c0.den, c1 := some c1.den, c2 := some c2.den } OrdCdata.empty =
          (SCont.code r c (.mk (some c0) (some c1) (some c2) none none none none)).den := by
        show _ = Continuation.ordinary r (.quit 0) (SRegs.mk (some c0) (some c1) (some c2) none none none none).den OrdCdata.empty
        rw [SRegs.den.eq_def]; simp only [denOpt_none, denOpt_some]; rfl
      simp only [pure_bind, h0, h1', h2', hk, saveAll_defineC2 e1, saveAll_defineC0 e2]
      refine ⟨⟨l, .code r c (.mk (some c0) (some c1) (some c2) none none none none), .quit 1, h2, c3, c4, c5, c7, b, ch⟩, ⟨⟨hh.den.stack, ?_, rfl, hh.den.cp, hh.den.gv, hh.den.libs, hh.den.mll, hh.den.chain, hh.den.com⟩, hh.com, hh.mll₀, hh.refused, hh.missed⟩, hK' _ hw⟩
      show ({ y.regs with c0 := _, c1 := _, c2 := _ } : Regs) = _
      rw [hr]
      rfl

/-- `BOOLOR` (`COMPOSALT`). -/
def wBoolOr : Wp := fun _ K _ s => popContK s.stack fun v l => popContK l fun c l => match c.saveAll (·.withC1 v) with
  | some c' => K (s.setStack (.cont c' :: l))
  | none => False

theorem boolOr_rule : Rule .boolOr wBoolOr := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popCont'
  intro v l y hw hh
  pop_next Out.popCont'
  intro c l y hw hh
  split at hw
  · rename_i c' hc'
    rw [saveAll_defineC1 hc']
    exact Out.pushLast (K := K) hK hh (.cont c') rfl (by last)
  · exact hw.elim

/-! ## Loops -/

/-- `REPEAT`. -/
def wRepeat : Wp := fun _ _ K' s => popContK s.stack fun body l => popK l fun v l => finK v fun c =>
  (c ≤ 0 → K' (s.setStack l)) ∧ (0 < c → K' (((s.setStack l).setC0 (.quit 0)).setCc (.repeatBody body s.ret c.toNat)))

theorem repeat_rule : Rule (.contExt (.repeat false)) wRepeat := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popCont'
  intro body l y hw hh
  unfold popSmallintRepeatCount
  rw [bind_assoc]
  refine Out.bind (Out.popInt' hh (setStack_stack _) (finK_pop hw) ?_)
  rintro i l y ⟨c, rfl, hw⟩ hh
  rw [setStack_setStack] at hh
  have hr := hh.retCont (setStack_inCode hc)
  have hin := setStack_inCode (l := l) hc
  have hret : (s.setStack l).ret = s.ret := by cases s; rfl
  rw [hret] at hr
  have hcc := hh.den.cc
  obtain ⟨r, cd, hin⟩ := hin
  rw [hin] at hcc
  have e : y.cc = .ordinary r (.quit 0) OrdCregs.empty OrdCdata.empty := hcc
  have hla : loopAfter r y.regs.c0 = s.ret.den := by rw [← hr]; unfold loopAfter VmState.retCont; rw [e]
  refine Out.bind ?_
  show Out x₀ R (ExceptT.run (if c < -0x80000000 ∨ c > 0x7fffffff then throw Excno.rangeChk else pure c : VM Int) y) _
  refine Out.ite (fun _ => Out.throw hh (by decide)) (fun _ => Out.pure ?_)
  refine Out.ite (fun h0 => Here.next hh (hK' _ (hw.1 h0))) (fun h0 => ?_)
  rw [VM.run_bind, VM.run_extractCc_1, e]
  simp only [VM.bindRes_ok, run_get_bind, Bool.false_eq_true, if_false, hla]
  exact Here.next ((hh.setC0 (.quit 0)).setCc (.repeatBody body s.ret c.toNat)) (hK' _ (hw.2 (by omega)))

/-! ## Dictionaries -/

/-- `DICT{,I,U}DELGET{,REF}`: the new root, the value if there was one, a flag (of which nothing is known here). -/
def wDelGet (byRef : Bool) : Wp := fun _ _ K' s => underK s.stack 3 fun l => ∀ (r : Option Cell) (f : Int),
  K' (s.setStack (.int f :: .maybe r :: l)) ∧ match byRef with
    | true => ∀ c : Cell, K' (s.setStack (.int f :: .cell c :: .maybe r :: l))
    | false => ∀ (c : Cell) (b k : Nat), K' (s.setStack (.int f :: .slice c b 0 k :: .maybe r :: l))

theorem delGet_rule (intKey unsigned byRef : Bool) : Rule (.dictExt (.mutGet intKey unsigned byRef .del)) (wDelGet byRef) := by
  refine steps_rule (DictTail.mutGetDelHandler_eq intKey unsigned byRef) (Steps.mutGetDel intKey unsigned byRef) ?_
  rintro Γ K K' s hw s' ⟨s0, a, b, c, h, hok⟩
  obtain ⟨v1, v2, v3, l, e, rfl⟩ := under3 h
  unfold wDelGet at hw
  rw [e] at hw
  simp only [underK] at hw
  cases byRef with
  | false =>
    rcases hok with ⟨f, rfl⟩ | ⟨c, f, rfl⟩ | ⟨v, f, rfl⟩ | ⟨c, v, f, rfl⟩
    · exact ⟨.int f :: .maybe none :: l, rfl, Or.inr (hw none f).1⟩
    · exact ⟨.int f :: .maybe (some c) :: l, rfl, Or.inr (hw (some c) f).1⟩
    · exact ⟨.int f :: .slice v.cell v.bitPos 0 v.refPos :: .maybe none :: l, rfl, Or.inr ((hw none f).2 _ _ _)⟩
    · exact ⟨.int f :: .slice v.cell v.bitPos 0 v.refPos :: .maybe (some c) :: l, rfl, Or.inr ((hw (some c) f).2 _ _ _)⟩
  | true =>
    rcases hok with ⟨f, rfl⟩ | ⟨c, f, rfl⟩ | ⟨v, f, rfl⟩ | ⟨c, v, f, rfl⟩
    · exact ⟨.int f :: .maybe none :: l, rfl, Or.inr (hw none f).1⟩
    · exact ⟨.int f :: .maybe (some c) :: l, rfl, Or.inr (hw (some c) f).1⟩
    · exact ⟨.int f :: .cell v :: .maybe none :: l, rfl, Or.inr ((hw none f).2 _)⟩
    · exact ⟨.int f :: .cell v :: .maybe (some c) :: l, rfl, Or.inr ((hw (some c) f).2 _)⟩

end TvmLean.Engine
