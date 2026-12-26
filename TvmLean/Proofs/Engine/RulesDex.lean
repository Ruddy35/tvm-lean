import TvmLean.Proofs.Engine.RulesFee
import TvmLean.Proofs.Exec.FramedConfig
import TvmLean.Proofs.Exec.Spec.Globals
import TvmLean.Proofs.Exec.Spec.Tuple

/-!
# The engine: divisions, the parameters of the configuration, global variables

`{,MUL}{DIV,MOD,DIVMOD}{,R,C}` of finite integers, `CONFIGPARAM`, `CONFIGOPTPARAM`, `GETGLOB k`, `SETGLOB k`, `XOR`.
-/

namespace TvmLean.Engine

open TvmLean Framed

/-! ## Divisions -/

/-- The results of a division by `y ≠ 0`: the quotient, the remainder or both. -/
def divK (K : SState → Prop) (s : SState) (l : List SVal) (d : Nat) (y : Int) (r : Int × Int) : Prop :=
  match d with
  | 1 => y ≠ 0 → Fits r.1 → K (s.setStack (.int r.1 :: l))
  | 2 => y ≠ 0 → Fits r.2 → K (s.setStack (.int r.2 :: l))
  | _ => y ≠ 0 → Fits r.1 → Fits r.2 → K (s.setStack (.int r.2 :: .int r.1 :: l))

/-- The program that pushes them. -/
def divProg (d : Nat) (r : Int × Int) : VM Unit :=
  match d with
  | 1 => VM.pushIntQuiet (.num r.1) false
  | 2 => VM.pushIntQuiet (.num r.2) false
  | _ => do
    VM.pushIntQuiet (.num r.1) false
    VM.pushIntQuiet (.num r.2) false

theorem divK_out {Γ : Ctx} {n : Nat} {K : SState → Prop} (hK : ∀ s, K s → Later Γ n s) {s : SState} {x₀ : VmState} {R : Array BitString}
    {l : List SVal} {x : VmState} (hh : Here Γ x₀ R (s.setStack l) x) {d : Nat} {y : Int} {r : Int × Int} (hy : y ≠ 0)
    (hw : divK K s l d y r) : Out x₀ R (ExceptT.run (divProg d r) x) (fun _ y => Next Γ x₀ R n y) := by
  unfold divK at hw
  unfold divProg
  split at hw
  · refine Out.intLast (K := K) hK hh fun hf => ?_
    simp only [setStack_setStack, setStack_stack]
    exact hw hy hf
  · refine Out.intLast (K := K) hK hh fun hf => ?_
    simp only [setStack_setStack, setStack_stack]
    exact hw hy hf
  · refine Out.bind (Out.pushIntQuiet (i := .num r.1) (quiet := false) (F := fun v => Fits r.1 ∧ v = .int r.1) hh (fun hf => ⟨hf, rfl⟩) ?_)
    rintro v y ⟨hf, rfl⟩ hh
    simp only [setStack_setStack, setStack_stack] at hh
    refine Out.intLast (K := K) hK hh fun hf2 => ?_
    simp only [setStack_setStack, setStack_stack]
    exact hw hy hf hf2

/-- `y ≠ 0` a numeral or not: nothing is left of the run if it is 0. -/
def wDiv2 (d : Nat) (rm : Int) : Wp := fun _ K _ s => popK s.stack fun v l => finK v fun y => popK l fun v l => finK v fun x =>
  divK K s l d y (divModRound x y rm)

def wDiv3 (d : Nat) (rm : Int) : Wp := fun _ K _ s => popK s.stack fun v l => finK v fun z => popK l fun v l => finK v fun y =>
  popK l fun v l => finK v fun x => divK K s l d z (divModRound (x * y) z rm)

/-- The result modes and the roundings that there are. -/
def divOk (d : Nat) (rm : Int) : Bool := (d == 1 || d == 2 || d == 3) && (rm == -1 || rm == 0 || rm == 1)

theorem divOk_cases {d : Nat} {rm : Int} (h : divOk d rm = true) : (d = 1 ∨ d = 2 ∨ d = 3) ∧ (rm = -1 ∨ rm = 0 ∨ rm = 1) := by
  simpa [divOk, or_assoc] using h

/-- The pushes of a division by 0: an exception. -/
theorem divNan_out {Γ : Ctx} {n : Nat} {K : SState → Prop} (hK : ∀ s, K s → Later Γ n s) {s : SState} {x₀ : VmState} {R : Array BitString}
    {x : VmState} (hh : Here Γ x₀ R s x) (b : Bool) :
    Out x₀ R (ExceptT.run (if b = true then do
        VM.pushIntQuiet .nan false
        VM.pushIntQuiet .nan false
      else VM.pushIntQuiet .nan false) x) (fun _ y => Next Γ x₀ R n y) := by
  split
  · exact Out.bind (Out.pushIntQuiet (i := .nan) (quiet := false) (F := fun _ => False) hh trivial fun _ _ hf _ => hf.elim)
  · exact Out.intLast (K := K) hK hh (i := .nan) (quiet := false) trivial

macro "div_pop " hw:ident hh:ident : tactic => `(tactic| (
  refine Out.bind (Out.popInt' (by assumption) (by first | exact setStack_stack _ | rfl) (finK_pop (by assumption)) ?_)
  intro i l y h1 $hh:ident
  obtain ⟨b, h2, $hw:ident⟩ := h1
  subst h2))

set_option maxHeartbeats 1000000 in
theorem divMod_rule (d : Nat) (rm : Int) (h : divOk d rm = true) : Rule (.divMod d rm false false) (wDiv2 d rm) := by
  obtain ⟨hd, hrm⟩ := divOk_cases h
  rcases hd with rfl | rfl | rfl <;> rcases hrm with rfl | rfl | rfl <;>
  · rule_start
    simp only [Bool.false_and, Bool.false_eq_true, if_false, pure_bind]
    rw [run_get_bind]
    refine Out.ite (fun _ => Out.bind (h.err' (e := .stkUnd) (by decide))) (fun _ => ?_)
    div_pop hw hh
    div_pop hw hh
    rw [setStack_setStack] at hh
    simp only
    refine Out.ite (fun _ => divNan_out (K := K) hK hh _) (fun hy => ?_)
    simp only [Int.add_zero]
    exact divK_out (K := K) hK hh hy hw

set_option maxHeartbeats 1000000 in
theorem mulDivMod_rule (d : Nat) (rm : Int) (h : divOk d rm = true) : Rule (.mulDivMod d rm false false) (wDiv3 d rm) := by
  obtain ⟨hd, hrm⟩ := divOk_cases h
  rcases hd with rfl | rfl | rfl <;> rcases hrm with rfl | rfl | rfl <;>
  · rule_start
    simp only [Bool.false_and, Bool.false_eq_true, if_false, pure_bind]
    rw [run_get_bind]
    refine Out.ite (fun _ => Out.bind (h.err' (e := .stkUnd) (by decide))) (fun _ => ?_)
    div_pop hw hh
    div_pop hw hh
    div_pop hw hh
    simp only [setStack_setStack] at hh
    simp only
    refine Out.ite (fun _ => divNan_out (K := K) hK hh _) (fun hy => ?_)
    simp only [Int.add_zero]
    exact divK_out (K := K) hK hh hy hw

theorem pushNegPow2_rule (e : Nat) : Rule (.pushNegPow2 e) (wPushNum (-2 ^ e)) := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw
  rw [Spec.pushNegPow2]
  split
  · exact Here.next (h.setStack' (l := .int (-2 ^ e) :: s.stack) (l' := x.stack.push _) (by rw [h.den.stack]; rfl)) (hK _ hw)
  · exact h.err' (e := .intOv) (by decide)

/-! ## Tuples -/

/-- `INDEX k`. -/
def wIndex (k : Nat) : Wp := fun _ K _ s => match s.stack with
  | [] => True
  | v :: l => match v with
    | .tuple t => nthK t k fun v => K (s.setStack (v :: l))
    | .any w => ∀ ps, w = .tuple ps → k < ps.size → K (s.setStack (.any ps[k]! :: l))
    | _ => True

theorem index_rule (k : Nat) : Rule (.tupleOp (.index k)) (wIndex k) := by
  intro Γ m K K' hΓ hK hK' s x₀ R x h hc hH hw
  unfold wIndex at hw
  have e : ∀ x, ExceptT.run (execInstr (.tupleOp (.index k))) x = ExceptT.run (VM.pop >>= fun v => match v with
      | .tuple items => do
          if items.size > 255 then throw .typeChk
          if k < items.size then VM.push (items[k]!) else throw .rangeChk
      | _ => throw .typeChk) x := by intro x; vm_open; rfl
  have done : ∀ (l : List SVal) (items : Array Value), x.stack = (denStack l).push (.tuple items) →
      (k < items.size → ∃ v : SVal, items[k]! = v.den ∧ K (s.setStack (v :: l))) →
      Out x₀ R (ExceptT.run (execInstr (.tupleOp (.index k))) x) (fun _ y => Next Γ x₀ R m y) := by
    intro l items hs hk
    rw [Spec.index x (denStack l) items k hs]
    refine Out.iteRes (fun _ => h.err (e := .typeChk) (by decide) _) (fun _ => ?_)
    refine Out.iteRes (fun hn => ?_) (fun _ => h.err (e := .rangeChk) (by decide) _)
    obtain ⟨v, e1, hk⟩ := hk hn
    rw [e1]
    exact Here.next (h.setStack' (l := v :: l) rfl) (hK _ hk)
  cases hl : s.stack with
  | nil => rw [e]; exact Out.bind (Out.pop h (F := fun _ _ => False) (by rw [hl]; trivial) fun _ _ h => h.elim)
  | cons v l =>
    rw [hl] at hw
    have hs : x.stack = (denStack l).push v.den := by rw [h.den.stack, hl]; rfl
    have bad : (∀ items, v.den ≠ .tuple items) → Out x₀ R (ExceptT.run (execInstr (.tupleOp (.index k))) x) (fun _ y => Next Γ x₀ R m y) := by
      intro hv
      rw [e, VM.run_bind, run_pop_den h hl, VM.bindRes_ok]
      have : ∀ w : Value, (∀ items, w ≠ .tuple items) → ExceptT.run (match w with
          | .tuple items => do
              if items.size > 255 then throw .typeChk
              if k < items.size then VM.push (items[k]!) else throw .rangeChk
          | _ => throw .typeChk : VM Unit) { x with stack := denStack l } = (.error .typeChk, { x with stack := denStack l }) := by
        intro w hw; cases w <;> first | rfl | exact absurd rfl (hw _)
      rw [this _ hv]
      exact h.err (e := .typeChk) (by decide) _
    cases v with
    | tuple t =>
      refine done l (denList t).toArray hs fun hn => ?_
      have hn : k < t.length := by simpa [denList_eq] using hn
      obtain ⟨v, e1, hw⟩ := nthK_get hw hn
      exact ⟨v, denList_get _ _ _ e1, hw⟩
    | any w => cases w with
      | tuple ps => exact done l ps hs fun hn => ⟨.any ps[k]!, rfl, hw ps rfl hn⟩
      | _ => exact bad (by intro items h; cases h)
    | maybe o => cases o <;> exact bad (by intro items h; cases h)
    | _ => exact bad (by intro items h; cases h)

/-! ## The configuration -/

/-- `CONFIGPARAM`, `CONFIGOPTPARAM`: the cell of the parameter, or none. -/
def wConfigParam (opt : Bool) : Wp := fun _ _ K' s => underK s.stack 1 fun l => match opt with
  | true => ∀ o : Option Cell, K' (s.setStack (.maybe o :: l))
  | false => (∀ c : Cell, K' (s.setStack (.int (-1) :: .cell c :: l))) ∧ K' (s.setStack (.int 0 :: l))

theorem configParam_rule (opt : Bool) : Rule (.tonEnvOp (.configParam opt)) (wConfigParam opt) := by
  refine steps_rule (configParam_eq opt) (Steps.configParam opt) ?_
  rintro Γ K K' s hw s' ⟨s0, i, h, hok⟩
  obtain ⟨v, l, e, rfl, _⟩ := denStack_push h
  unfold wConfigParam at hw
  rw [e] at hw
  simp only [underK] at hw
  cases opt with
  | true =>
    rcases hok with rfl | ⟨c, rfl⟩
    · exact ⟨.maybe none :: l, rfl, Or.inr (hw none)⟩
    · exact ⟨.maybe (some c) :: l, rfl, Or.inr (hw (some c))⟩
  | false =>
    rcases hok with rfl | ⟨c, rfl⟩
    · exact ⟨.int 0 :: l, rfl, Or.inr hw.2⟩
    · exact ⟨.int (-1) :: .cell c :: l, rfl, Or.inr (hw.1 c)⟩

/-! ## Optional references in dictionaries, depths -/

/-- `DICT{,I,U}GETOPTREF`: the reference, or null. -/
def wGetOptRef : Wp := fun _ K _ s => underK s.stack 3 fun l => ∀ o : Option Cell, K (s.setStack (.maybe o :: l))

theorem getOptRef_rule (intKey unsigned : Bool) : Rule (.dictExt (.getOptRef intKey unsigned)) wGetOptRef := by
  refine steps_rule (DictTail.getOptRefHandler_eq intKey unsigned) (Steps.getOptRef intKey unsigned) ?_
  rintro Γ K K' s hw s' ⟨s0, a, b, c, h, hok⟩
  obtain ⟨v1, v2, v3, l, e, rfl⟩ := under3 h
  unfold wGetOptRef at hw
  rw [e] at hw
  simp only [underK] at hw
  rcases hok with rfl | ⟨c, rfl⟩
  · exact ⟨.maybe none :: l, rfl, Or.inl (hw none)⟩
  · exact ⟨.maybe (some c) :: l, rfl, Or.inl (hw (some c))⟩

/-- `DICT{,I,U}SETGETOPTREF`: the new root and the old reference. -/
def wSetGetOptRef : Wp := fun _ K _ s => underK s.stack 4 fun l => ∀ r o : Option Cell, K (s.setStack (.maybe o :: .maybe r :: l))

theorem setGetOptRef_rule (intKey unsigned : Bool) : Rule (.dictExt (.setGetOptRef intKey unsigned)) wSetGetOptRef := by
  refine steps_rule (DictTail.setGetOptRefHandler_eq intKey unsigned) (Steps.setGetOptRef intKey unsigned) ?_
  rintro Γ K K' s hw s' ⟨s0, a, b, c, d, h, hok⟩
  obtain ⟨v1, v2, v3, v4, l, e, rfl⟩ := under4 h
  unfold wSetGetOptRef at hw
  rw [e] at hw
  simp only [underK] at hw
  rcases hok with rfl | ⟨c, rfl⟩ | ⟨r, rfl⟩ | ⟨r, c, rfl⟩
  · exact ⟨.maybe none :: .maybe none :: l, rfl, Or.inl (hw none none)⟩
  · exact ⟨.maybe (some c) :: .maybe none :: l, rfl, Or.inl (hw none (some c))⟩
  · exact ⟨.maybe none :: .maybe (some r) :: l, rfl, Or.inl (hw (some r) none)⟩
  · exact ⟨.maybe (some c) :: .maybe (some r) :: l, rfl, Or.inl (hw (some r) (some c))⟩

/-- `LDREFRTOS`: the rest of the slice, the slice of the reference loaded. -/
def wLdrefRtos : Wp := fun Γ K _ s => popSliceK s.stack fun c b o r l => r + 1 ≤ c.refs.size →
  ∀ c', Loaded Γ.libs Γ.gv c.refs[r]! c' → K (s.setStack (.slice c' 0 0 0 :: .slice c b o (r + 1) :: l))

theorem ldrefRtos_rule : Rule .ldrefRtos wLdrefRtos := by
  rule_start
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  refine Out.ite (fun hb => ?_) (fun _ => hh.err' (by decide))
  have hb : r + 1 ≤ c.refs.size := by simpa [Slice.haveRefs] using hb
  refine Out.bind (Out.push hh (.slice c b o (r + 1)) fun hh => ?_)
  refine Out.bind (Out.loadAny hh c.refs[r]! fun c' y hl hh => ?_)
  exact Out.pushLast (K := K) hK hh (.slice c' 0 0 0) rfl (by simpa only [setStack_setStack, setStack_stack] using hw hb c' hl)

/-- `SREMPTY`. -/
def wSrempty : Wp := fun _ K _ s => popSliceK s.stack fun c _ _ r l => K (s.setStack (.flag (c.refs.size ≤ r) inferInstance :: l))
theorem srempty_rule : Rule .srempty wSrempty := by
  rule_start
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  refine Out.smallLast (K := K) hK hh (.flag (c.refs.size ≤ r) inferInstance) ?_ (by last)
  simp only [SVal.den, Slice.refsRemaining]
  by_cases hr : c.refs.size ≤ r
  · rw [if_pos hr, if_pos (by simp; omega)]
  · rw [if_neg hr, if_neg (by simp; omega)]

/-- `SDEPTH`. -/
def wSdepth : Wp := fun _ K _ s => popSliceK s.stack fun c b o r l => K (s.setStack (.int (Int.ofNat (Slice.depth ⟨c, b + o, r⟩)) :: l))
theorem sdepth_rule : Rule (.cellOp .sdepth) wSdepth := by
  rule_start
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  exact Out.smallLast (K := K) hK hh (.int _) rfl (by last)

/-- `CDEPTH`: of a cell, of null (0). -/
def wCdepth : Wp := fun _ K _ s => popMaybeK s.stack fun o l => match o with
  | some c => K (s.setStack (.int (Int.ofNat c.depth) :: l))
  | none => K (s.setStack (.int 0 :: l))
theorem cdepth_rule : Rule .cdepth wCdepth := by
  rule_start
  pop_next Out.popMaybe'
  intro o l y hw hh
  cases o with
  | none => exact Out.smallLast (K := K) hK hh (.int _) rfl (by last)
  | some c => exact Out.smallLast (K := K) hK hh (.int _) rfl (by last)

/-- `THROWARGIF e`, `THROWARGIFNOT e` (`neg`): past it with the condition refuted and the argument dropped. -/
def wThrowArgIf (neg : Bool) (e : Int) : Wp := fun _ K K' s => match decide (2 ≤ e ∧ e ≤ 65535) && Nat.blt s.ch 8 with
  | true => popBoolK s.stack fun p _ l => popK l fun _ l => match neg with
    | false => ¬p → K (s.setStack l)
    | true => p → K (s.setStack l)
  | false => popBoolK s.stack fun p _ l => popK l fun v l => match neg with
    | false => (p → K' ((s.setStack l).raised e v)) ∧ (¬p → K' (s.setStack l))
    | true => (¬p → K' ((s.setStack l).raised e v)) ∧ (p → K' (s.setStack l))

theorem throwArgIf_ok {e : Int} {ch : Nat} (h : (decide (2 ≤ e ∧ e ≤ 65535) && Nat.blt ch 8) = true) :
    (2 ≤ e ∧ e ≤ 65535) ∧ ch < freeNestedContJump := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, Nat.le_of_ble_eq_true h.2⟩

theorem throwArgIf_rule (e : Int) : Rule (.throwArgIf e) (wThrowArgIf false e) := by
  rule_start
  unfold wThrowArgIf at hw
  split at hw
  · rename_i hb
    obtain ⟨he, hch⟩ := throwArgIf_ok hb
    refine Out.bind (Out.checkUnderflow h ?_)
    pop_next Out.popBool'
    intro p d l y hw hh
    refine Out.ite (fun _ => ?_) (fun hp => ?_)
    · pop_next Out.pop'
      intro v l y _ hh
      exact Out.throwArgToHandler hh ((hH.setStack _).setStack _) he v
    · pop_next Out.pop'
      intro v l y hw hh
      rw [setStack_setStack] at hh
      exact Out.pure (hh.next (hK _ (hw (by simpa using hp))))
  · refine Out.bind (Out.checkUnderflow h ?_)
    pop_next Out.popBool'
    intro p d l y hw hh
    refine Out.ite (fun hp => ?_) (fun hp => ?_)
    · pop_next Out.pop'
      intro v l y hw hh
      rw [setStack_setStack] at hh
      exact Out.raised hh e v (hK' _ (hw.1 (by simpa using hp)))
    · pop_next Out.pop'
      intro v l y hw hh
      rw [setStack_setStack] at hh
      exact Out.pure (hh.next (hK' _ (hw.2 (by simpa using hp))))

theorem throwArgIfNot_rule (e : Int) : Rule (.throwArgIfNot e) (wThrowArgIf true e) := by
  rule_start
  unfold wThrowArgIf at hw
  split at hw
  · rename_i hb
    obtain ⟨he, hch⟩ := throwArgIf_ok hb
    refine Out.bind (Out.checkUnderflow h ?_)
    pop_next Out.popBool'
    intro p d l y hw hh
    refine Out.ite (fun hp => ?_) (fun _ => ?_)
    · pop_next Out.pop'
      intro v l y hw hh
      rw [setStack_setStack] at hh
      exact Out.pure (hh.next (hK _ (hw (by simpa using hp))))
    · pop_next Out.pop'
      intro v l y _ hh
      exact Out.throwArgToHandler hh ((hH.setStack _).setStack _) he v
  · refine Out.bind (Out.checkUnderflow h ?_)
    pop_next Out.popBool'
    intro p d l y hw hh
    refine Out.ite (fun hp => ?_) (fun hp => ?_)
    · pop_next Out.pop'
      intro v l y hw hh
      rw [setStack_setStack] at hh
      exact Out.pure (hh.next (hK' _ (hw.2 (by simpa using hp))))
    · pop_next Out.pop'
      intro v l y hw hh
      rw [setStack_setStack] at hh
      exact Out.raised hh e v (hK' _ (hw.1 (by simpa using hp)))

/-! ## Global variables -/

/-- The entry `k` of the list, null behind its end. -/
def globK (k : Nat) (l : List SVal) (f : SVal → Prop) : Prop := match l with
  | [] => f .null
  | v :: l => match k with
    | 0 => f v
    | k + 1 => globK k l f

theorem globK_eq {k : Nat} {l : List SVal} {f : SVal → Prop} (h : globK k l f) : f (l[k]?.getD .null) := by
  induction l generalizing k with
  | nil => unfold globK at h; exact h
  | cons v l ih => cases k with
    | zero => unfold globK at h; exact h
    | succ k => unfold globK at h; exact ih h

/-- `GETGLOB k`: null for one never set. -/
def wGetGlob (k : Nat) : Wp := fun _ K _ s => globK k s.c7 fun v => K (s.setStack (v :: s.stack))

theorem getGlob_rule (k : Nat) : Rule (.tonEnvOp (.getGlob k)) (wGetGlob k) := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw
  have hr : x.regs.c7 = (denList s.c7).toArray := by rw [h.den.regs]; rfl
  rw [Spec.getGlob, hr]
  have hsz : (denList s.c7).toArray.size = s.c7.length := by rw [denList_eq]; simp
  have hw := globK_eq hw
  split
  · rename_i hk
    rw [hsz] at hk
    rw [List.getElem?_eq_getElem hk] at hw
    rw [← VM.run_push]
    exact Out.pushLast (K := K) hK h s.c7[k] (denList_get _ _ _ (List.getElem?_eq_getElem hk)) hw
  · rename_i hk
    rw [hsz] at hk
    rw [List.getElem?_eq_none (by omega)] at hw
    rw [← VM.run_push]
    exact Out.pushLast (K := K) hK h .null rfl hw

def SState.setC7 : SState → List SVal → SState
  | ⟨l, c0, c1, c2, c3, c4, c5, _, cc, ch⟩, k => ⟨l, c0, c1, c2, c3, c4, c5, k, cc, ch⟩

theorem Here.setC7 {Γ : Ctx} {x₀ x : VmState} {R : Array BitString} {s : SState} (h : Here Γ x₀ R s x) (l : List SVal) :
    Here Γ x₀ R (s.setC7 l) { x with regs := { x.regs with c7 := (denList l).toArray } } := by
  have h2 := h.den.regs
  have h3 := h.den.cc
  cases s
  exact h.setRegs rfl (by simp only [h2]; rfl) h3 rfl rfl rfl

/-- The list with its entry `k` set, nulls in between. -/
def padSet : List SVal → Nat → SVal → List SVal
  | [], 0, v => [v]
  | [], k + 1, v => .null :: padSet [] k v
  | _ :: l, 0, v => v :: l
  | a :: l, k + 1, v => a :: padSet l k v

theorem padSet_lt {l : List SVal} {k : Nat} (v : SVal) (h : k < l.length) : padSet l k v = l.set k v := by
  induction l generalizing k with
  | nil => simp at h
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => rw [padSet, List.set_cons_succ, ih (by simpa using h)]

theorem padSet_nil (k : Nat) (v : SVal) : padSet [] k v = List.replicate k .null ++ [v] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [padSet, ih]; rfl

theorem padSet_ge {l : List SVal} {k : Nat} (v : SVal) (h : l.length ≤ k) : padSet l k v = l ++ (List.replicate (k - l.length) .null ++ [v]) := by
  induction l generalizing k with
  | nil => rw [padSet_nil]; rfl
  | cons a l ih => cases k with
    | zero => simp at h
    | succ k => rw [padSet, ih (by simpa using h)]; simp

/-- A value that is not null, whatever it stands for. -/
def notNull (v : SVal) : Bool := match v with
  | .null => false | .maybe _ => false | .any _ => false | _ => true

theorem notNull_den {v : SVal} (h : notNull v = true) : (v.den == Value.null) = false := by
  cases v <;> first | exact absurd h Bool.false_ne_true | (simp only [SVal.den]; show Value.beq _ _ = false; simp [Value.beq])

theorem replicate_set (m : Nat) (v : Value) : (List.replicate (m + 1) Value.null).set m v = List.replicate m .null ++ [v] := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.set_cons_succ, ih]; rfl

theorem setGlob_den (l : List SVal) (k : Nat) (v : SVal) (h : k < l.length ∨ notNull v = true) :
    (tupleExtendSetIndex (denList l).toArray k v.den).1 = (denList (padSet l k v)).toArray := by
  have hsz : (denList l).toArray.size = l.length := by rw [denList_eq]; simp
  unfold tupleExtendSetIndex
  rw [hsz]
  by_cases hk : k < l.length
  · rw [if_pos hk, padSet_lt v hk]
    simp [denList_eq, List.map_set]
  · rw [if_neg hk, if_neg (by rw [notNull_den (h.resolve_left hk)]; exact Bool.false_ne_true), padSet_ge v (by omega)]
    apply Array.ext'
    have e : k + 1 - l.length = k - l.length + 1 := by omega
    simp only [denList_eq, List.map_append, List.map_replicate, List.map_cons, List.map_nil, SVal.den, Array.set!_eq_setIfInBounds,
      Array.toList_setIfInBounds, Array.toList_append, Array.toList_replicate, e]
    rw [List.set_append_right _ _ (by simp; omega), List.length_map, replicate_set]

/-- Null put behind the end of the tuple changes nothing. -/
theorem setGlob_null (l : List SVal) (k : Nat) (h : ¬k < l.length) : (tupleExtendSetIndex (denList l).toArray k .null).1 = (denList l).toArray := by
  have hsz : (denList l).toArray.size = l.length := by rw [denList_eq]; simp
  unfold tupleExtendSetIndex
  rw [hsz, if_neg h, if_pos (by show Value.beq _ _ = true; simp [Value.beq])]

theorem setGlob_some (l : List SVal) (k : Nat) (v : SVal) (h : ¬k < l.length) (hv : (v.den == Value.null) = false) :
    (tupleExtendSetIndex (denList l).toArray k v.den).1 = (denList (padSet l k v)).toArray := by
  have hsz : (denList l).toArray.size = l.length := by rw [denList_eq]; simp
  unfold tupleExtendSetIndex
  rw [hsz, if_neg h, if_neg (by rw [hv]; exact Bool.false_ne_true), padSet_ge v (by omega)]
  apply Array.ext'
  have e : k + 1 - l.length = k - l.length + 1 := by omega
  simp only [denList_eq, List.map_append, List.map_replicate, List.map_cons, List.map_nil, SVal.den, Array.set!_eq_setIfInBounds,
    Array.toList_setIfInBounds, Array.toList_append, Array.toList_replicate, e]
  rw [List.set_append_right _ _ (by simp; omega), List.length_map, replicate_set]

theorem notNull_any {w : Value} (h : w ≠ .null) : (w == Value.null) = false := by
  cases w <;> first | exact absurd rfl h | (show Value.beq _ _ = false; simp [Value.beq])

/-- `SETGLOB k`: a value that may be null behind the end of the globals changes nothing if it is. -/
def wSetGlob (k : Nat) : Wp := fun _ K _ s => popK s.stack fun v l => match Nat.blt k s.c7.length || notNull v with
  | true => K ((s.setStack l).setC7 (padSet s.c7 k v))
  | false => match v with
    | .maybe o => (o = none → K (s.setStack l)) ∧ ∀ c, o = some c → K ((s.setStack l).setC7 (padSet s.c7 k (.cell c)))
    | .any w => (w = .null → K (s.setStack l)) ∧ (w ≠ .null → K ((s.setStack l).setC7 (padSet s.c7 k (.any w))))
    | _ => K (s.setStack l)

theorem setGlob_rule (k : Nat) : Rule (.tonEnvOp (.setGlob k)) (wSetGlob k) := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw
  have hr : x.regs.c7 = (denList s.c7).toArray := by rw [h.den.regs]; rfl
  cases hl : s.stack with
  | nil =>
    vm_open; exact Out.bind (Out.pop h (F := fun _ _ => False) (by rw [hl]; trivial) fun _ _ h => h.elim)
  | cons v l =>
    unfold wSetGlob popK at hw
    rw [hl] at hw
    simp only at hw
    -- the state with the globals `t`
    have done : ∀ t : List SVal, (tupleExtendSetIndex (denList s.c7).toArray k v.den).1 = (denList t).toArray → K ((s.setStack l).setC7 t) →
        Out x₀ R (ExceptT.run (execInstr (.tonEnvOp (.setGlob k))) x) (fun _ y => Next Γ x₀ R n y) := by
      intro t ht hw
      rw [Spec.setGlob x (denStack l) v.den k (by rw [h.den.stack, hl]; rfl), hr, ht]
      have hh := (h.setStack l).setC7 t
      split
      · exact Here.next (Here.gas hh _) (hK _ hw)
      · exact Here.next hh (hK _ hw)
    have same : (s.setStack l).setC7 s.c7 = s.setStack l := rfl
    split at hw
    · rename_i hb
      exact done _ (setGlob_den _ _ _ (by simpa [Nat.blt_eq] using hb)) hw
    · rename_i hb
      have hk : ¬k < s.c7.length := fun h => by simp [(Nat.blt_eq).mpr h] at hb
      split at hw
      · rename_i o
        cases o with
        | none => exact done s.c7 (setGlob_null _ _ hk) (same ▸ hw.1 rfl)
        | some c => exact done _ (setGlob_some _ k (.cell c) hk (notNull_any (w := .cell c) nofun)) (hw.2 c rfl)
      · rename_i w
        by_cases hn : w = .null
        · subst hn; exact done s.c7 (setGlob_null _ _ hk) (same ▸ hw.1 rfl)
        · exact done _ (setGlob_some _ k (.any w) hk (notNull_any hn)) (hw.2 hn)
      · rename_i h1 h2
        have : v = .null := by
          cases v <;> first | rfl | exact (h1 _ rfl).elim | exact (h2 _ rfl).elim | (simp [notNull] at hb; done)
        subst this
        exact done s.c7 (setGlob_null _ _ hk) (same ▸ hw)

/-- `XOR`. -/
theorem xor_rule : Rule .xor (wBit (fun p q => ¬(p ↔ q)) (fun _ _ _ _ => inferInstance) fun x y => (BitVec.ofInt 257 x ^^^ BitVec.ofInt 257 y).toInt) := by
  refine bit_rule logOpLost ?_ (fun st S x y hs => Spec.xor st S x y hs) ?f (fun x => ?h)
  case h => (vm_open; rfl)
  · intro p q dp dq
    by_cases p <;> by_cases q <;> simp [*] <;> decide

end TvmLean.Engine
