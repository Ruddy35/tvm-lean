import TvmLean.Proofs.Engine.RulesCell2
import TvmLean.Proofs.Exec.FramedDictSet
import TvmLean.Proofs.Exec.FramedDictMinMax
import TvmLean.Proofs.Exec.FramedDictNear
import TvmLean.Proofs.Exec.FramedDictOptRef
import TvmLean.Proofs.Exec.FramedConfig
import TvmLean.Proofs.Exec.FramedStdAddr
import TvmLean.Proofs.Exec.FramedAddr
import TvmLean.Proofs.Exec.Spec.MsgAddr
import TvmLean.Proofs.Engine.StepsGet
import TvmLean.Proofs.Engine.StepsDel
import TvmLean.Proofs.Engine.DictWF

/-!
# The engine: rules from what a handler does on any arguments (`Framed.Steps`)

Dictionaries, configuration parameters, the parts of addresses: the instruction leaves one of a few shapes of
stack, with unknown values, or ends with an exception.
-/

namespace TvmLean.Engine

open TvmLean Framed

theorem denStack_push {l : List SVal} {S : Stack} {a : Value} (h : denStack l = S.push a) :
    ∃ v l', l = v :: l' ∧ S = denStack l' ∧ a = v.den := by
  cases l with
  | nil => have := congrArg Array.size h; simp [denStack] at this
  | cons v l =>
    obtain ⟨h1, h2⟩ := Array.push_eq_push.mp h
    exact ⟨v, l, rfl, h2.symm, h1.symm⟩

/-- A rule from the steps of the handler. -/
theorem steps_rule {i : Instr} {w : Wp} {m : VM Unit} {P : Unit → Stack → Stack → Prop} (e : ∀ x, ExceptT.run (execInstr i) x = ExceptT.run m x)
    (hm : Steps m P) (hw : ∀ (Γ : Ctx) (K K' : SState → Prop) (s : SState), w Γ K K' s → ∀ s', P () (denStack s.stack) s' →
      ∃ l, s' = denStack l ∧ (K (s.setStack l) ∨ K' (s.setStack l))) : Rule i w := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw'
  rw [e]
  obtain ⟨hF, hO, hE, hN⟩ := hm x
  generalize ExceptT.run m x = r at hF hO hE hN
  obtain ⟨r, y⟩ := r
  simp only at hF hO hE hN
  have hm : Γ.mll = none → y.librariesMissed = #[] := fun hn => by rw [hN (h.den.mll.trans hn)]; exact h.missed hn
  have hh : ∀ l, y.stack = denStack l → Here Γ x₀ R (s.setStack l) y := by
    intro l hl
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10, h11, h12, h13, h14⟩ := h.setStack l
    rw [show y = { x with stack := y.stack, gas := y.gas, loadedCells := y.loadedCells, loadedLibraries := y.loadedLibraries,
                          librariesMissed := y.librariesMissed } from hF]
    exact ⟨⟨hl.trans h1.symm |>.trans h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10, h11, h12, h13, hm⟩
  cases r with
  | error e =>
    have hc : y.cstate = x.cstate ∧ y.librariesRefused = x.librariesRefused ∧ y.regs = x.regs := by
      have h1 := congrArg VmState.cstate hF; have h2 := congrArg VmState.librariesRefused hF; have h3 := congrArg VmState.regs hF
      exact ⟨h1, h2, h3⟩
    have he : SameEnv x₀ y := by
      rw [show y = { x with stack := y.stack, gas := y.gas, loadedCells := y.loadedCells, loadedLibraries := y.loadedLibraries,
                            librariesMissed := y.librariesMissed } from hF]
      exact h.env
    exact ⟨hc.1.trans h.com, hc.2.1.trans h.refused, by rw [h.mll₀]; exact hm, hE e rfl, he⟩
  | ok u =>
    obtain ⟨l, hl, hk⟩ := hw Γ K K' s hw' y.stack (by rw [← h.den.stack]; exact hO () rfl)
    exact Here.next (hh l hl) (hk.elim (hK _) (hK' _))

/-- The list under the first `n` values. -/
def underK (l : List SVal) (n : Nat) (f : List SVal → Prop) : Prop :=
  match n with
  | 0 => f l
  | n + 1 => match l with
    | [] => True
    | _ :: l => underK l n f

theorem maybe_none : Value.null = (SVal.maybe none).den := rfl
theorem maybe_some (c : Cell) : Value.cell c = (SVal.maybe (some c)).den := rfl

/-- The stack under two, three or four values. -/
theorem under2 {l : List SVal} {S : Stack} {a b : Value} (h : denStack l = (S.push a).push b) :
    ∃ v1 v2 l', l = v1 :: v2 :: l' ∧ S = denStack l' := by
  obtain ⟨v1, l1, rfl, h1, _⟩ := denStack_push h
  obtain ⟨v2, l2, rfl, h2, _⟩ := denStack_push h1.symm
  exact ⟨v1, v2, l2, rfl, h2⟩
theorem under3 {l : List SVal} {S : Stack} {a b c : Value} (h : denStack l = ((S.push a).push b).push c) :
    ∃ v1 v2 v3 l', l = v1 :: v2 :: v3 :: l' ∧ S = denStack l' := by
  obtain ⟨v1, l1, rfl, h1, _⟩ := denStack_push h
  obtain ⟨v2, v3, l2, rfl, h2⟩ := under2 h1.symm
  exact ⟨v1, v2, v3, l2, rfl, h2⟩
theorem under4 {l : List SVal} {S : Stack} {a b c d : Value} (h : denStack l = (((S.push a).push b).push c).push d) :
    ∃ v1 v2 v3 v4 l', l = v1 :: v2 :: v3 :: v4 :: l' ∧ S = denStack l' := by
  obtain ⟨v1, l1, rfl, h1, _⟩ := denStack_push h
  obtain ⟨v2, v3, v4, l2, rfl, h2⟩ := under3 h1.symm
  exact ⟨v1, v2, v3, v4, l2, rfl, h2⟩

/-! ## Reads of dictionaries -/

/-- `DICT{,I,U}GET{,REF}`. -/
def wDictGet (byRef : Bool) : Wp := fun _ _ K' s => underK s.stack 3 fun l =>
  (match byRef with
    | false => ∀ (c : Cell) (b r : Nat), K' (s.setStack (.int (-1) :: .slice c b 0 r :: l))
    | true => ∀ c : Cell, K' (s.setStack (.int (-1) :: .cell c :: l))) ∧ K' (s.setStack (.int 0 :: l))

theorem dictGet_rule (intKey unsigned byRef : Bool) : Rule (.dictGet intKey unsigned byRef) (wDictGet byRef) := by
  refine steps_rule (DictTail.getHandler_eq intKey unsigned byRef) (Steps.dictGet intKey unsigned byRef) ?_
  rintro Γ K K' s hw s' ⟨s0, a, b, c, h, hok⟩
  obtain ⟨v1, v2, v3, l, e, rfl⟩ := under3 h
  unfold wDictGet at hw
  rw [e] at hw
  simp only [underK] at hw
  cases byRef with
  | false =>
    rcases hok with ⟨v, rfl⟩ | rfl
    · exact ⟨.int (-1) :: .slice v.cell v.bitPos 0 v.refPos :: l, rfl, Or.inr (hw.1 v.cell v.bitPos v.refPos)⟩
    · exact ⟨.int 0 :: l, rfl, Or.inr hw.2⟩
  | true =>
    rcases hok with ⟨v, rfl⟩ | rfl
    · exact ⟨.int (-1) :: .cell v :: l, rfl, Or.inr (hw.1 v)⟩
    · exact ⟨.int 0 :: l, rfl, Or.inr hw.2⟩

/-! ## Writes -/

/-- A rule from the steps of the handler and what a run without an exception is known to do. -/
theorem steps_rule' {i : Instr} {w : Wp} {m : VM Unit} {P : Unit → Stack → Stack → Prop} {Q : Stack → Stack → Prop}
    (e : ∀ x, ExceptT.run (execInstr i) x = ExceptT.run m x) (hm : Steps m P)
    (hq : ∀ x y, ExceptT.run (execInstr i) x = (.ok (), y) → Q x.stack y.stack)
    (hw : ∀ (Γ : Ctx) (K K' : SState → Prop) (s : SState), w Γ K K' s → ∀ s', P () (denStack s.stack) s' → Q (denStack s.stack) s' →
      ∃ l, s' = denStack l ∧ (K (s.setStack l) ∨ K' (s.setStack l))) : Rule i w := by
  refine steps_rule (P := fun a s s' => P a s s' ∧ Q s s') e ?_ fun Γ K K' s h s' ⟨h1, h2⟩ => hw Γ K K' s h s' h1 h2
  intro st
  obtain ⟨h1, h2, h3, h4⟩ := hm st
  refine ⟨h1, fun a ha => ⟨h2 a ha, hq st _ ?_⟩, h3, h4⟩
  rw [e]; exact Prod.ext ha rfl

/-- `Q`, where the new root `o'` is one of a well-formed dictionary if `o` is, `n` the length of the keys. -/
def wfK (n o : SVal) (o' : Option Cell) (Q : Prop) : Prop :=
  match n with
  | .int i => match i with
    | .ofNat m => match Nat.ble m 1023 with
      | true => match o with
        | .maybe r => (Dict.WF r m → Dict.WF o' m) → Q
        | .cell c => (Dict.WF (some c) m → Dict.WF o' m) → Q
        | .null => Dict.WF o' m → Q
        | _ => Q
      | false => Q
    | .negSucc _ => Q
  | _ => Q

theorem wfK_elim {n o : SVal} {o' : Option Cell} {Q : Prop} (h : wfK n o o' Q)
    (hf : ∀ (r : Option Cell) (m : Nat), n.den = .int (.num m) → o.den = rootValue r → m ≤ 1023 → Dict.WF r m → Dict.WF o' m) : Q := by
  unfold wfK at h
  split at h
  · split at h
    · rename_i m
      split at h
      · rename_i hb
        have hb := Nat.le_of_ble_eq_true hb
        split at h
        · rename_i r; exact h (hf r m rfl (by cases r <;> rfl) hb)
        · exact h (hf (some _) m rfl rfl hb)
        · exact h (hf none m rfl rfl hb (Dict.WF.empty _))
        · exact h
      · exact h
    · exact h
  · exact h

/-- A key written out: an integer or a slice. -/
def keyOk (intKey : Bool) (k : SVal) : Bool := match intKey with
  | true => match k with | .int _ => true | .flag _ _ => true | _ => false
  | false => match k with | .slice _ _ _ _ => true | _ => false

theorem keyOk_val {intKey : Bool} {k : SVal} (h : keyOk intKey k = true) : KeyVal intKey k.den := by
  unfold keyOk at h
  cases intKey <;> cases k <;> first | exact absurd h Bool.false_ne_true | exact ⟨_, rfl⟩

/-- A value written out of the kind that the set takes. -/
def valOk (vk : SetKind) (v : SVal) : Bool := match vk with
  | .slice => match v with | .slice _ _ _ _ => true | _ => false
  | .ref => match v with | .cell _ => true | _ => false
  | .builder => match v with | .builder _ => true | _ => false

theorem valOk_val {vk : SetKind} {v : SVal} (h : valOk vk v = true) : ∃ vb, vk.Val v.den vb := by
  unfold valOk at h
  cases vk <;> cases v <;> first | exact absurd h Bool.false_ne_true | exact ⟨_, _, rfl, rfl⟩ | exact ⟨_, rfl⟩

theorem rootValue_inj {a b : Option Cell} (h : rootValue a = rootValue b) : a = b := by
  cases a <;> cases b <;> simp_all [rootValue]

theorem push_inj {a b : Stack} {u v : Value} (h : a.push u = b.push v) : a = b ∧ u = v := by
  have := Array.push_eq_push.mp h
  exact ⟨this.2, this.1⟩

/-- `DICT{,I,U}{SET,ADD,REPLACE}{,REF,B}`: the new root (a cell or null), a flag but for `SET`. -/
def wDictSet (vk : SetKind) (intKey : Bool) (mode : DictSetMode) : Wp := fun _ K _ s => match s.stack with
  | n :: o :: k :: v :: l => ∀ o' : Option Cell,
    let K' (Q : Prop) : Prop := match keyOk intKey k && valOk vk v with
      | true => wfK n o o' Q
      | false => Q
    match mode with
    | .set => K' (K (s.setStack (.maybe o' :: l)))
    | _ => ∀ f : Int, K' (K (s.setStack (.int f :: .maybe o' :: l)))
  | _ => True

/-- The stack a set leaves over `s`, with the new root `o`. -/
def SetLeaves (mode : DictSetMode) (s : Stack) (o : Option Cell) (S' : Stack) : Prop := match mode with
  | .set => S' = s.push (rootValue o)
  | _ => ∃ f : Int, S' = (s.push (rootValue o)).push (.int (.num f))

/-- What is known of the root a set leaves. -/
def SetWF (vk : SetKind) (intKey : Bool) (mode : DictSetMode) (S S' : Stack) : Prop :=
  ∀ (s : Stack) (v k : Value) (vb : Builder) (r : Option Cell) (m : Nat), S = (((s.push v).push k).push (rootValue r)).push (.int (.num m)) →
    vk.Val v vb → KeyVal intKey k → m ≤ 1023 → Dict.WF r m →
    ∀ (o : Option Cell), SetLeaves mode s o S' → Dict.WF o m

theorem setWF (vk : SetKind) (intKey unsigned : Bool) (mode : DictSetMode) (x y : VmState)
    (h : ExceptT.run (execInstr (vk.instr intKey unsigned mode)) x = (.ok (), y)) : SetWF vk intKey mode x.stack y.stack := by
  intro s v k vb r m hs hv hk hm hwf o ho
  have flag (hmode : mode ≠ .set) (ho : ∃ f : Int, y.stack = (s.push (rootValue o)).push (.int (.num f))) : Dict.WF o m := by
    obtain ⟨o1, f1, e1, h1⟩ := setFlag_wf hmode hs hv hk hm hwf h
    obtain ⟨f, e⟩ := ho
    rw [e] at e1
    rw [rootValue_inj (push_inj (push_inj e1).1).2]; exact h1
  cases mode with
  | set =>
    obtain ⟨o1, e1, h1⟩ := set_wf hs hv hk hm hwf h
    have ho : y.stack = s.push (rootValue o) := ho
    rw [ho] at e1
    rw [rootValue_inj (push_inj e1).2]; exact h1
  | add => exact flag (by decide) ho
  | replace => exact flag (by decide) ho

theorem wDictSet_ok {vk : SetKind} {intKey : Bool} {mode : DictSetMode} {Γ : Ctx} {K K' : SState → Prop} {s : SState}
    (hw : wDictSet vk intKey mode Γ K K' s) {s' : Stack} (hok : SetOk4 mode (denStack s.stack) s') (hwf : SetWF vk intKey mode (denStack s.stack) s') :
    ∃ l, s' = denStack l ∧ (K (s.setStack l) ∨ K' (s.setStack l)) := by
  obtain ⟨s0, a, b, c, d, h, hok⟩ := hok
  obtain ⟨n, o, k, v, l, e, rfl⟩ := under4 h
  unfold wDictSet at hw
  rw [e] at hw hwf
  simp only at hw
  -- the well-formedness of the new root
  have key : ∀ (o' : Option Cell) (Q : Prop), SetLeaves mode (denStack l) o' s' →
      (match keyOk intKey k && valOk vk v with | true => wfK n o o' Q | false => Q) → Q := by
    intro o' Q ho hQ
    split at hQ
    · rename_i hkv
      simp only [Bool.and_eq_true] at hkv
      obtain ⟨vb, hv⟩ := valOk_val hkv.2
      refine wfK_elim hQ fun r m hn ho2 hm hr => hwf (denStack l) v.den k.den vb r m ?_ hv (keyOk_val hkv.1) hm hr o' ho
      show ((((denStack l).push v.den).push k.den).push o.den).push n.den = _
      rw [hn, ho2]
    · exact hQ
  cases mode with
  | set =>
    rcases hok with rfl | ⟨c, rfl⟩
    · exact ⟨.maybe none :: l, rfl, Or.inl (key none _ rfl (hw none))⟩
    · exact ⟨.maybe (some c) :: l, rfl, Or.inl (key (some c) _ rfl (hw (some c)))⟩
  | add =>
    rcases hok with ⟨f, rfl⟩ | ⟨c, f, rfl⟩
    · exact ⟨.int f :: .maybe none :: l, rfl, Or.inl (key none _ ⟨f, rfl⟩ (hw none f))⟩
    · exact ⟨.int f :: .maybe (some c) :: l, rfl, Or.inl (key (some c) _ ⟨f, rfl⟩ (hw (some c) f))⟩
  | replace =>
    rcases hok with ⟨f, rfl⟩ | ⟨c, f, rfl⟩
    · exact ⟨.int f :: .maybe none :: l, rfl, Or.inl (key none _ ⟨f, rfl⟩ (hw none f))⟩
    · exact ⟨.int f :: .maybe (some c) :: l, rfl, Or.inl (key (some c) _ ⟨f, rfl⟩ (hw (some c) f))⟩

/-- The kind of the value of `DICTSET` and `DICTSETREF`. -/
def refKind (byRef : Bool) : SetKind := match byRef with | true => .ref | false => .slice

theorem dictSet_rule (intKey unsigned byRef : Bool) (mode : DictSetMode) :
    Rule (.dictSet intKey unsigned byRef mode) (wDictSet (refKind byRef) intKey mode) :=
  steps_rule' (DictTail.handler_eq intKey unsigned byRef mode) (Steps.dictSet intKey unsigned byRef mode)
    (fun x y h => setWF (refKind byRef) intKey unsigned mode x y (by cases byRef <;> exact h)) fun _ _ _ _ hw _ hok hwf => wDictSet_ok hw hok hwf
theorem dictSetB_rule (intKey unsigned : Bool) (mode : DictSetMode) : Rule (.dictSetB intKey unsigned mode) (wDictSet .builder intKey mode) :=
  steps_rule' (DictTail.handlerB_eq intKey unsigned mode) (Steps.dictSetB intKey unsigned mode)
    (setWF .builder intKey unsigned mode) fun _ _ _ _ hw _ hok hwf => wDictSet_ok hw hok hwf

/-- `DICT{,I,U}REPLACEB`: the same, nothing said of the root. -/
def wDictReplaceB : Wp := fun _ K _ s => underK s.stack 4 fun l => ∀ (o : Option Cell) (f : Int), K (s.setStack (.int f :: .maybe o :: l))
theorem dictReplaceB_rule (intKey unsigned : Bool) : Rule (.dictReplaceB intKey unsigned) wDictReplaceB := by
  refine steps_rule (DictTail.replaceBHandler_eq intKey unsigned) (Steps.replaceB intKey unsigned) ?_
  rintro Γ K K' s hw s' ⟨s0, a, b, c, d, h, hok⟩
  obtain ⟨v1, v2, v3, v4, l, e, rfl⟩ := under4 h
  unfold wDictReplaceB at hw
  rw [e] at hw
  simp only [underK] at hw
  rcases hok with ⟨f, rfl⟩ | ⟨c, f, rfl⟩
  · exact ⟨.int f :: .maybe none :: l, rfl, Or.inl (hw none f)⟩
  · exact ⟨.int f :: .maybe (some c) :: l, rfl, Or.inl (hw (some c) f)⟩

/-- `DICT{,I,U}DEL`: the new root and a flag. -/
def wDictDel (intKey : Bool) : Wp := fun _ K _ s => match s.stack with
  | n :: o :: k :: l => ∀ (o' : Option Cell) (f : Int), match keyOk intKey k with
    | true => wfK n o o' (K (s.setStack (.int f :: .maybe o' :: l)))
    | false => K (s.setStack (.int f :: .maybe o' :: l))
  | _ => True

theorem dictDel_rule (intKey unsigned : Bool) : Rule (.dictExt (.del intKey unsigned)) (wDictDel intKey) := by
  refine steps_rule' (Q := fun S S' => ∀ (s : Stack) (k : Value) (r : Option Cell) (m : Nat),
    S = ((s.push k).push (rootValue r)).push (.int (.num m)) → KeyVal intKey k → m ≤ 1023 → Dict.WF r m →
      ∀ (o : Option Cell) (f : Int), S' = (s.push (rootValue o)).push (.int (.num f)) → Dict.WF o m)
    (DictTail.delHandler_eq intKey unsigned) (Steps.dictDel intKey unsigned) ?_ ?_
  · intro x y h s k r m hs hk hm hwf o f ho
    obtain ⟨o1, f1, e1, h1⟩ := del_wf hs hk hm hwf h
    rw [ho] at e1
    rw [rootValue_inj (push_inj (push_inj e1).1).2]; exact h1
  rintro Γ K K' s hw s' ⟨s0, a, b, c, h, hok⟩ hwf
  obtain ⟨n, o, k, l, e, rfl⟩ := under3 h
  unfold wDictDel at hw
  rw [e] at hw hwf
  simp only at hw
  have key : ∀ (o' : Option Cell) (f : Int) (Q : Prop), s' = ((denStack l).push (rootValue o')).push (.int (.num f)) →
      (match keyOk intKey k with | true => wfK n o o' Q | false => Q) → Q := by
    intro o' f Q ho hQ
    split at hQ
    · rename_i hk
      refine wfK_elim hQ fun r m hn ho2 hm hr => hwf (denStack l) k.den r m ?_ (keyOk_val hk) hm hr o' f ho
      show (((denStack l).push k.den).push o.den).push n.den = _
      rw [hn, ho2]
    · exact hQ
  rcases hok with ⟨f, rfl⟩ | ⟨r, f, rfl⟩
  · exact ⟨.int f :: .maybe none :: l, rfl, Or.inl (key none f _ rfl (hw none f))⟩
  · exact ⟨.int f :: .maybe (some r) :: l, rfl, Or.inl (key (some r) f _ rfl (hw (some r) f))⟩

end TvmLean.Engine
