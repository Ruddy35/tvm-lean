import TvmLean.Proofs.Engine.RulesTuple
import TvmLean.Proofs.Exec.Spec.ContSave
import TvmLean.Proofs.Exec.FineMinMax
import TvmLean.Proofs.Exec.Spec.DictNearEmpty

/-!
# The engine: saved registers by number, the least and greatest keys of dictionaries, method calls, `THROWANY`
-/

namespace TvmLean.Engine

open TvmLean Framed

/-! ## `SAVECTR` -/

/-- The registers `r` with the register `i` of `s` saved, where it is not saved yet. -/
def SRegs.defAt (r : SRegs) (i : Nat) (s : SState) : Option SRegs :=
  match r with
  | .none => match i with
    | 1 => some (.mk Option.none (some s.c1) Option.none Option.none Option.none Option.none Option.none)
    | 2 => some (.mk Option.none Option.none (some s.c2) Option.none Option.none Option.none Option.none)
    | 3 => some (.mk Option.none Option.none Option.none (some s.c3) Option.none Option.none Option.none)
    | 4 => some (.mk Option.none Option.none Option.none Option.none (some s.c4) Option.none Option.none)
    | 5 => some (.mk Option.none Option.none Option.none Option.none Option.none (some s.c5) Option.none)
    | 7 => some (.mk Option.none Option.none Option.none Option.none Option.none Option.none (some s.c7))
    | _ => Option.none
  | .mk c0 c1 c2 c3 c4 c5 c7 => match i with
    | 1 => match c1 with | Option.none => some (.mk c0 (some s.c1) c2 c3 c4 c5 c7) | some _ => Option.none
    | 2 => match c2 with | Option.none => some (.mk c0 c1 (some s.c2) c3 c4 c5 c7) | some _ => Option.none
    | 3 => match c3 with | Option.none => some (.mk c0 c1 c2 (some s.c3) c4 c5 c7) | some _ => Option.none
    | 4 => match c4 with | Option.none => some (.mk c0 c1 c2 c3 (some s.c4) c5 c7) | some _ => Option.none
    | 5 => match c5 with | Option.none => some (.mk c0 c1 c2 c3 c4 (some s.c5) c7) | some _ => Option.none
    | 7 => match c7 with | Option.none => some (.mk c0 c1 c2 c3 c4 c5 (some s.c7)) | some _ => Option.none
    | _ => Option.none

/-- The value of the register `i`, as `SAVECTR` reads it. -/
def regVal (s : SState) (i : Nat) : Value := match i with
  | 0 => .cont s.c0.den
  | 1 => .cont s.c1.den
  | 2 => .cont s.c2.den
  | 3 => .cont s.c3.den
  | 4 => .cell s.c4
  | 5 => .cell s.c5
  | 7 => .tuple (denList s.c7).toArray
  | _ => .null

theorem defAt_den {r r' : SRegs} {i : Nat} {s : SState} (silent : Bool) (h : r.defAt i s = some r') :
    r.den.defineFromValue i (regVal s i) silent = .ok r'.den := by
  cases r with
  | none =>
    unfold SRegs.defAt at h
    simp only at h
    split at h <;> first
      | (cases h; done)
      | (cases h; rw [den_none]; rw [SRegs.den.eq_def]; simp only [denOpt_none, denOpt_some]; rfl)
  | mk c0 c1 c2 c3 c4 c5 c7 =>
    unfold SRegs.defAt at h
    simp only at h
    split at h <;> first
      | (cases h; done)
      | (split at h <;> first
          | (cases h; done)
          | (cases h; rw [SRegs.den.eq_def, SRegs.den.eq_def]; simp only [denOpt_none, denOpt_some]; rfl))

theorem save_define {k k' : SCont} {f : SRegs → Option SRegs} {i : Nat} {v : Value} {silent : Bool}
    (hf : ∀ r r', f r = some r' → r.den.defineFromValue i v silent = .ok r'.den) (h : k.save f = some k') :
    k.den.defineCtr i v silent = .ok k'.den := by
  have gen : ∀ {k : SCont}, (match f .none with | some r => some (SCont.env k r) | none => none) = some k' →
      k.den.forceCdata = .envelope k.den OrdCregs.empty OrdCdata.empty → k.den.defineCtr i v silent = .ok k'.den := by
    intro k h hc
    split at h
    · rename_i r hr
      cases h
      have h2 := hf _ _ hr
      rw [den_none] at h2
      unfold Continuation.defineCtr
      simp only [hc, h2]
      simp only [SCont.den]; rfl
    · cases h
  cases k with
  | any => cases h
  | code t c r =>
    simp only [SCont.save] at h
    split at h
    · rename_i r' hr; cases h
      have h2 := hf _ _ hr
      simp only [SCont.den, Continuation.defineCtr, Continuation.forceCdata, h2]; rfl
    · cases h
  | env k r =>
    simp only [SCont.save] at h
    split at h
    · rename_i r' hr; cases h
      have h2 := hf _ _ hr
      simp only [SCont.den, Continuation.defineCtr, Continuation.forceCdata, h2]; rfl
    · cases h
  | clo t c r l na =>
    simp only [SCont.save] at h
    split at h
    · rename_i r' hr; cases h
      have h2 := hf _ _ hr
      simp only [SCont.den, Continuation.defineCtr, Continuation.forceCdata, h2]; rfl
    · cases h
  | _ => exact gen h (by simp only [SCont.den, Continuation.forceCdata])

def wSaveCtr (k : Nat) : Wp := fun _ K _ s => match s.c0.save (·.defAt (k &&& 15) s) with
  | some c => K (s.setC0 c)
  | none => False
theorem saveCtr_rule (k : Nat) : Rule (.saveCtr k) (wSaveCtr k) := by
  rule_start
  unfold wSaveCtr at hw
  split at hw
  · rename_i c hs
    have e := save_define (v := regVal s (k &&& 15)) (silent := decide (x.globalVersion ≥ 14)) (fun r r' h => defAt_den _ h) hs
    have h0 : x.regs = s.regs := h.den.regs
    generalize hD : x.regs.c0.defineCtr _ _ _ = D
    have hd : D = .ok c.den := by
      rw [← hD, ← e, show x.regs.c0 = s.c0.den by rw [h0]; rfl, h0]
      rfl
    rw [hd]
    exact Here.next (h.setC0 c) (hK _ hw)
  · exact hw.elim

/-! ## Methods: `CALLDICT`, `JMPDICT` -/

def wCallDict (k : Nat) : Wp := fun _ K _ s => callK s.c3 K (s.setStack (.int (Int.ofNat (k &&& 16383)) :: s.stack))
theorem callDict_rule (k : Nat) : Rule (.callDict k) (wCallDict k) := by
  rule_start
  refine Out.bind (Out.small h _ fun y hh => ?_)
  rw [run_get_bind, show y.regs.c3 = s.c3.den by rw [hh.den.regs]; cases s; rfl]
  exact Out.call hK hh (setStack_inCode hc) hw

def wJmpDict (k : Nat) : Wp := fun _ K _ s => jumpK s.c3 K (s.setStack (.int (Int.ofNat (k &&& 16383)) :: s.stack))
theorem jmpDict_rule (k : Nat) : Rule (.contExt (.jmpDict k)) (wJmpDict k) := by
  rule_start
  refine Out.bind (Out.small h _ fun y hh => ?_)
  rw [run_get_bind, show y.regs.c3 = s.c3.den by rw [hh.den.regs]; cases s; rfl]
  exact Out.jump hK hh hw

/-! ## `XCTOS` -/

def wXctos : Wp := fun _ K _ s => popCellK s.stack fun c l => K (s.setStack (.flag (c.special = true) inferInstance :: .slice c 0 0 0 :: l))
theorem xctos_rule : Rule .xctos wXctos := by
  rule_start
  pop_next Out.popCell'
  intro c l y hw hh
  have hl : ∀ {Q : Unit → VmState → Prop}, (∀ y, Here Γ x₀ R (s.setStack l) y → Q () y) →
      Out x₀ R (ExceptT.run (VM.registerCellLoadSpecial c) y) Q := by
    intro Q k
    unfold VM.registerCellLoadSpecial
    rw [VM.run_bind, VM.run_modify, VM.bindRes_ok, run_get_bind]
    exact Out.ite (fun _ => (hh.load c).err' (e := .outOfGas) (by decide)) (fun _ => Out.pure (k _ (hh.load c)))
  refine Out.bind (hl fun y hh => ?_)
  refine Out.bind (Out.push hh (.slice c 0 0 0) fun hh => ?_)
  exact Out.smallLast (K := K) hK hh (.flag (c.special = true) inferInstance) rfl (by last)

/-! ## The least and the greatest key, the next one -/

/-- The key of a dictionary as the instruction gives it. -/
def keyK (intKey : Bool) (f : SVal → Prop) : Prop := match intKey with
  | true => ∀ k : Int, f (.int k)
  | false => ∀ (c : Cell) (b r : Nat), f (.slice c b 0 r)
/-- A value of a dictionary: a slice, or the cell of a reference. -/
def valK (byRef : Bool) (f : SVal → Prop) : Prop := match byRef with
  | true => ∀ c : Cell, f (.cell c)
  | false => ∀ (c : Cell) (b r : Nat), f (.slice c b 0 r)

/-- The new root `o` of a stack that a `REM` leaves. -/
def RemShape (o : Option Cell) (s s' : Stack) : Prop :=
  (∃ f : Int, s' = (s.push (rootValue o)).push (.int (.num f))) ∨
    ∃ (v k : Value) (f : Int), s' = (((s.push (rootValue o)).push v).push k).push (.int (.num f))

theorem remMinMax_wf {a : Nat} (hrm : a &&& 16 = 16) {x y : VmState} (h : ExceptT.run (execInstr (.dictGetMinMax a)) x = (.ok (), y)) {s : Stack}
    {r : Option Cell} {m : Nat} (hs : x.stack = (s.push (rootValue r)).push (.int (.num m))) (hm : m ≤ 256) (hwf : Dict.WF r m)
    {o : Option Cell} (ho : RemShape o s y.stack) : Dict.WF o m := by
  cases r with
  | none =>
    -- nothing to take: the root stays
    have hb : (0 : Int) ≤ m ∧ (m : Int) ≤ (if (a &&& 4) = 4 then (if (a &&& 2) = 2 then 256 else 257) else 1023) := by
      split <;> (try split) <;> omega
    rw [Spec.dictGetMinMax_empty x s m a hs (decide_eq_true hb), if_pos (decide_eq_true hrm)] at h
    have hy : y.stack = (s.push (rootValue none)).push (.int (.num 0)) := by cases h; rfl
    rcases ho with ⟨f, ho⟩ | ⟨v', k', f, ho⟩
    · rw [hy] at ho
      rw [← rootValue_inj (push_inj (push_inj ho).1).2]; exact hwf
    · rw [hy] at ho
      have h1 := congrArg Array.size (push_inj ho).1
      simp at h1
  | some c =>
    have hb : (0 : Int) ≤ m ∧ (m : Int) ≤ (if (a &&& 4) = 4 then (if (a &&& 2) = 2 then 256 else 257) else 1023) := by
      split <;> (try split) <;> omega
    rw [run_minMax x s c m a hs hb] at h
    obtain ⟨-, h2, -, -⟩ := Steps.minMaxTail_wf (root := c) (n := m) hwf (decide ((a &&& 8) = 8)) (!decide ((a &&& 2) = 2)) (decide ((a &&& 16) = 16))
      (decide ((a &&& 1) = 1)) (decide ((a &&& 4) = 4)) { x with stack := s }
    simp only [Int.toNat_natCast] at h
    rw [h] at h2
    obtain ⟨v, key, _, _, hr⟩ := h2 () rfl
    rw [if_pos (by simpa using hrm)] at hr
    obtain ⟨r', _, _, _, hwf', hy⟩ := hr
    have hy : y.stack = pushFound (s.push (rootValue r')) v key _ _ _ := hy
    unfold pushFound at hy
    rcases ho with ⟨f, ho⟩ | ⟨v', k', f, ho⟩
    · rw [ho] at hy
      have h1 := (push_inj hy).1
      have h1 := congrArg Array.size h1
      simp at h1
    · rw [ho] at hy
      rw [rootValue_inj (push_inj (push_inj (push_inj (push_inj hy).1).1).1).2]; exact hwf'

/-- `Q`, where the new root `o` is one of a well-formed dictionary if the old one is (`wfK`), for keys of at most 256 bits. -/
def remK (l : List SVal) (o : Option Cell) (Q : Prop) : Prop :=
  match l with
  | n :: old :: _ => match n with
    | .int i => match i with
      | .ofNat m => match Nat.ble m 256 with
        | true => wfK n old o Q
        | false => Q
      | _ => Q
    | _ => Q
  | _ => Q

theorem remK_elim {l : List SVal} {n old : SVal} {o : Option Cell} {Q : Prop} (h : remK (n :: old :: l) o Q)
    (hf : ∀ (r : Option Cell) (m : Nat), n.den = .int (.num m) → old.den = rootValue r → m ≤ 256 → Dict.WF r m → Dict.WF o m) : Q := by
  unfold remK at h
  simp only at h
  split at h
  · split at h
    · rename_i m
      split at h
      · rename_i hb
        refine wfK_elim h fun r m' e1 e2 _ hw => hf r m' e1 e2 ?_ hw
        have : (Value.int (.num (Int.ofNat m))) = .int (.num m') := e1
        cases this
        exact Nat.le_of_ble_eq_true hb
      · exact h
    · exact h
  · exact h

/-- `DICT*MIN`, `DICT*MAX`, `...REMMIN`, `...REMMAX`. -/
def wMinMax (remove byRef intKey : Bool) : Wp := fun _ _ K' s => underK s.stack 2 fun l => match remove with
  | false => (keyK intKey fun k => valK byRef fun v => K' (s.setStack (.int (-1) :: k :: v :: l))) ∧ K' (s.setStack (.int 0 :: l))
  | true => ∀ o : Option Cell, remK s.stack o <| (keyK intKey fun k => valK byRef fun v => K' (s.setStack (.int (-1) :: k :: v :: .maybe o :: l))) ∧
      K' (s.setStack (.int 0 :: .maybe o :: l))

theorem minMax_rule (a : Nat) : Rule (.dictGetMinMax a) (wMinMax (decide (a &&& 16 = 16)) (decide (a &&& 1 = 1)) (decide (a &&& 4 = 4))) := by
  refine steps_rule' (Q := fun S S' => a &&& 16 = 16 → ∀ (s : Stack) (r : Option Cell) (m : Nat), S = (s.push (rootValue r)).push (.int (.num m)) →
    m ≤ 256 → Dict.WF r m → ∀ o, RemShape o s S' → Dict.WF o m) (DictTail.minMaxHandler_eq a) (Steps.minMax a)
    (fun x y h hrm s r m hs hm hwf o ho => remMinMax_wf hrm h hs hm hwf ho) ?_
  rintro Γ K K' s hw s' ⟨s0, v1, v2, h, hok⟩ hq
  obtain ⟨w1, w2, l, e, rfl⟩ := under2 h
  have hq : decide (a &&& 16 = 16) = true → ∀ (r : Option Cell) (m : Nat), w1.den = .int (.num m) → w2.den = rootValue r → m ≤ 256 → Dict.WF r m →
      ∀ o, RemShape o (denStack l) s' → Dict.WF o m := fun hrm r m e1 e2 hm hwf o ho =>
    hq (by simpa using hrm) (denStack l) r m (by rw [e]; show ((denStack l).push w2.den).push w1.den = _; rw [e1, e2]) hm hwf o ho
  revert hw hok hq
  generalize decide (a &&& 16 = 16) = rm
  generalize decide (a &&& 1 = 1) = br
  generalize decide (a &&& 4 = 4) = ik
  intro hw hok hq
  unfold wMinMax at hw
  rw [e] at hw
  cases rm <;> cases br <;> cases ik <;> simp only [underK, keyK, valK] at hw <;> simp only [MinMaxOk] at hok
  · rcases hok with ⟨v, k, rfl⟩ | rfl
    · exact ⟨.int (-1) :: .slice k.cell k.bitPos 0 k.refPos :: .slice v.cell v.bitPos 0 v.refPos :: l, rfl, Or.inr (hw.1 _ _ _ _ _ _)⟩
    · exact ⟨_, rfl, Or.inr hw.2⟩
  · rcases hok with ⟨v, k, rfl⟩ | rfl
    · exact ⟨.int (-1) :: .int k :: .slice v.cell v.bitPos 0 v.refPos :: l, rfl, Or.inr (hw.1 _ _ _ _)⟩
    · exact ⟨_, rfl, Or.inr hw.2⟩
  · rcases hok with ⟨v, k, rfl⟩ | rfl
    · exact ⟨.int (-1) :: .slice k.cell k.bitPos 0 k.refPos :: .cell v :: l, rfl, Or.inr (hw.1 _ _ _ _)⟩
    · exact ⟨_, rfl, Or.inr hw.2⟩
  · rcases hok with ⟨v, k, rfl⟩ | rfl
    · exact ⟨.int (-1) :: .int k :: .cell v :: l, rfl, Or.inr (hw.1 _ _)⟩
    · exact ⟨_, rfl, Or.inr hw.2⟩
  · rcases hok with ⟨v, k, rfl⟩ | ⟨r, v, k, rfl⟩ | rfl | ⟨r, rfl⟩
    · exact ⟨.int (-1) :: .slice k.cell k.bitPos 0 k.refPos :: .slice v.cell v.bitPos 0 v.refPos :: .maybe none :: l, rfl, Or.inr ((remK_elim (hw none) fun r m e1 e2 hm hwf => hq rfl r m e1 e2 hm hwf _ (Or.inr ⟨_, _, _, rfl⟩)).1 _ _ _ _ _ _)⟩
    · exact ⟨.int (-1) :: .slice k.cell k.bitPos 0 k.refPos :: .slice v.cell v.bitPos 0 v.refPos :: .maybe (some r) :: l, rfl, Or.inr ((remK_elim (hw (some r)) fun r' m e1 e2 hm hwf => hq rfl r' m e1 e2 hm hwf _ (Or.inr ⟨_, _, _, rfl⟩)).1 _ _ _ _ _ _)⟩
    · exact ⟨_, rfl, Or.inr (remK_elim (hw none) fun r m e1 e2 hm hwf => hq rfl r m e1 e2 hm hwf _ (Or.inl ⟨_, rfl⟩)).2⟩
    · exact ⟨_, rfl, Or.inr (remK_elim (hw (some r)) fun r' m e1 e2 hm hwf => hq rfl r' m e1 e2 hm hwf _ (Or.inl ⟨_, rfl⟩)).2⟩
  · rcases hok with ⟨v, k, rfl⟩ | ⟨r, v, k, rfl⟩ | rfl | ⟨r, rfl⟩
    · exact ⟨.int (-1) :: .int k :: .slice v.cell v.bitPos 0 v.refPos :: .maybe none :: l, rfl, Or.inr ((remK_elim (hw none) fun r m e1 e2 hm hwf => hq rfl r m e1 e2 hm hwf _ (Or.inr ⟨_, _, _, rfl⟩)).1 _ _ _ _)⟩
    · exact ⟨.int (-1) :: .int k :: .slice v.cell v.bitPos 0 v.refPos :: .maybe (some r) :: l, rfl, Or.inr ((remK_elim (hw (some r)) fun r' m e1 e2 hm hwf => hq rfl r' m e1 e2 hm hwf _ (Or.inr ⟨_, _, _, rfl⟩)).1 _ _ _ _)⟩
    · exact ⟨_, rfl, Or.inr (remK_elim (hw none) fun r m e1 e2 hm hwf => hq rfl r m e1 e2 hm hwf _ (Or.inl ⟨_, rfl⟩)).2⟩
    · exact ⟨_, rfl, Or.inr (remK_elim (hw (some r)) fun r' m e1 e2 hm hwf => hq rfl r' m e1 e2 hm hwf _ (Or.inl ⟨_, rfl⟩)).2⟩
  · rcases hok with ⟨v, k, rfl⟩ | ⟨r, v, k, rfl⟩ | rfl | ⟨r, rfl⟩
    · exact ⟨.int (-1) :: .slice k.cell k.bitPos 0 k.refPos :: .cell v :: .maybe none :: l, rfl, Or.inr ((remK_elim (hw none) fun r m e1 e2 hm hwf => hq rfl r m e1 e2 hm hwf _ (Or.inr ⟨_, _, _, rfl⟩)).1 _ _ _ _)⟩
    · exact ⟨.int (-1) :: .slice k.cell k.bitPos 0 k.refPos :: .cell v :: .maybe (some r) :: l, rfl, Or.inr ((remK_elim (hw (some r)) fun r' m e1 e2 hm hwf => hq rfl r' m e1 e2 hm hwf _ (Or.inr ⟨_, _, _, rfl⟩)).1 _ _ _ _)⟩
    · exact ⟨_, rfl, Or.inr (remK_elim (hw none) fun r m e1 e2 hm hwf => hq rfl r m e1 e2 hm hwf _ (Or.inl ⟨_, rfl⟩)).2⟩
    · exact ⟨_, rfl, Or.inr (remK_elim (hw (some r)) fun r' m e1 e2 hm hwf => hq rfl r' m e1 e2 hm hwf _ (Or.inl ⟨_, rfl⟩)).2⟩
  · rcases hok with ⟨v, k, rfl⟩ | ⟨r, v, k, rfl⟩ | rfl | ⟨r, rfl⟩
    · exact ⟨.int (-1) :: .int k :: .cell v :: .maybe none :: l, rfl, Or.inr ((remK_elim (hw none) fun r m e1 e2 hm hwf => hq rfl r m e1 e2 hm hwf _ (Or.inr ⟨_, _, _, rfl⟩)).1 _ _)⟩
    · exact ⟨.int (-1) :: .int k :: .cell v :: .maybe (some r) :: l, rfl, Or.inr ((remK_elim (hw (some r)) fun r' m e1 e2 hm hwf => hq rfl r' m e1 e2 hm hwf _ (Or.inr ⟨_, _, _, rfl⟩)).1 _ _)⟩
    · exact ⟨_, rfl, Or.inr (remK_elim (hw none) fun r m e1 e2 hm hwf => hq rfl r m e1 e2 hm hwf _ (Or.inl ⟨_, rfl⟩)).2⟩
    · exact ⟨_, rfl, Or.inr (remK_elim (hw (some r)) fun r' m e1 e2 hm hwf => hq rfl r' m e1 e2 hm hwf _ (Or.inl ⟨_, rfl⟩)).2⟩

/-- `DICT*GETNEXT`, `...PREV`, `...EQ`. -/
def wNear (intKey : Bool) : Wp := fun _ _ K' s => underK s.stack 3 fun l =>
  (keyK intKey fun k => ∀ (c : Cell) (b r : Nat), K' (s.setStack (.int (-1) :: k :: .slice c b 0 r :: l))) ∧ K' (s.setStack (.int 0 :: l))
theorem near_rule (a : Nat) : Rule (.dictGetNear a) (wNear (decide (a &&& 8 = 8))) := by
  refine steps_rule (DictTail.nearHandler_eq a) (Steps.near a) ?_
  rintro Γ K K' s hw s' ⟨s0, v1, v2, v3, h, hok⟩
  obtain ⟨w1, w2, w3, l, e, rfl⟩ := under3 h
  revert hw hok
  generalize decide (a &&& 8 = 8) = ik
  intro hw hok
  unfold wNear at hw
  rw [e] at hw
  cases ik <;> simp only [underK, keyK] at hw <;> simp only [NearOk] at hok
  · rcases hok with ⟨v, k, rfl⟩ | rfl
    · exact ⟨.int (-1) :: .slice k.cell k.bitPos 0 k.refPos :: .slice v.cell v.bitPos 0 v.refPos :: l, rfl, Or.inr (hw.1 _ _ _ _ _ _)⟩
    · exact ⟨_, rfl, Or.inr hw.2⟩
  · rcases hok with ⟨v, k, rfl⟩ | rfl
    · exact ⟨.int (-1) :: .int k :: .slice v.cell v.bitPos 0 v.refPos :: l, rfl, Or.inr (hw.1 _ _ _ _)⟩
    · exact ⟨_, rfl, Or.inr hw.2⟩

/-! ## Two nulls -/

theorem nulls2 {cond : Bool} {Γ : Ctx} {n : Nat} {K' : SState → Prop} (hK' : ∀ s, K' s → Later Γ n s)
    {s : SState} {x₀ : VmState} {R : Array BitString} {x : VmState} (h : Here Γ x₀ R s x) (hw : ∃ K, wNullSwap cond 2 Γ K K' s) :
    Out x₀ R (ExceptT.run (VM.execNullSwapIf cond 0 2) x) (fun _ y => Next Γ x₀ R n y) := by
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
  have nul : ∀ {y : VmState}, Here Γ x₀ R (s.setStack l) y → K' (s.setStack (.int i :: .null :: .null :: l)) →
      Out x₀ R (ExceptT.run (VM.push .null >>= fun _ => VM.push .null >>= fun _ => VM.push (.int (.num i))) y) (fun _ y => Next Γ x₀ R n y) := by
    intro y hh hw
    refine Out.bind (Out.push hh .null fun hh => ?_)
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

theorem nullSwapIf2_rule : Rule .nullSwapIf2 (wNullSwap true 2) := by rule_start; exact nulls2 hK' h ⟨_, hw⟩
theorem nullSwapIfNot2_rule : Rule .nullSwapIfNot2 (wNullSwap false 2) := by rule_start; exact nulls2 hK' h ⟨_, hw⟩

/-! ## `THROWANY` -/

/-- An exception with a number from the stack: only 0 and 1, a normal exit, go on. -/
def throwAnyK (K' : SState → Prop) (e : Nat) (s : SState) : Prop := (e = 0 → K' (s.thrown 0)) ∧ (e = 1 → K' (s.thrown 1))

theorem Out.throwNum {Γ : Ctx} {x₀ : VmState} {R : Array BitString} {s : SState} {x : VmState} {n : Nat} {K' : SState → Prop}
    (hK' : ∀ s, K' s → Later Γ n s) (hH : s.Handled Γ n) (h : Here Γ x₀ R s x) {e : Nat} (hw : throwAnyK K' e s) :
    Out x₀ R (ExceptT.run (VM.throwToHandler fun st => st.throwException (Int.ofNat e)) x) (fun _ y => Next Γ x₀ R n y) := by
  refine Out.throwToHandler hK' hH h ?_
  unfold throwK
  split
  · trivial
  · rename_i he
    have he : ¬2 ≤ Int.ofNat e := by simpa using he
    simp only [Int.ofNat_eq_coe] at he
    rcases (by omega : e = 0 ∨ e = 1) with h1 | h1
    · subst h1; exact hw.1 rfl
    · subst h1; exact hw.2 rfl

/-- `THROWANY`, `THROWANYIF`, `THROWANYIFNOT`. -/
def wThrowAny (cond t : Bool) : Wp := fun _ _ K' s => match cond with
  | false => popNatK s.stack 65535 fun e l => throwAnyK K' e (s.setStack l)
  | true => popBoolK s.stack fun p _ l => popNatK l 65535 fun e l => match t with
    | true => (p → throwAnyK K' e (s.setStack l)) ∧ (¬p → K' (s.setStack l))
    | false => (¬p → throwAnyK K' e (s.setStack l)) ∧ (p → K' (s.setStack l))

theorem throwAny_rule (cond t : Bool) (ht : cond = false → t = false) : Rule (.throwAny false cond t) (wThrowAny cond t) := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  unfold wThrowAny at hw
  cases cond with
  | false =>
    obtain rfl := ht rfl
    simp only at hw
    refine Out.bind (Out.pure ?_)
    pop_next Out.popNat'
    intro e l y _ hw hh
    exact Out.throwNum hK' (hH.setStack _) hh hw
  | true =>
    simp only at hw
    pop_next Out.popBool'
    intro p d l y hw hh
    pop_next Out.popNat'
    intro e l y _ hw hh
    rw [setStack_setStack] at hh
    cases t with
    | true =>
      refine Out.ite (fun hp => ?_) (fun hp => ?_)
      · exact Out.pure (hh.next (hK' _ (hw.2 (by simpa using hp))))
      · exact Out.throwNum hK' (hH.setStack _) hh (hw.1 (by simpa using hp))
    | false =>
      refine Out.ite (fun hp => ?_) (fun hp => ?_)
      · exact Out.pure (hh.next (hK' _ (hw.2 (by simpa using hp))))
      · exact Out.throwNum hK' (hH.setStack _) hh (hw.1 (by simpa using hp))

end TvmLean.Engine
