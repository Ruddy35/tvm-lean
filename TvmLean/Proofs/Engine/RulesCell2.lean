import TvmLean.Proofs.Engine.RulesStack2

/-!
# The engine: more rules of cells, slices and builders
-/

namespace TvmLean.Engine

open TvmLean Framed

section
variable {Γ : Ctx} {x₀ : VmState} {R : Array BitString} {s : SState} {x : VmState} {n : Nat}

/-- `VM.popMaybeCell`: a cell or null. -/
def popMaybeK (l : List SVal) (f : Option Cell → List SVal → Prop) : Prop :=
  match l with
  | [] => True
  | v :: l => match v with
    | .null => f none l
    | .cell c => f (some c) l
    | .maybe o => f o l
    | .any v => ∀ o, v = (SVal.maybe o).den → f o l
    | _ => True

/-- The second half of `VM.popMaybeCell`. -/
def maybeOf (v : Value) : VM (Option Cell) := match v with
  | .null => return none
  | .cell c => return some c
  | _ => throw .typeChk

/-- `VM.pushSmallInt` in the middle of a handler. -/
theorem Out.small (h : Here Γ x₀ R s x) (n : Int) {Q : Unit → VmState → Prop}
    (k : ∀ y, Here Γ x₀ R (s.setStack (.int n :: s.stack)) y → Q () y) : Out x₀ R (ExceptT.run (VM.pushSmallInt n) x) Q :=
  Out.push h (.int n) fun hh => k _ hh

theorem Out.popMaybe' {l : List SVal} {F : Option Cell → List SVal → Prop} (h : Here Γ x₀ R s x) (hl : s.stack = l) (hw : popMaybeK l F)
    {Q : Option Cell → VmState → Prop} (k : ∀ i l y, F i l → Here Γ x₀ R (s.setStack l) y → Q i y) :
    Out x₀ R (ExceptT.run VM.popMaybeCell x) Q := by
  subst hl
  have hp : Out x₀ R (ExceptT.run VM.pop x) (fun v y => Out x₀ R (ExceptT.run (maybeOf v) y) Q) := by
    refine Out.pop h (F := fun v l => popMaybeK (v :: l) F) (by unfold popMaybeK at hw ⊢; exact hw) ?_
    intro v l hv hh
    have he : ∀ y, y = { x with stack := denStack l } → Err x₀ R .typeChk y := fun y hy => by rw [hy]; exact h.err (by decide) _
    cases v with
    | null => exact k none l _ hv hh
    | cell c => exact k (some c) l _ hv hh
    | maybe o => cases o with
      | none => exact k none l _ hv hh
      | some c => exact k (some c) l _ hv hh
    | any v =>
      cases v with
      | null => exact k none l _ (hv none rfl) hh
      | cell c => exact k (some c) l _ (hv (some c) rfl) hh
      | _ => exact he _ rfl
    | _ => exact he _ rfl
  exact Out.bind hp

/-- `VM.popIntFinite`. -/
def popFinK (l : List SVal) (f : Int → List SVal → Prop) : Prop :=
  match l with
  | [] => True
  | v :: l => match v with
    | .int n => f n l
    | .flag p _ => f (if p then -1 else 0) l
    | .any v => ∀ n, v = .int (.num n) → f n l
    | _ => True

theorem Out.popFin' {l : List SVal} {F : Int → List SVal → Prop} (h : Here Γ x₀ R s x) (hl : s.stack = l) (hw : popFinK l F)
    {Q : Int → VmState → Prop} (k : ∀ i l y, F i l → Here Γ x₀ R (s.setStack l) y → Q i y) :
    Out x₀ R (ExceptT.run VM.popIntFinite x) Q := by
  subst hl
  have hw' : popIntK s.stack fun i l => ∀ n, i = .num n → F n l := by
    unfold popFinK at hw
    unfold popIntK
    split at hw
    · rename_i e; rw [e]; trivial
    · rename_i v l e
      rw [e]
      cases v with
      | int n => intro m e; cases e; exact hw
      | flag p d => intro m e; cases e; exact hw
      | nan => intro m e; cases e
      | any v => exact ⟨fun n e m e' => by cases e'; exact hw n e, fun _ m e' => by cases e'⟩
      | _ => trivial
  unfold VM.popIntFinite
  refine Out.bind (Out.popInt' h rfl hw' ?_)
  intro i l y hw hh
  cases i with
  | nan => exact hh.err' (e := .intOv) (by decide)
  | num n => exact Out.pure (k n l y (hw n rfl) hh)

end

/-! ## Slices: their size, parts -/

def wSbits : Wp := fun _ K _ s => popSliceK s.stack fun c b o _ l => K (s.setStack (.int (Int.ofNat (c.bits.size - (b + o))) :: l))
theorem sbits_rule : Rule .sbits wSbits := by
  rule_start
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  exact Out.smallLast (K := K) hK hh (.int _) rfl (by last)

def wSbitrefs : Wp := fun _ K _ s => popSliceK s.stack fun c b o r l =>
  K (s.setStack (.int (Int.ofNat (c.refs.size - r)) :: .int (Int.ofNat (c.bits.size - (b + o))) :: l))
theorem sbitrefs_rule : Rule .sbitrefs wSbitrefs := by
  rule_start
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  refine Out.bind (Out.small hh _ fun y hh => ?_)
  exact Out.smallLast (K := K) hK hh (.int _) rfl (by last)

/-- `SEMPTY`. -/
def wSempty : Wp := fun _ K _ s => popSliceK s.stack fun c b o r l =>
  K (s.setStack (.flag (c.bits.size ≤ b + o ∧ c.refs.size ≤ r) inferInstance :: l))
theorem sempty_rule : Rule .sempty wSempty := by
  rule_start
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  refine Out.smallLast (K := K) hK hh (.flag (c.bits.size ≤ b + o ∧ c.refs.size ≤ r) inferInstance) ?_ (by last)
  simp only [SVal.den, Slice.bitsRemaining, Slice.refsRemaining]
  congr 2
  by_cases h : c.bits.size ≤ b + o ∧ c.refs.size ≤ r
  · simp [h, Nat.sub_eq_zero_iff_le]
  · rw [if_neg h, if_neg (by simpa [Nat.sub_eq_zero_iff_le] using h)]

def wSdskipfirst : Wp := fun _ K _ s => popNatK s.stack 1023 fun k l => popSliceK l fun c b o r l =>
  b + (o + k) ≤ c.bits.size → K (s.setStack (.slice c b (o + k) r :: l))
theorem sdskipfirst_rule : Rule .sdskipfirst wSdskipfirst := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popNat'
  intro k l y _ hw hh
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  refine Out.ite (fun hb => ?_) (fun _ => hh.err' (e := .cellUnd) (by decide))
  have hw := hw (by simpa [Slice.haveBits, Nat.add_assoc] using hb)
  exact Out.pushLast (K := K) hK hh (.slice c b (o + k) r) (by simp only [SVal.den, Slice.advanceBits, Nat.add_assoc]) (by last)

/-- `SDCUTFIRST`. -/
def wSdcutfirst : Wp := fun _ K _ s => popNatK s.stack 1023 fun k l => popSliceK l fun c b o r l =>
  b + (o + k) ≤ c.bits.size → K (s.setStack (.slice (Cell.mkOrdinary (Slice.readBits ⟨c, b + o, r⟩ k) #[]) 0 0 0 :: l))
theorem sdcutfirst_rule : Rule .sdcutfirst wSdcutfirst := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popNat'
  intro k l y _ hw hh
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  refine Out.ite (fun hb => ?_) (fun _ => hh.err' (e := .cellUnd) (by decide))
  have hw := hw (by simpa [Slice.haveBits, Nat.add_assoc] using hb)
  exact Out.pushLast (K := K) hK hh (.slice _ 0 0 0) rfl (by last)

/-- `SDCUTLAST`. -/
def wSdcutlast : Wp := fun _ K _ s => popNatK s.stack 1023 fun k l => popSliceK l fun c b o r l =>
  k ≤ c.bits.size - (b + o) → K (s.setStack (.slice (Cell.mkOrdinary (Slice.readBits ⟨c, b + o + (c.bits.size - (b + o) - k), r⟩ k) #[]) 0 0 0 :: l))
theorem sdcutlast_rule : Rule .sdcutlast wSdcutlast := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popNat'
  intro k l y _ hw hh
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  refine Out.ite (fun hb => ?_) (fun _ => hh.err' (e := .cellUnd) (by decide))
  have hw := hw hb
  exact Out.pushLast (K := K) hK hh (.slice _ 0 0 0) rfl (by last)

/-- `PLDREFIDX k`. -/
def wPldRefIdx (k : Nat) : Wp := fun _ K _ s => popSliceK s.stack fun c _ _ r l => r + (k + 1) ≤ c.refs.size →
  K (s.setStack (.cell c.refs[r + k]! :: l))
theorem pldRefIdx_rule (k : Nat) : Rule (.pldRefIdx k) (wPldRefIdx k) := by
  rule_start
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  refine Out.ite (fun hb => ?_) (fun _ => hh.err' (e := .cellUnd) (by decide))
  refine Out.ite (fun _ => ?_) (fun _ => hh.err' (e := .cellUnd) (by decide))
  have hw := hw (by simpa [Slice.haveRefs] using hb)
  exact Out.pushLast (K := K) hK hh (.cell _) rfl (by last)

/-- `SDEQ`. -/
def wSdEq : Wp := fun _ K _ s => popSliceK s.stack fun c2 b2 o2 r2 l => popSliceK l fun c1 b1 o1 r1 l =>
  K (s.setStack (.flag ((Slice.readBits ⟨c1, b1 + o1, r1⟩ (Slice.bitsRemaining ⟨c1, b1 + o1, r1⟩) ==
    Slice.readBits ⟨c2, b2 + o2, r2⟩ (Slice.bitsRemaining ⟨c2, b2 + o2, r2⟩)) = true) inferInstance :: l))
theorem sdEq_rule : Rule .sdEq wSdEq := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popSlice'
  intro c2 b2 o2 r2 l y hw hh
  pop_next Out.popSlice'
  intro c1 b1 o1 r1 l y hw hh
  exact Out.smallLast (K := K) hK hh (.flag _ _) rfl (by last)

/-! ## References, dictionaries in slices -/

/-- The optional reference at the start of a slice (`LDDICT`): there if the bit is set. -/
def dictRef (c : Cell) (p r : Nat) : Option Cell := if (Slice.readBits ⟨c, p, r⟩ 1)[0]! = true then some c.refs[r]! else none
/-- The references it takes. -/
def dictRefs (c : Cell) (p r : Nat) : Nat := if (Slice.readBits ⟨c, p, r⟩ 1)[0]! = true then 1 else 0

def wLddict (preload : Bool) : Wp := fun _ K _ s => popSliceK s.stack fun c b o r l =>
  b + (o + 1) ≤ c.bits.size → r + dictRefs c (b + o) r ≤ c.refs.size → match preload with
    | true => K (s.setStack (.maybe (dictRef c (b + o) r) :: l))
    | false => K (s.setStack (.slice c b (o + 1) (r + dictRefs c (b + o) r) :: .maybe (dictRef c (b + o) r) :: l))

theorem lddict_rule (preload : Bool) : Rule (.lddict preload false) (wLddict preload) := by
  rule_start
  pop_next Out.popSlice'
  intro c b o r l y hw hh
  refine Out.ite (fun _ => hh.err' (e := .cellUnd) (by decide)) (fun hb => ?_)
  have hb : b + (o + 1) ≤ c.bits.size ∧ r + dictRefs c (b + o) r ≤ c.refs.size := by
    unfold dictRefs
    by_cases h1 : Slice.haveBits ⟨c, b + o, r⟩ 1 = true
    · rw [if_pos h1] at hb
      simp only [Slice.haveBits, decide_eq_true_eq, Nat.add_assoc] at h1
      exact ⟨h1, by simpa [Slice.haveRefs] using hb⟩
    · rw [if_neg h1] at hb; simp at hb
  have hw := hw hb.1 hb.2
  have ev : ∀ (y' : VmState) {f : VM Unit} {Q : Unit → VmState → Prop}, Here Γ x₀ R (s.setStack l) y' →
      (∀ y'', Here Γ x₀ R (s.setStack (.maybe (dictRef c (b + o) r) :: l)) y'' → Out x₀ R (ExceptT.run f y'') Q) →
      Out x₀ R (ExceptT.run (VM.push (SVal.maybe (dictRef c (b + o) r)).den >>= fun _ => f) y') Q := fun y' f Q h1 h2 =>
    Out.bind (Out.push h1 (.maybe (dictRef c (b + o) r)) fun hh => h2 _ (by simpa only [setStack_setStack, setStack_stack] using hh))
  have eb : Value.slice ⟨c, b + o + 1, r + dictRefs c (b + o) r⟩ = (SVal.slice c b (o + 1) (r + dictRefs c (b + o) r)).den := by
    simp only [SVal.den, Nat.add_assoc]
  have hd : ∀ v : Value, v = (SVal.maybe (dictRef c (b + o) r)).den → v = (SVal.maybe (dictRef c (b + o) r)).den := fun _ h => h
  refine Out.ite (fun h1 => ?_) (fun h1 => ?_)
  · have e : Value.cell c.refs[r]! = (SVal.maybe (dictRef c (b + o) r)).den := by unfold dictRef; rw [if_pos h1]; rfl
    show Out x₀ R (ExceptT.run (VM.push (.cell c.refs[r]!) >>= _) y) _
    rw [e]
    refine ev y hh fun y hh => ?_
    cases preload with
    | true => exact Out.bind (Out.pure (Out.pure (hh.next (hK _ hw))))
    | false =>
      refine Out.bind (Out.push (v := .slice c b (o + 1) (r + dictRefs c (b + o) r)) hh fun hh => ?_)
      exact Out.pure (hh.next (hK _ (by last)))
  · have e : Value.null = (SVal.maybe (dictRef c (b + o) r)).den := by unfold dictRef; rw [if_neg h1]; rfl
    show Out x₀ R (ExceptT.run (VM.push .null >>= _) y) _
    rw [e]
    refine ev y hh fun y hh => ?_
    cases preload with
    | true => exact Out.bind (Out.pure (Out.pure (hh.next (hK _ hw))))
    | false =>
      refine Out.bind (Out.push (v := .slice c b (o + 1) (r + dictRefs c (b + o) r)) hh fun hh => ?_)
      exact Out.pure (hh.next (hK _ (by last)))

/-- The cell of an optional reference is a term. -/
theorem some_ref {P : Cell → Prop} (c : Cell) (p r : Nat) (h : dictRef c p r = some c.refs[r]! → P c.refs[r]!) : ∀ d, dictRef c p r = some d → P d := by
  intro d e
  have hd : d = c.refs[r]! := by
    unfold dictRef at e
    split at e
    · exact (Option.some.inj e).symm
    · cases e
  subst hd
  exact h e

/-- `opt_cases` for an optional reference: the cell is a term. -/
theorem opt_cases_ref {f : Cell → Prop} {g : Prop} (c : Cell) (p r : Nat) (h : dictRef c p r = none → g) (h' : dictRef c p r = some c.refs[r]! → f c.refs[r]!) :
    Option.rec (motive := fun _ => Prop) g f (dictRef c p r) := by
  cases e : dictRef c p r with
  | none => exact h e
  | some d =>
    have hd : d = c.refs[r]! := by
      unfold dictRef at e
      split at e
      · exact (Option.some.inj e).symm
      · cases e
    subst hd
    exact h' e

end TvmLean.Engine
