import TvmLean.Proofs.Engine.Handler

/-!
# The engine: what is left to prove of an instruction

`Rule i w`: whatever `w K K' s` says, if every state `K` or `K'` holds of is good, the instruction `i` run in a
state `s` stands for is fine (`FineH`: an exception goes to a handler that is, after a success the
run goes on in a good state). `w` is made of the functions below, one for each primitive of the
handlers (`popIntK` for `VM.popInt`, ...), in the order of the handler, each with its theorem (`..._bind`), so
that a rule is proved along the handler. They are written with one match each, for the kernel evaluates them;
a branch that ends in an exception is `True`: the handler is shown to be fine once (Handler.lean).
-/

namespace TvmLean.Engine

open TvmLean Framed

/-! ## Programs of the VM on a symbolic state -/

/-- An exception `e` with the state `y`, for the handler of the state `x₀` the instruction started from. `R`: the libraries refused in the
step. -/
def Err (x₀ : VmState) (R : Array BitString) (e : Excno) (y : VmState) : Prop :=
  y.cstate = x₀.cstate ∧ y.librariesRefused = R ∧ (x₀.maxLibraryLoads = none → y.librariesMissed = #[]) ∧
    2 ≤ e.toInt ∧ SameEnv x₀ y

/-- The outcome `m` of a program of the VM: an exception that ends the run, or a value and a state of which `Q`
holds. -/
def Out {α : Type} (x₀ : VmState) (R : Array BitString) (m : Except Excno α × VmState) (Q : α → VmState → Prop) : Prop :=
  match m with
  | (.ok a, y) => Q a y
  | (.error e, y) => Err x₀ R e y

/-- The state `x` inside an instruction, `s` its symbolic state. -/
structure Here (Γ : Ctx) (x₀ : VmState) (R : Array BitString) (s : SState) (x : VmState) : Prop where
  den : Den Γ s x
  env : SameEnv x₀ x
  com : x.cstate = x₀.cstate
  mll₀ : x₀.maxLibraryLoads = Γ.mll
  refused : x.librariesRefused = R
  missed : Γ.mll = none → x.librariesMissed = #[]

/-- The state `x` after an instruction: as `Here`, with any handler. -/
structure After (Γ : Ctx) (x₀ : VmState) (R : Array BitString) (s : SState) (x : VmState) : Prop where
  den : Den Γ s x
  com : x.cstate = x₀.cstate
  mll₀ : x₀.maxLibraryLoads = Γ.mll
  refused : x.librariesRefused = R
  missed : Γ.mll = none → x.librariesMissed = #[]

/-- What an instruction has to lead to: a state that is good later. -/
def Next (Γ : Ctx) (x₀ : VmState) (R : Array BitString) (n : Nat) (y : VmState) : Prop :=
  ∃ s, After Γ x₀ R s y ∧ Later Γ n s

abbrev Wp := Ctx → (SState → Prop) → (SState → Prop) → SState → Prop

/-- The run is in the code: the continuation the rest of the code of an instruction is. -/
def SState.InCode (s : SState) : Prop := ∃ (r : Slice) (c : Code r), s.cc = .code r c .none

/-- The handler of the exceptions of the instruction that runs in `s` is fine. -/
structure SState.Handled (s : SState) (Γ : Ctx) (n : Nat) : Prop where
  ok : Handler Γ n s.c2 s.c1
  ch : s.ch = 0

theorem SState.Handled.setStack {s : SState} {Γ : Ctx} {n : Nat} (h : s.Handled Γ n) (l : List SVal) : (s.setStack l).Handled Γ n := by
  cases s; exact ⟨h.ok, h.ch⟩

/-- The rule `w` for the instruction `i`. -/
def Rule (i : Instr) (w : Wp) : Prop :=
  ∀ (Γ : Ctx) (n : Nat) (K K' : SState → Prop), Γ.Ok → (∀ s, K s → Later Γ n s) → (∀ s, K' s → Later Γ n s) →
    ∀ (s : SState) (x₀ : VmState) (R : Array BitString) (x : VmState), Here Γ x₀ R s x → s.InCode → s.Handled Γ n → w Γ K K' s →
      Out x₀ R (ExceptT.run (execInstr i) x) (fun _ y => Next Γ x₀ R n y)

theorem Out.fine {Γ : Ctx} {x₀ : VmState} {R : Array BitString} {n : Nat} {m : Except Excno Unit × VmState} (hr : RaiseOk Γ.P n x₀)
    (h : Out x₀ R m (fun _ y => Next Γ x₀ R n y)) : FineH Γ.P x₀.cstate n R x₀.maxLibraryLoads m := by
  rcases m with ⟨_ | _, y⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨h1, h2, h3, hr _ _ R h5 h2 h3 h4⟩
  · obtain ⟨s, hs, hl⟩ := h
    refine ⟨hs.com, hs.refused, by rw [hs.mll₀]; exact hs.missed, ?_⟩
    intro g lc ll ck m hm
    have hd := hs.den
    exact hl.good m hm _ ⟨hd.stack, hd.regs, hd.cc, hd.cp, hd.gv, hd.libs, hd.mll, hd.chain, hd.com⟩ rfl rfl

/-! ## The primitives -/

section
variable {α β : Type} {Γ : Ctx} {x₀ : VmState} {R : Array BitString} {s : SState} {x : VmState} {Q : α → VmState → Prop}

theorem Out.bind {m : VM β} {f : β → VM α}
    (h : Out x₀ R (ExceptT.run m x) (fun b y => Out x₀ R (ExceptT.run (f b) y) Q)) :
    Out x₀ R (ExceptT.run (m >>= f) x) Q := by
  rw [VM.run_bind]
  revert h
  generalize ExceptT.run m x = r
  intro h
  rcases r with ⟨_ | _, y⟩
  · exact h
  · exact h

theorem Out.mono {m : Except Excno α × VmState} {Q' : α → VmState → Prop} (h : Out x₀ R m Q)
    (hq : ∀ a y, Q a y → Q' a y) : Out x₀ R m Q' := by
  rcases m with ⟨_ | _, y⟩
  · exact h
  · exact hq _ _ h

/-- An exception in a state that differs in the stack (and the gas) only. -/
theorem Here.err (h : Here Γ x₀ R s x) {e : Excno} (he : 2 ≤ e.toInt) (l : Stack) :
    Err x₀ R e { x with stack := l } :=
  ⟨h.com, h.refused, by rw [h.mll₀]; exact h.missed, he, h.env⟩

theorem Here.err' (h : Here Γ x₀ R s x) {e : Excno} (he : 2 ≤ e.toInt) : Err x₀ R e x :=
  ⟨h.com, h.refused, by rw [h.mll₀]; exact h.missed, he, h.env⟩

theorem setStack_ch (l : List SVal) : (s.setStack l).ch = s.ch := by cases s; rfl
theorem setStack_cc (l : List SVal) : (s.setStack l).cc = s.cc := by cases s; rfl
theorem setStack_stack (l : List SVal) : (s.setStack l).stack = l := by cases s; rfl
theorem setStack_regs (l : List SVal) : (s.setStack l).regs = s.regs := by cases s; rfl

theorem setStack_inCode {l : List SVal} (h : s.InCode) : (s.setStack l).InCode := by
  obtain ⟨r, c, h⟩ := h
  exact ⟨r, c, by rw [setStack_cc, h]⟩

/-- The stack changed. -/
theorem Here.setStack (h : Here Γ x₀ R s x) (l : List SVal) : Here Γ x₀ R (s.setStack l) { x with stack := denStack l } := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10, h11, h12, h13, h14⟩ := h
  refine ⟨⟨?_, ?_, ?_, h4, h5, h6, h7, by rw [setStack_ch]; exact h8, h9⟩, h10, h11, h12, h13, h14⟩
  · rw [setStack_stack]
  · rw [setStack_regs]; exact h2
  · rw [setStack_cc]; exact h3

theorem Here.setStack' (h : Here Γ x₀ R s x) {l : List SVal} {l' : Stack} (hl : l' = denStack l) :
    Here Γ x₀ R (s.setStack l) { x with stack := l' } := hl ▸ h.setStack l

/-! ### Typed pops -/

/-- `VM.pop`. -/
@[reducible] def popK (l : List SVal) (f : SVal → List SVal → Prop) : Prop :=
  match l with
  | [] => True
  | v :: l => f v l

/-- The integer a value is, if it is one. -/
def ivK (v : SVal) (f : IntVal → Prop) : Prop :=
  match v with
  | .int n => f (.num n)
  | .nan => f .nan
  | .flag p _ => f (.num (if p then -1 else 0))
  | .any v => (∀ n, v = .int (.num n) → f (.num n)) ∧ (v = .int .nan → f .nan)
  | _ => True

/-- `VM.popInt`. -/
def popIntK (l : List SVal) (f : IntVal → List SVal → Prop) : Prop :=
  match l with
  | [] => True
  | v :: l => ivK v fun i => f i l

theorem denStack_ne (v : SVal) (l : List SVal) : 0 < (denStack (v :: l)).size := by rw [denStack_size]; simp

theorem run_pop_den (h : Here Γ x₀ R s x) {v : SVal} {l : List SVal} (hl : s.stack = v :: l) :
    ExceptT.run VM.pop x = (.ok v.den, { x with stack := denStack l }) := by
  rw [VM.run_pop]
  have e : x.stack = denStack (v :: l) := h.den.stack.trans (by rw [hl])
  simp only [e]
  rw [dif_pos (denStack_ne v l)]
  simp only [denStack, VM.back_push, Array.pop_push]

theorem run_pop_nil (h : Here Γ x₀ R s x) (hl : s.stack = []) : ExceptT.run VM.pop x = (.error .stkUnd, x) := by
  rw [VM.run_pop, dif_neg]
  rw [h.den.stack, hl]
  simp [denStack]

theorem Out.pop {F : SVal → List SVal → Prop} (h : Here Γ x₀ R s x) (hw : popK s.stack F) {Q : Value → VmState → Prop}
    (k : ∀ v l, F v l → Here Γ x₀ R (s.setStack l) { x with stack := denStack l } → Q v.den { x with stack := denStack l }) :
    Out x₀ R (ExceptT.run VM.pop x) Q := by
  cases hl : s.stack with
  | nil => rw [run_pop_nil h hl]; exact h.err' (by decide)
  | cons v l =>
    rw [run_pop_den h hl]
    rw [hl] at hw
    exact k v l hw (h.setStack l)

/-- A pop with a type: `VM.pop`, then the value taken or a type check. -/
theorem Out.popInt {F : IntVal → List SVal → Prop} (h : Here Γ x₀ R s x) (hw : popIntK s.stack F) {Q : IntVal → VmState → Prop}
    (k : ∀ i l, F i l → Here Γ x₀ R (s.setStack l) { x with stack := denStack l } → Q i { x with stack := denStack l }) :
    Out x₀ R (ExceptT.run VM.popInt x) Q := by
  have hp : Out x₀ R (ExceptT.run VM.pop x) (fun v y => Out x₀ R (ExceptT.run (match v with | .int i => pure i | _ => throw .typeChk : VM IntVal) y) Q) := by
    refine Out.pop h (F := fun v l => ivK v fun i => F i l) (by unfold popIntK at hw; exact hw) ?_
    intro v l hv hh
    have he : ∀ y, y = { x with stack := denStack l } → Err x₀ R .typeChk y := fun y hy => by rw [hy]; exact h.err (by decide) _
    cases v with
    | int n => exact k _ l hv hh
    | nan => exact k _ l hv hh
    | flag p d => exact k _ l hv hh
    | maybe o => cases o <;> exact he _ rfl
    | any v =>
      cases v with
      | int i => cases i with
        | num n => exact k _ l (hv.1 n rfl) hh
        | nan => exact k _ l (hv.2 rfl) hh
      | _ => exact he _ rfl
    | _ => exact he _ rfl
  exact Out.bind hp

/-- `VM.popCell`. -/
def popCellK (l : List SVal) (f : Cell → List SVal → Prop) : Prop :=
  match l with
  | [] => True
  | v :: l => match v with
    | .cell c => f c l
    | .maybe o => ∀ c, o = some c → f c l
    | .any v => ∀ c, v = .cell c → f c l
    | _ => True

theorem Out.popCell {F : Cell → List SVal → Prop} (h : Here Γ x₀ R s x) (hw : popCellK s.stack F) {Q : Cell → VmState → Prop}
    (k : ∀ i l, F i l → Here Γ x₀ R (s.setStack l) { x with stack := denStack l } → Q i { x with stack := denStack l }) :
    Out x₀ R (ExceptT.run VM.popCell x) Q := by
  have hp : Out x₀ R (ExceptT.run VM.pop x) (fun v y => Out x₀ R (ExceptT.run (match v with | .cell i => pure i | _ => throw .typeChk : VM Cell) y) Q) := by
    refine Out.pop h (F := fun v l => popCellK (v :: l) F) (by unfold popCellK at hw ⊢; exact hw) ?_
    intro v l hv hh
    have he : ∀ y, y = { x with stack := denStack l } → Err x₀ R .typeChk y := fun y hy => by rw [hy]; exact h.err (by decide) _
    cases v with
    | cell c => exact k _ l hv hh
    | maybe o => cases o with
      | none => exact he _ rfl
      | some c => exact k _ l (hv c rfl) hh
    | any v =>
      cases v with
      | cell c => exact k _ l (hv c rfl) hh
      | _ => exact he _ rfl
    | _ => exact he _ rfl
  exact Out.bind hp

/-- `VM.popSlice`. -/
def popSliceK (l : List SVal) (f : Cell → Nat → Nat → Nat → List SVal → Prop) : Prop :=
  match l with
  | [] => True
  | v :: l => match v with
    | .slice c b o r => f c b o r l
    | .any v => ∀ s, v = .slice s → f s.cell s.bitPos 0 s.refPos l
    | _ => True

theorem Out.popSlice {F : Cell → Nat → Nat → Nat → List SVal → Prop} (h : Here Γ x₀ R s x) (hw : popSliceK s.stack F)
    {Q : Slice → VmState → Prop}
    (k : ∀ c b o r l, F c b o r l → Here Γ x₀ R (s.setStack l) { x with stack := denStack l } → Q ⟨c, b + o, r⟩ { x with stack := denStack l }) :
    Out x₀ R (ExceptT.run VM.popSlice x) Q := by
  have hp : Out x₀ R (ExceptT.run VM.pop x) (fun v y => Out x₀ R (ExceptT.run (match v with | .slice i => pure i | _ => throw .typeChk : VM Slice) y) Q) := by
    refine Out.pop h (F := fun v l => popSliceK (v :: l) F) (by unfold popSliceK at hw ⊢; exact hw) ?_
    intro v l hv hh
    have he : ∀ y, y = { x with stack := denStack l } → Err x₀ R .typeChk y := fun y hy => by rw [hy]; exact h.err (by decide) _
    cases v with
    | slice c b o r => exact k _ _ _ _ l hv hh
    | maybe o => cases o <;> exact he _ rfl
    | any v =>
      cases v with
      | slice s => exact k _ _ 0 _ l (hv s rfl) hh
      | _ => exact he _ rfl
    | _ => exact he _ rfl
  exact Out.bind hp

/-- `VM.popBuilder`. -/
def popBuilderK (l : List SVal) (f : Builder → List SVal → Prop) : Prop :=
  match l with
  | [] => True
  | v :: l => match v with
    | .builder c => f c l
    | .any v => ∀ c, v = .builder c → f c l
    | _ => True

theorem Out.popBuilder {F : Builder → List SVal → Prop} (h : Here Γ x₀ R s x) (hw : popBuilderK s.stack F)
    {Q : Builder → VmState → Prop}
    (k : ∀ i l, F i l → Here Γ x₀ R (s.setStack l) { x with stack := denStack l } → Q i { x with stack := denStack l }) :
    Out x₀ R (ExceptT.run VM.popBuilder x) Q := by
  have hp : Out x₀ R (ExceptT.run VM.pop x) (fun v y => Out x₀ R (ExceptT.run (match v with | .builder i => pure i | _ => throw .typeChk : VM Builder) y) Q) := by
    refine Out.pop h (F := fun v l => popBuilderK (v :: l) F) (by unfold popBuilderK at hw ⊢; exact hw) ?_
    intro v l hv hh
    have he : ∀ y, y = { x with stack := denStack l } → Err x₀ R .typeChk y := fun y hy => by rw [hy]; exact h.err (by decide) _
    cases v with
    | builder c => exact k _ l hv hh
    | maybe o => cases o <;> exact he _ rfl
    | any v =>
      cases v with
      | builder c => exact k _ l (hv c rfl) hh
      | _ => exact he _ rfl
    | _ => exact he _ rfl
  exact Out.bind hp

/-- `VM.popCont`: a continuation of known shape. -/
def popContK (l : List SVal) (f : SCont → List SVal → Prop) : Prop :=
  match l with
  | [] => True
  | v :: l => match v with
    | .cont k => f k l
    | .any v => ∀ k, v = .cont k → f (.any k) l
    | _ => True

theorem Out.popCont {F : SCont → List SVal → Prop} (h : Here Γ x₀ R s x) (hw : popContK s.stack F)
    {Q : Continuation → VmState → Prop}
    (k : ∀ (i : SCont) l, F i l → Here Γ x₀ R (s.setStack l) { x with stack := denStack l } → Q i.den { x with stack := denStack l }) :
    Out x₀ R (ExceptT.run VM.popCont x) Q := by
  have hp : Out x₀ R (ExceptT.run VM.pop x) (fun v y => Out x₀ R (ExceptT.run (match v with | .cont i => pure i | _ => throw .typeChk : VM Continuation) y) Q) := by
    refine Out.pop h (F := fun v l => popContK (v :: l) F) (by unfold popContK at hw ⊢; exact hw) ?_
    intro v l hv hh
    have he : ∀ y, y = { x with stack := denStack l } → Err x₀ R .typeChk y := fun y hy => by rw [hy]; exact h.err (by decide) _
    cases v with
    | cont c => exact k _ l hv hh
    | maybe o => cases o <;> exact he _ rfl
    | any v =>
      cases v with
      | cont c => exact k (.any c) l (hv c rfl) hh
      | _ => exact he _ rfl
    | _ => exact he _ rfl
  exact Out.bind hp

/-- `VM.popBool`: the truth of the top. -/
def popBoolK (l : List SVal) (f : (p : Prop) → Decidable p → List SVal → Prop) : Prop :=
  match l with
  | [] => True
  | v :: l => match v with
    | .int n => f (n ≠ 0) inferInstance l
    | .flag p d => f p d l
    | .any v => ∀ n, v = .int (.num n) → f (n ≠ 0) inferInstance l
    | _ => True

theorem Out.popBool {F : (p : Prop) → Decidable p → List SVal → Prop} (h : Here Γ x₀ R s x) (hw : popBoolK s.stack F)
    {Q : Bool → VmState → Prop}
    (k : ∀ (p : Prop) (d : Decidable p) l, F p d l → Here Γ x₀ R (s.setStack l) { x with stack := denStack l } →
      Q (@decide p d) { x with stack := denStack l }) :
    Out x₀ R (ExceptT.run VM.popBool x) Q := by
  have hb : ExceptT.run VM.popBool x = ExceptT.run (VM.pop >>= fun v => (match v with
      | .int (.num n) => pure (decide (n ≠ 0))
      | .int .nan => throw .intOv
      | _ => throw .typeChk : VM Bool)) x := by
    rw [VM.run_popBool, VM.run_bind, VM.run_pop]
    split
    · simp only [VM.bindRes_ok]
      generalize x.stack.back _ = v
      cases v with
      | int i => cases i <;> rfl
      | _ => rfl
    · rfl
  rw [hb]
  refine Out.bind (Out.pop h (F := fun v l => popBoolK (v :: l) F) (by unfold popBoolK at hw ⊢; exact hw) ?_)
  intro v l hv hh
  have he : ∀ y, y = { x with stack := denStack l } → Err x₀ R .typeChk y := fun y hy => by rw [hy]; exact h.err (by decide) _
  have he' : ∀ y, y = { x with stack := denStack l } → Err x₀ R .intOv y := fun y hy => by rw [hy]; exact h.err (by decide) _
  cases v with
  | int n => exact k _ _ l hv hh
  | nan => exact he' _ rfl
  | flag p d =>
    have e : (decide ((if p then (-1 : Int) else 0) ≠ 0)) = @decide p d := by
      by_cases hp : p <;> simp [hp]
    have := k p d l hv hh
    rw [← e] at this
    exact this
  | maybe o => cases o <;> exact he _ rfl
  | any v =>
    cases v with
    | int i => cases i with
      | num n => exact k _ _ l (hv n rfl) hh
      | nan => exact he' _ rfl
    | _ => exact he _ rfl
  | _ => exact he _ rfl

/-! ### Pushes, checks -/

/-- `n` fits 257 bits. -/
def Fits (n : Int) : Prop := -2 ^ 256 ≤ n ∧ n < 2 ^ 256

/-- `VM.pushIntQuiet`. -/
def pushIntK (i : IntVal) (quiet : Bool) (f : SVal → Prop) : Prop :=
  match i with
  | .nan => match quiet with
    | true => f .nan
    | false => True
  | .num n => match quiet with
    | true => (Fits n → f (.int n)) ∧ (¬Fits n → f .nan)
    | false => Fits n → f (.int n)

theorem Out.push (h : Here Γ x₀ R s x) (v : SVal) {Q : Unit → VmState → Prop}
    (k : Here Γ x₀ R (s.setStack (v :: s.stack)) { x with stack := x.stack.push v.den } →
      Q () { x with stack := x.stack.push v.den }) : Out x₀ R (ExceptT.run (VM.push v.den) x) Q := by
  rw [VM.run_push]
  exact k (h.setStack' (by rw [h.den.stack]; rfl))

theorem Out.pushIntQuiet (h : Here Γ x₀ R s x) {i : IntVal} {quiet : Bool} {F : SVal → Prop} (hw : pushIntK i quiet F)
    {Q : Unit → VmState → Prop}
    (k : ∀ v l, F v → Here Γ x₀ R (s.setStack (v :: s.stack)) { x with stack := l } → Q () { x with stack := l }) :
    Out x₀ R (ExceptT.run (VM.pushIntQuiet i quiet) x) Q := by
  have hp : ∀ v : SVal, Here Γ x₀ R (s.setStack (v :: s.stack)) { x with stack := x.stack.push v.den } := fun v =>
    h.setStack' (by rw [h.den.stack]; rfl)
  rw [VM.run_pushIntQuiet]
  cases i with
  | nan =>
    rw [if_neg (by decide)]
    cases quiet with
    | true => exact k .nan _ hw (hp .nan)
    | false => exact h.err' (by decide)
  | num n =>
    rw [VM.intVal_signedFits257_num]
    cases quiet with
    | true =>
      by_cases hn : -2 ^ 256 ≤ n ∧ n < 2 ^ 256
      · rw [if_pos (decide_eq_true hn)]
        exact k (.int n) _ (hw.1 hn) (hp (.int n))
      · rw [if_neg (by rw [decide_eq_false hn]; decide)]
        exact k .nan _ (hw.2 hn) (hp .nan)
    | false =>
      by_cases hn : -2 ^ 256 ≤ n ∧ n < 2 ^ 256
      · rw [if_pos (decide_eq_true hn)]
        exact k (.int n) _ (hw hn) (hp (.int n))
      · rw [if_neg (by rw [decide_eq_false hn]; decide), if_neg (by decide)]
        exact h.err' (by decide)

theorem Out.checkUnderflow (h : Here Γ x₀ R s x) {k : Nat} {Q : Unit → VmState → Prop} (hq : Q () x) :
    Out x₀ R (ExceptT.run (VM.checkUnderflow k) x) Q := by
  rw [VM.run_checkUnderflow]
  split
  · exact h.err' (by decide)
  · exact hq

theorem Out.throw (h : Here Γ x₀ R s x) {e : Excno} (he : 2 ≤ e.toInt) : Out x₀ R (ExceptT.run (throw e : VM α) x) Q :=
  h.err' he

theorem Out.pure {a : α} (hq : Q a x) : Out x₀ R (ExceptT.run (pure a : VM α) x) Q := hq

theorem Out.ite {c : Prop} [Decidable c] {a b : VM α} (h1 : c → Out x₀ R (ExceptT.run a x) Q)
    (h2 : ¬c → Out x₀ R (ExceptT.run b x) Q) : Out x₀ R (ExceptT.run (if c then a else b) x) Q := by
  split
  · exact h1 ‹_›
  · exact h2 ‹_›

/-- The outcome given by an equation (a specification of `vm_spec`). -/
theorem Out.ok {a : α} {m : Except Excno α × VmState} {y : VmState} (e : m = (.ok a, y)) (hq : Q a y) : Out x₀ R m Q := by
  rw [e]; exact hq

theorem Out.iteRes {c : Prop} [Decidable c] {a b : Except Excno α × VmState} (h1 : c → Out x₀ R a Q)
    (h2 : ¬c → Out x₀ R b Q) : Out x₀ R (if c then a else b) Q := by
  split
  · exact h1 ‹_›
  · exact h2 ‹_›

end

end TvmLean.Engine
