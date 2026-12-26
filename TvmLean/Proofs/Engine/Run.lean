import TvmLean.Proofs.Engine.RulesInt
import TvmLean.Proofs.Exec.Spec.Loop

/-!
# The engine: a run of many steps

`stepK T Γ K K' s`: what is left to prove of a run from `s` by one step, `T` the rules of the
instructions (`Table`), `K` what is asked of the state after it (`K'` where the run may go two ways, and
at the entry of the body of a loop). `run T Γ n N s`: by at most `N` steps, to the next fork: the
proposition that a run of fewer than `n` steps from each state reached has the property (`Later`).
`run_sound`: it implies that every run from `s` has it.
-/

namespace TvmLean.Engine

open TvmLean Framed

/-- The rules of the instructions. -/
structure Table where
  w : Instr → Wp
  ok : ∀ i, Rule i (w i)

/-- An optional saved register. -/
def optK {α : Type} (o : Option α) (d : α) (f : α → Prop) : Prop :=
  match o with
  | some a => f a
  | none => f d

/-- A continuation entered: its saved registers set, its code running. -/
def enterK (r : SRegs) (s : SState) (f : SState → Prop) : Prop :=
  match r with
  | .none => f s
  | .mk r0 r1 r2 r3 r4 r5 r7 => match s with
    | ⟨l, c0, c1, c2, c3, c4, c5, c7, cc, ch⟩ =>
      optK r0 c0 fun c0 => optK r1 c1 fun c1 => optK r2 c2 fun c2 => optK r3 c3 fun c3 =>
        optK r4 c4 fun c4 => optK r5 c5 fun c5 => optK r7 c7 fun c7 => f ⟨l, c0, c1, c2, c3, c4, c5, c7, cc, ch⟩

/-- An instruction that carries the code `k`. -/
def subK (k : SubKind) (t : SCont) (K K' : SState → Prop) (s : SState) : Prop :=
  match k with
  | .pushCont => K (s.setStack (.cont t :: s.stack))
  | .pushRefCont => K (s.setStack (.cont t :: s.stack))
  | .ifref => popBoolK s.stack fun p _ l => (p → callK t K' (s.setStack l)) ∧ (¬p → K' (s.setStack l))
  | .ifnotref => popBoolK s.stack fun p _ l => (¬p → callK t K' (s.setStack l)) ∧ (p → K' (s.setStack l))
  | .ifjmpref => popBoolK s.stack fun p _ l => (p → jumpK t K' (s.setStack l)) ∧ (¬p → K' (s.setStack l))
  | .ifnotjmpref => popBoolK s.stack fun p _ l => (¬p → jumpK t K' (s.setStack l)) ∧ (p → K' (s.setStack l))
  | .callref => callK t K s
  | .jmpref => jumpK t K s
  | .ifrefElse => popContK s.stack fun k l => popBoolK l fun p _ l => (p → callK t K' (s.setStack l)) ∧ (¬p → callK k K' (s.setStack l))
  | .ifelseRef => popContK s.stack fun k l => popBoolK l fun p _ l => (p → callK k K' (s.setStack l)) ∧ (¬p → callK t K' (s.setStack l))

/-- What has to hold at a normal exit. (A structure: the evaluation stops there.) -/
structure AtEnd (Γ : Ctx) (ec : Int) (c4 c5 : Cell) : Prop where
  holds : Γ.End ec c4 c5

/-- What has to hold at a `COMMIT`. -/
structure AtCom (Γ : Ctx) (c4 c5 : Cell) : Prop where
  holds : Γ.Com c4 c5

/-- `IFREFELSEREF`. -/
def sub2K (t f : SCont) (K' : SState → Prop) (s : SState) : Prop :=
  popBoolK s.stack fun p _ l => (p → callK t K' (s.setStack l)) ∧ (¬p → callK f K' (s.setStack l))

/-- The run ends with the exit code `ec` (`~n` of the C++): what it has to satisfy, if it commits. -/
def endK (Γ : Ctx) (n : Int) (c4 c5 : Cell) : Prop :=
  match n with
  | .ofNat 0 => AtEnd Γ (-1) c4 c5
  | .ofNat 1 => AtEnd Γ (-2) c4 c5
  | _ => (n = 0 → AtEnd Γ (-1) c4 c5) ∧ (n = 1 → AtEnd Γ (-2) c4 c5)

/-- The end of a run in the handler `excQuit`: with the exit code on the stack. -/
def excK (Γ : Ctx) (l : List SVal) (c4 c5 : Cell) : Prop :=
  match l with
  | [] => False
  | v :: _ => match v with
    | .int n => 0 ≤ n ∧ n ≤ 65535 ∧ endK Γ n c4 c5
    | _ => False

/-- Whether so many jumps in a chain are free, by a comparison of numerals. -/
def chainOk (ch : Nat) : Bool := Nat.blt ch 8

/-- A finite integer on top, else unknown. -/
def topInt (l : List SVal) (f : Int → List SVal → Prop) : Prop :=
  match l with
  | [] => False
  | v :: l => match v with
    | .int n => f n l
    | _ => False

/-- A cell on top, else unknown. -/
def topCell (l : List SVal) (f : Cell → List SVal → Prop) : Prop :=
  match l with
  | [] => False
  | v :: l => match v with
    | .cell c => f c l
    | _ => False

theorem topInt_eq {l : List SVal} {f : Int → List SVal → Prop} (h : topInt l f) : ∃ n l', l = .int n :: l' ∧ f n l' := by
  unfold topInt at h
  split at h
  · exact h.elim
  · split at h
    · exact ⟨_, _, rfl, h⟩
    · exact h.elim

theorem topCell_eq {l : List SVal} {f : Cell → List SVal → Prop} (h : topCell l f) : ∃ n l', l = .cell n :: l' ∧ f n l' := by
  unfold topCell at h
  split at h
  · exact h.elim
  · split at h
    · exact ⟨_, _, rfl, h⟩
    · exact h.elim

/-- The lookup of the key `idx` in the dictionary of the methods: `f` of the stack under it and the state. -/
def tabK (idx : Int) (root : Cell) (n : Nat) (f : List SVal → SState → Prop) (s : SState) : Prop :=
  topInt s.stack fun n' l => topCell l fun root' l => topInt l fun idx' l =>
    match decide (n' = Int.ofNat n) with
    | false => False
    | true => match decide (idx' = idx) with
      | false => False
      | true => root' = root ∧ f l s

/-- The step of a run in the code `c`, from the state `s` that entered it; `U` is asked of it where the code is not
decoded further. -/
def codeK (T : Table) (Γ : Ctx) (K K' U : SState → Prop) {t : Slice} (c : Code t) (s : SState) : Prop :=
  match c with
  | .unk _ => match s with
    | ⟨l, c0, c1, c2, c3, c4, c5, c7, _, ch⟩ => U ⟨l, c0, c1, c2, c3, c4, c5, c7, .code t c .none, ch⟩
  | .ret _ _ => match s with
    | ⟨l, c0, c1, c2, c3, c4, c5, c7, _, _⟩ => jumpK c0 K ⟨l, .quit 0, c1, c2, c3, c4, c5, c7, .quit 0, 0⟩
  | .jmpref _ _ _ next => match s with
    | ⟨l, c0, c1, c2, c3, c4, c5, c7, _, _⟩ => K ⟨l, c0, c1, c2, c3, c4, c5, c7, .code _ next .none, 0⟩
  | .op _ _ i v _ next => match s with
    | ⟨l, c0, c1, c2, c3, c4, c5, c7, _, _⟩ => match Nat.ble v Γ.lo with
      | true => T.w i Γ K K' ⟨l, c0, c1, c2, c3, c4, c5, c7, .code _ next .none, 0⟩
      | false => v ≤ Γ.gv → T.w i Γ K K' ⟨l, c0, c1, c2, c3, c4, c5, c7, .code _ next .none, 0⟩
  | .sub _ _ t _ k v _ _ body next => match s with
    | ⟨l, c0, c1, c2, c3, c4, c5, c7, _, _⟩ => match Nat.ble v Γ.lo with
      | true => subK k (.code t body .none) K K' ⟨l, c0, c1, c2, c3, c4, c5, c7, .code _ next .none, 0⟩
      | false => v ≤ Γ.gv → subK k (.code t body .none) K K' ⟨l, c0, c1, c2, c3, c4, c5, c7, .code _ next .none, 0⟩
  | .sub2 _ _ t f v _ _ _ body other next => match s with
    | ⟨l, c0, c1, c2, c3, c4, c5, c7, _, _⟩ => v ≤ Γ.gv →
      sub2K (.code t body .none) (.code f other .none) K' ⟨l, c0, c1, c2, c3, c4, c5, c7, .code _ next .none, 0⟩
  | .commit _ _ v _ next => match s with
    | ⟨l, c0, c1, c2, c3, c4, c5, c7, _, _⟩ => match c2 with
      | .excQuit => v ≤ Γ.gv → AtCom Γ c4 c5 ∧ K ⟨l, c0, c1, c2, c3, c4, c5, c7, .code _ next .none, 0⟩
      | _ => False
  | .tab _ r t _ v _ idx root n _ body => match s with
    | ⟨l, c0, c1, c2, c3, c4, c5, c7, _, _⟩ => match Nat.ble v Γ.lo with
      | true => tabK idx root n (fun l s => K ((s.setStack l).setCc (.code t body .none))) ⟨l, c0, c1, c2, c3, c4, c5, c7, .code r (.unk r) .none, 0⟩
      | false => v ≤ Γ.gv → tabK idx root n (fun l s => K ((s.setStack l).setCc (.code t body .none))) ⟨l, c0, c1, c2, c3, c4, c5, c7, .code r (.unk r) .none, 0⟩
  | .miss _ _ _ v _ idx root n z _ next => match s with
    | ⟨l, c0, c1, c2, c3, c4, c5, c7, _, _⟩ => match Nat.ble v Γ.lo with
      | true => tabK idx root n (fun l s => K (s.setStack (bif z then .int idx :: l else l))) ⟨l, c0, c1, c2, c3, c4, c5, c7, .code _ next .none, 0⟩
      | false => v ≤ Γ.gv →
        tabK idx root n (fun l s => K (s.setStack (bif z then .int idx :: l else l))) ⟨l, c0, c1, c2, c3, c4, c5, c7, .code _ next .none, 0⟩

/-- The state after a jump of a loop to `k`, without an instruction: one more in the chain. -/
def SState.hop : SState → SCont → SState
  | ⟨l, c0, c1, c2, c3, c4, c5, c7, _, ch⟩, k => ⟨l, c0, c1, c2, c3, c4, c5, c7, k, Nat.succ ch⟩

/-- `p`, and what an exception goes to is fine: the first handler, or one whose runs are good. -/
def handledK (K : SState → Prop) (c2 c1 : SCont) (p : Prop) : Prop :=
  match c2 with
  | .excQuit => p
  | h => HandlerK K h c1 ∧ p

theorem handledK_ok {K : SState → Prop} {c2 c1 : SCont} {p : Prop} (h : handledK K c2 c1 p) : HandlerK K c2 c1 ∧ p := by
  unfold handledK at h
  split at h
  · exact ⟨trivial, h⟩
  · exact h

/-- A loop enters its body `k`, with itself `r` as the return, unless the body has its own `c0`. -/
def bodyK (k r : SCont) (K : SState → Prop) (s : SState) : Prop :=
  match k.hasC0? with
  | none => False
  | some true => K (s.hop k)
  | some false => K ((s.setC0 r).hop k)

/-- The step of a loop (`WhileCont::jump`, ...). -/
def loopK (k : SCont) (K : SState → Prop) (s : SState) : Prop :=
  match k with
  | .whileCond c b a => popBoolK s.stack fun p _ l =>
      (p → bodyK b (.whileBody c b a) K (s.setStack l)) ∧ (¬p → K ((s.setStack l).hop a))
  | .whileBody c b a => bodyK c (.whileCond c b a) K s
  | .untilBody b a => popBoolK s.stack fun p _ l =>
      (p → K ((s.setStack l).hop a)) ∧ (¬p → bodyK b (.untilBody b a) K (s.setStack l))
  | .repeatBody b a n => match n with
    | 0 => K (s.hop a)
    | n + 1 => bodyK b (.repeatBody b a n) K s
  | .againBody b => bodyK b (.againBody b) K s
  | .env k r => enterK r s fun s => handledK K s.c2 s.c1 (K (s.hop k))
  | _ => False

/-- One step of a run from `s`: see the module docstring. -/
def stepK (T : Table) (Γ : Ctx) (K K' U : SState → Prop) (s : SState) : Prop :=
  match s with
  | ⟨l, c0, c1, c2, c3, c4, c5, c7, cc, ch⟩ => match chainOk ch with
    | false => False
    | true => match cc with
      | .quit n => endK Γ n c4 c5
      | .excQuit => excK Γ l c4 c5
      | .code _ c r => enterK r ⟨l, c0, c1, c2, c3, c4, c5, c7, .quit 0, ch⟩ fun s => handledK K' s.c2 s.c1 (codeK T Γ K K' U c s)
      | .clo _ c r l' na => match ch with
        | 0 => match na with
          | none => enterK r ⟨l ++ l', c0, c1, c2, c3, c4, c5, c7, .quit 0, ch⟩ fun s => handledK K' s.c2 s.c1 (codeK T Γ K K' U c s)
          | some _ => False
        | _ => False
      | k => handledK K' c2 c1 (loopK k K' ⟨l, c0, c1, c2, c3, c4, c5, c7, .quit 0, ch⟩)

/-- `p` before the next turn of a `REPEAT` (the turns left may be of no known number: then nothing is computed), else `q`. -/
def restK (s : SState) (p q : Prop) : Prop :=
  match s with
  | ⟨_, _, _, _, _, _, _, _, cc, _⟩ => match cc with
    | .repeatBody _ _ _ => p
    | _ => q

theorem restK_or {s : SState} {p q : Prop} (h : restK s p q) : p ∨ q := by
  unfold restK at h
  split at h
  split at h
  · exact .inl h
  · exact .inr h

/-- At most `N` steps of a run from `s`, to the next fork; `n` the steps of the VM left. -/
def runOn (T : Table) (Γ : Ctx) (n : Nat) (N : Nat) : SState → Prop :=
  Nat.rec (motive := fun _ => SState → Prop) (Later Γ n) (fun _ K s => restK s (Later Γ n s) (stepK T Γ K (Later Γ n) (Later Γ n) s)) N

/-- As `runOn`, with a turn of a `REPEAT` if one is the first step. -/
def run (T : Table) (Γ : Ctx) (n : Nat) (N : Nat) (s : SState) : Prop :=
  Nat.rec (motive := fun _ => Prop) (Later Γ n s) (fun N _ => stepK T Γ (runOn T Γ n N) (Later Γ n) (Later Γ n) s) N

/-- As `run` for one step more, the first of them in code that is decoded: what `Good Γ n s` needs. -/
def run1 (T : Table) (Γ : Ctx) (n : Nat) (N : Nat) (s : SState) : Prop :=
  stepK T Γ (runOn T Γ n N) (Later Γ n) (fun _ => False) s

/-! ## The theorem -/

section
variable {T : Table} {Γ : Ctx} {n : Nat} {K K' U : SState → Prop}

theorem Later.mono {s : SState} (h : Later Γ n s) {m : Nat} (hm : m ≤ n) : Later Γ m s :=
  ⟨fun k hk => h.good k (Nat.lt_of_lt_of_le hk hm)⟩

theorem endK_fin {x : VmState} {k : Int} {c4 c5 : Cell} (hΓ : Γ.Ok) (hw : endK Γ k c4 c5) (h4 : x.regs.c4 = c4) (h5 : x.regs.c5 = c5)
    (hc : ∀ r : StepResult, r.state.cstate = x.cstate → Γ.P r) : Γ.P (VmState.haltResult (~~~ k) x) := by
  have hw : (k = 0 → AtEnd Γ (-1) c4 c5) ∧ (k = 1 → AtEnd Γ (-2) c4 c5) := by
    unfold endK at hw
    split at hw
    · exact ⟨fun _ => hw, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun _ => hw⟩
    · exact hw
  subst h4 h5
  by_cases h0 : k = 0
  · subst h0; exact hΓ.fin _ x (Or.inl rfl) hc (hw.1 rfl).holds
  · by_cases h1 : k = 1
    · subst h1; exact hΓ.fin _ x (Or.inr rfl) hc (hw.2 rfl).holds
    · have : ¬((~~~ k) = -1 ∨ (~~~ k) = -2) := by rw [VM.int_complement]; omega
      unfold VmState.haltResult
      rw [if_neg this]
      exact hc _ rfl

theorem optK_eq {α : Type} (o : Option α) (d : α) (f : α → Prop) : optK o d f = f (o.getD d) := by cases o <;> rfl

theorem den_getD (o : Option SCont) (d : SCont) : (o.getD d).den = (denOpt o).getD d.den := by cases o <;> rfl

/-- The state after a continuation is entered. -/
theorem enterK_sound {r : SRegs} {s : SState} {f : SState → Prop} (hw : enterK r s f) {x : VmState} (hd : Den Γ s x) (t : Slice)
    (c : Code t) : ∃ s', f s' ∧ s'.ch = s.ch ∧ Den Γ (s'.setCc (.code t c .none)) (entered x t r.den) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hd
  obtain ⟨l, c0, c1, c2, c3, c4, c5, c7, cc, ch⟩ := s
  cases r with
  | none => exact ⟨_, hw, rfl, h1, h2, rfl, h4, h5, h6, h7, h8, h9⟩
  | mk r0 r1 r2 r3 r4 r5 r7 =>
    refine ⟨⟨l, r0.getD c0, r1.getD c1, r2.getD c2, r3.getD c3, r4.getD c4, r5.getD c5, r7.getD c7, cc, ch⟩, ?_, rfl, h1, ?_, rfl, h4,
      h5, h6, h7, h8, h9⟩
    · simp only [enterK, optK_eq] at hw
      exact hw
    · show regsWith x.regs _ = _
      rw [h2]
      rw [SRegs.den.eq_def]
      simp only [regsWith, SState.regs, SState.setCc, den_getD]
      cases r7 <;> rfl

/-- The state an instruction runs from. -/
theorem Den.before {l : List SVal} {c0 c1 c2 c3 cc cc' : SCont} {c4 c5 : Cell} {c7 : List SVal} {ch : Nat} {y : VmState}
    (hd : Den Γ ⟨l, c0, c1, c2, c3, c4, c5, c7, cc, ch⟩ y) (rest : Slice) (hcc : cc'.den = .plain rest)
    (g : GasLimits) (R : Array BitString) :
    Here Γ (Framed.before y rest g R) R ⟨l, c0, c1, c2, c3, c4, c5, c7, cc', 0⟩ (Framed.before y rest g R) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hd
  exact ⟨⟨h1, h2, hcc.symm, h4, h5, h6, h7, Nat.le_refl 0, h9⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, h7, rfl, fun _ => rfl⟩

section
variable {x₀ : VmState} {R : Array BitString} {s : SState} {x : VmState} {t : Slice}

/-- The code of an ordinary cell loaded and called. -/
theorem refCall (hK : ∀ s, K s → Later Γ n s) (h : Here Γ x₀ R s x) (hc : s.InCode) (hs : t.cell.special = false)
    (ho : t = Slice.ofCell t.cell) (body : Code t) (hw : callK (.code t body .none) K s) :
    Out x₀ R (ExceptT.run (VM.loadCellSlice t.cell >>= fun code => VM.call (.ordinary code (.quit 0) OrdCregs.empty OrdCdata.empty)) x)
      (fun _ y => Next Γ x₀ R n y) := by
  refine Out.bind (Out.loadCellSlice h hs ?_)
  intro hh
  rw [← ho]
  exact Out.call (k := .code t body .none) hK hh hc hw

/-- The code of an ordinary cell loaded and jumped to. -/
theorem refJump (hK : ∀ s, K s → Later Γ n s) (h : Here Γ x₀ R s x) (hs : t.cell.special = false)
    (ho : t = Slice.ofCell t.cell) (body : Code t) (hw : jumpK (.code t body .none) K s) :
    Out x₀ R (ExceptT.run (VM.loadCellSlice t.cell >>= fun code => VM.jump (.ordinary code (.quit 0) OrdCregs.empty OrdCdata.empty)) x)
      (fun _ y => Next Γ x₀ R n y) := by
  refine Out.bind (Out.loadCellSlice h hs ?_)
  intro hh
  rw [← ho]
  exact Out.jump (k := .code t body .none) hK hh hw

end

theorem sub_rule {k : SubKind} {i : Instr} {t : Slice} (hk : k.Is i t) (body : Code t) :
    Rule i (fun _ K K' s => subK k (.code t body .none) K K' s) := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw
  cases k with
  | pushCont =>
    subst hk
    rw [Spec.pushCont]
    exact Here.next (h.setStack' (l := .cont (.code t body .none) :: s.stack) (l' := x.stack.push _) (by rw [h.den.stack]; rfl)) (hK _ hw)
  | pushRefCont =>
    obtain ⟨c, hs, rfl, rfl⟩ := hk
    rw [Spec.pushRefCont _ _ hs]
    refine Out.iteRes (fun _ => (h.load c).err' (by decide)) (fun _ => ?_)
    exact Here.next ((h.load c).setStack' (l := .cont (.code _ body .none) :: s.stack) (l' := x.stack.push _) (by rw [h.den.stack]; rfl))
      (hK _ hw)
  | callref =>
    obtain ⟨⟨hs, ho⟩, rfl⟩ := hk
    vm_open
    exact refCall hK h hc hs ho body hw
  | jmpref =>
    obtain ⟨⟨hs, ho⟩, rfl⟩ := hk
    vm_open
    exact refJump hK h hs ho body hw
  | ifrefElse =>
    obtain ⟨⟨hs, ho⟩, rfl⟩ := hk
    vm_open
    unfold subK at hw
    simp only at hw
    refine Out.bind (Out.checkUnderflow h ?_)
    refine Out.bind (Out.popCont h hw ?_)
    intro k l hw hh
    refine Out.bind (Out.popBool (F := fun p _ l => (p → callK (.code t body .none) K' (s.setStack l)) ∧ (¬p → callK k K' (s.setStack l))) hh
      (by rw [setStack_stack]; exact hw) ?_)
    intro p d l hw hh
    rw [setStack_setStack] at hh
    have hc' := setStack_inCode (l := l) hc
    refine Out.ite (fun hp => ?_) (fun hp => ?_)
    · exact refCall hK' hh hc' hs ho body (hw.1 (by simpa using hp))
    · exact Out.call hK' hh hc' (hw.2 (by simpa using hp))
  | ifelseRef =>
    obtain ⟨⟨hs, ho⟩, rfl⟩ := hk
    vm_open
    unfold subK at hw
    simp only at hw
    refine Out.bind (Out.checkUnderflow h ?_)
    refine Out.bind (Out.popCont h hw ?_)
    intro k l hw hh
    refine Out.bind (Out.popBool (F := fun p _ l => (p → callK k K' (s.setStack l)) ∧ (¬p → callK (.code t body .none) K' (s.setStack l))) hh
      (by rw [setStack_stack]; exact hw) ?_)
    intro p d l hw hh
    rw [setStack_setStack] at hh
    have hc' := setStack_inCode (l := l) hc
    refine Out.ite (fun hp => ?_) (fun hp => ?_)
    · exact Out.call hK' hh hc' (hw.1 (by simpa using hp))
    · exact refCall hK' hh hc' hs ho body (hw.2 (by simpa using hp))
  | ifref =>
    obtain ⟨⟨hs, ho⟩, rfl⟩ := hk
    vm_open
    unfold subK at hw
    simp only at hw
    refine Out.bind (Out.popBool h hw ?_)
    intro p d l hw hh
    have hc' := setStack_inCode (l := l) hc
    refine Out.ite (fun hp => ?_) (fun hp => ?_)
    · exact refCall hK' hh hc' hs ho body (hw.1 (by simpa using hp))
    · exact Out.pure (hh.next (hK' _ (hw.2 (by simpa using hp))))
  | ifnotref =>
    obtain ⟨⟨hs, ho⟩, rfl⟩ := hk
    vm_open
    unfold subK at hw
    simp only at hw
    refine Out.bind (Out.popBool h hw ?_)
    intro p d l hw hh
    have hc' := setStack_inCode (l := l) hc
    refine Out.ite (fun hp => ?_) (fun hp => ?_)
    · exact refCall hK' hh hc' hs ho body (hw.1 (by simpa using hp))
    · exact Out.pure (hh.next (hK' _ (hw.2 (by simpa using hp))))
  | ifjmpref =>
    obtain ⟨⟨hs, ho⟩, rfl⟩ := hk
    vm_open
    unfold subK at hw
    simp only at hw
    refine Out.bind (Out.popBool h hw ?_)
    intro p d l hw hh
    have hc' := setStack_inCode (l := l) hc
    refine Out.ite (fun hp => ?_) (fun hp => ?_)
    · exact refJump hK' hh hs ho body (hw.1 (by simpa using hp))
    · exact Out.pure (hh.next (hK' _ (hw.2 (by simpa using hp))))
  | ifnotjmpref =>
    obtain ⟨⟨hs, ho⟩, rfl⟩ := hk
    vm_open
    unfold subK at hw
    simp only at hw
    refine Out.bind (Out.popBool h hw ?_)
    intro p d l hw hh
    have hc' := setStack_inCode (l := l) hc
    refine Out.ite (fun hp => ?_) (fun hp => ?_)
    · exact refJump hK' hh hs ho body (hw.1 (by simpa using hp))
    · exact Out.pure (hh.next (hK' _ (hw.2 (by simpa using hp))))

/-- What `tabK` says: the stack the lookup finds. -/
theorem tabK_eq {idx : Int} {root : Cell} {k : Nat} {f : List SVal → SState → Prop} {s : SState} (hw : tabK idx root k f s) :
    ∃ l, s.stack = .int (Int.ofNat k) :: .cell root :: .int idx :: l ∧ f l s := by
  obtain ⟨n', l1, e1, hw1⟩ := topInt_eq hw
  obtain ⟨root', l2, e2, hw2⟩ := topCell_eq hw1
  obtain ⟨idx', l, e3, hw3⟩ := topInt_eq hw2
  clear hw hw1 hw2
  subst e2 e3
  by_cases h1 : n' = Int.ofNat k
  case neg => rw [decide_eq_false h1] at hw3; exact hw3.elim
  · rw [decide_eq_true h1] at hw3
    by_cases h2 : idx' = idx
    case neg => simp only [decide_eq_false h2] at hw3
    · simp only [decide_eq_true h2] at hw3
      obtain ⟨h3, hw⟩ := hw3
      subst h1 h2 h3
      exact ⟨l, e1, hw⟩

/-- The loads of cells of the code. -/
theorem Out.loads {x₀ : VmState} {R : Array BitString} {s : SState} {x : VmState} (h : Here Γ x₀ R s x) (cells : List Cell)
    {f : Unit → VM Unit} {Q : Unit → VmState → Prop} (k : ∀ y, Here Γ x₀ R s y → Out x₀ R (ExceptT.run (f ()) y) Q) :
    Out x₀ R (VM.bindRes (ExceptT.run (VM.registerCellLoadList cells) x) f) Q := by
  obtain ⟨r, y, e, hf, hr⟩ := VM.registerCellLoadList_frame cells x
  have hh : Here Γ x₀ R s y := by
    obtain ⟨hd, h1, h2, h3, h4, h5⟩ := h
    have hm : Γ.mll = none → y.librariesMissed = #[] := fun hn => by rw [(hf.2 (hd.mll.trans hn)).2]; exact h5 hn
    rw [hf.eq]
    exact ⟨⟨hd.stack, hd.regs, hd.cc, hd.cp, hd.gv, hd.libs, hd.mll, hd.chain, hd.com⟩, h1, h2, h3, h4, hm⟩
  rw [e]
  rcases hr with rfl | rfl
  · exact k y hh
  · exact hh.err' (e := .outOfGas) (by decide)

theorem tab_rule {i : Instr} {idx : Int} {root : Cell} {k : Nat} {t : Slice} (hf : Found i idx root k t) (body : Code t) :
    Rule i (fun _ K _ s => tabK idx root k (fun l s => K ((s.setStack l).setCc (.code t body .none))) s) := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw
  obtain ⟨u, z, key, loads, rfl, hk, hkey, hlook⟩ := hf
  obtain ⟨l, e1, hw⟩ := tabK_eq hw
  have hs : x.stack = (((denStack l).push (.int (.num idx))).push (.cell root)).push (.int (.num (Int.ofNat k))) := by
    rw [h.den.stack, e1]; rfl
  rw [Spec.dictGetExec_found x (denStack l) idx root (Int.ofNat k) u false z key t loads hs (by
    constructor <;> simp only [Int.ofNat_eq_coe] <;> omega) hkey hlook]
  exact Out.loads (h.setStack l) _ fun y hh => Here.next (hh.setCc (.code t body .none)) (hK _ hw)

theorem miss_rule {i : Instr} {idx : Int} {root : Cell} {k : Nat} {z : Bool} (hf : Missing i idx root k z) :
    Rule i (fun _ K _ s => tabK idx root k (fun l s => K (s.setStack (bif z then .int idx :: l else l))) s) := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw
  obtain ⟨u, key, loads, rfl, hk, hkey, hlook⟩ := hf
  obtain ⟨l, e1, hw⟩ := tabK_eq hw
  have hs : x.stack = (((denStack l).push (.int (.num idx))).push (.cell root)).push (.int (.num (Int.ofNat k))) := by
    rw [h.den.stack, e1]; rfl
  rw [Spec.dictGetExec_notFound x (denStack l) idx root (Int.ofNat k) u false z key loads hs (by
    constructor <;> simp only [Int.ofNat_eq_coe] <;> omega) hkey hlook]
  refine Out.loads (h.setStack l) _ fun y hh => ?_
  cases z with
  | true => exact Out.pushLast (K := K) hK hh (.int idx) rfl (by cases s; exact hw)
  | false => exact Out.pure (hh.next (hK _ hw))

theorem sub2_rule {t f : Slice} (ht : t.cell.special = false ∧ t = Slice.ofCell t.cell) (hf : f.cell.special = false ∧ f = Slice.ofCell f.cell)
    (body : Code t) (other : Code f) : Rule (.ifrefElseRef t f) (fun _ _ K' s => sub2K (.code t body .none) (.code f other .none) K' s) := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw
  vm_open
  refine Out.bind (Out.popBool h hw ?_)
  intro p d l hw hh
  have hc' := setStack_inCode (l := l) hc
  by_cases hp : p
  · rw [if_pos (decide_eq_true hp)]; exact refCall hK' hh hc' ht.1 ht.2 body (hw.1 hp)
  · rw [if_neg (by rw [decide_eq_false hp]; decide)]; exact refCall hK' hh hc' hf.1 hf.2 other (hw.2 hp)

theorem codeK_sound {t : Slice} {c : Code t} {s : SState} (hw : codeK T Γ K K' U c s) (hΓ : Γ.Ok) (hH : Handler Γ n s.c2 s.c1)
    (hK : ∀ s, K s → Later Γ n s) (hK' : ∀ s, K' s → Later Γ n s) (hU : ∀ s, U s → Good Γ n s) {y : VmState}
    (hd : Den Γ (s.setCc (.code t c .none)) y)
    (hch : y.chainJumps < freeNestedContJump) (h1 : y.librariesRefused = #[]) (h2 : y.librariesMissed = #[]) :
    Γ.P (VmState.runWith execInstr n y) := by
  obtain ⟨l, c0, c1, c2, c3, c4, c5, c7, cc, ch⟩ := s
  simp only at hH
  have hcc : y.cc = .plain t := hd.cc
  have hr0 : ∀ (r : Slice) (g : GasLimits) (R : Array BitString), RaiseOk Γ.P n (Framed.before y r g R) := fun r g R =>
    raiseOk hH (by show y.regs.c2 = _; rw [hd.regs]; rfl) (by show y.regs.c1 = _; rw [hd.regs]; rfl) hd.cp hd.gv hd.libs hd.mll hd.com
  have hver' : ∀ (r : Slice) (i : Instr) (v : Nat) (w : Wp) (next : Code r) (h : Dec t i v r), Rule i w →
      (v ≤ Γ.gv → w Γ K K' ⟨l, c0, c1, c2, c3, c4, c5, c7, .code _ next .none, 0⟩) →
      Γ.P (VmState.runWith execInstr n y) := by
    intro r i v w next h hr hw
    by_cases hv : v ≤ Γ.gv
    · have hw := hw hv
      refine runWith_fineH (i := i) (code := t) (rest := r) (cs := y.cstate)
        ⟨hcc, hd.cp, h.bits, by rw [h.ver, hd.gv]; exact hv, h.dec, hch, rfl⟩ h1 h2 (.all hd.com rfl) ?_
      intro g R
      have hh := hd.before (cc' := .code _ next .none) r rfl g R
      refine Out.fine (Γ := Γ) (x₀ := Framed.before y r g R) (hr0 r g R) ?_
      exact hr Γ n K K' hΓ hK hK' _ _ R _ hh ⟨_, _, rfl⟩ ⟨hH, rfl⟩ hw
    · exact runWith_oldVersionH (k := v) (cs := y.cstate) hcc hd.cp h.bits h.ver (by rw [hd.gv]; exact hv) hch rfl h1 h2
        (raiseOk hH (by rw [hd.regs]; rfl) (by rw [hd.regs]; rfl) hd.cp hd.gv hd.libs hd.mll hd.com) (.all hd.com rfl)
  have hver : ∀ (r : Slice) (i : Instr) (v : Nat) (w : Wp) (next : Code r) (h : Dec t i v r), Rule i w →
      (match Nat.ble v Γ.lo with
        | true => w Γ K K' ⟨l, c0, c1, c2, c3, c4, c5, c7, .code _ next .none, 0⟩
        | false => v ≤ Γ.gv → w Γ K K' ⟨l, c0, c1, c2, c3, c4, c5, c7, .code _ next .none, 0⟩) →
      Γ.P (VmState.runWith execInstr n y) := by
    intro r i v w next h hr hw
    refine hver' r i v w next h hr fun hv => ?_
    split at hw
    · exact hw
    · exact hw hv
  cases c with
  | unk => exact hU _ hw y hd h1 h2
  | ret _ h =>
    refine runWith_implicitRetH (cs := y.cstate) hcc h.1 h.2 hch rfl h1 h2 (.all hd.com rfl) ?_
    intro g R
    have hh := hd.before (cc' := .code t (.unk t) .none) t rfl g R
    refine Out.fine (Γ := Γ) (x₀ := Framed.before y t g R) (hr0 t g R) ?_
    rw [VM.run_ret]
    have hr : (Framed.before y t g R).regs.c0 = c0.den := by rw [hh.den.regs]; rfl
    rw [hr]
    have hw' : jumpK c0 K ⟨l, .quit 0, c1, c2, c3, c4, c5, c7, .code t (.unk t) .none, 0⟩ := by
      cases c0 <;> exact hw
    have hj := Out.jump (k := c0) hK (hh.setC0 (.quit 0)) hw'
    exact hj
  | jmpref _ c h next =>
    refine runWith_implicitJmpRef (cs := y.cstate) (c := c) hcc h.bits h.refs h.pos h.cell h.ord hch rfl h1 h2 (.all hd.com rfl) ?_
    intro g lc ll ck m hm
    have hh := (hd.before (cc' := .code _ next .none) (Slice.ofCell c) rfl g #[]).den
    exact (hK _ hw).good m hm _ ⟨hh.stack, hh.regs, hh.cc, hh.cp, hh.gv, hh.libs, hh.mll, hh.chain, hh.com⟩ rfl rfl
  | op _ r i v h next => exact hver r i v (T.w i) next h (T.ok i) hw
  | sub2 _ r t' f v h ht hf body other next => exact hver' r _ v _ next h (sub2_rule ht hf body other) hw
  | commit _ r v h next =>
    unfold codeK at hw
    simp only at hw
    split at hw
    case h_2 => exact hw.elim
    by_cases hv : v ≤ Γ.gv
    · obtain ⟨⟨h1c⟩, hw⟩ := hw hv
      have hr4 : y.regs.c4 = c4 := by rw [hd.regs]; rfl
      have hr5 : y.regs.c5 = c5 := by rw [hd.regs]; rfl
      have hc2' : y.regs.c2 = .excQuit := by rw [hd.regs]; rfl
      have hP' : ∀ r : StepResult, r.state.cstate = { c4 := y.regs.c4, c5 := y.regs.c5, committed := true } → Γ.P r := by
        rw [hr4, hr5]; exact hΓ.com c4 c5 h1c
      refine runWith_commit (cs := y.cstate) (code := t) (rest := r)
        ⟨hcc, hd.cp, h.bits, by rw [h.ver, hd.gv]; exact hv, h.dec, hch, rfl⟩ h1 h2 hc2' (.all hd.com rfl) (fun r hr _ => hP' r hr) ?_
      intro g lc ll ck m hm
      have hh := (hd.before (cc' := .code _ next .none) r rfl g #[]).den
      exact (hK _ hw).good m hm _ ⟨hh.stack, hh.regs, hh.cc, hh.cp, hh.gv, hh.libs, hh.mll, hh.chain, hP'⟩ rfl rfl
    · exact runWith_oldVersionH (k := v) (cs := y.cstate) hcc hd.cp h.bits h.ver (by rw [hd.gv]; exact hv) hch rfl h1 h2
        (raiseOk hH (by rw [hd.regs]; rfl) (by rw [hd.regs]; rfl) hd.cp hd.gv hd.libs hd.mll hd.com) (.all hd.com rfl)
  | tab _ r t' i v h idx root k hf body => exact hver r i v _ (.unk r) h (tab_rule hf body) hw
  | miss _ r i v h idx root k z hf next => exact hver r i v _ next h (miss_rule hf) hw
  | sub _ r t' i k v h hk body next => exact hver r i v _ next h (sub_rule hk body) hw

theorem SState.hop_eq (s : SState) (k : SCont) : (s.hop k).stack = s.stack ∧ (s.hop k).regs = s.regs ∧ (s.hop k).cc = k ∧
    (s.hop k).ch = s.ch + 1 := by cases s; exact ⟨rfl, rfl, rfl, rfl⟩

/-- A step that ends with a jump. -/
theorem once_jumped {s : SState} {k : SCont} {x₀ y : VmState} {R : Array BitString} (h : After Γ x₀ R s y) (hch : s.ch < freeNestedContJump)
    (hl : Later Γ n (s.hop k)) :
    (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.Once) Γ.P n R x₀.maxLibraryLoads (VmState.jumped { y with cc := k.den }) := by
  have hy : ({ y with cc := k.den } : VmState).chainJumps < freeNestedContJump := Nat.lt_of_le_of_lt h.den.chain hch
  unfold VmState.jumped
  rw [VmState.jumpRanOut_of_lt _ hy, VmState.countJump_of_lt _ hy, if_neg (by decide)]
  refine (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.once_continue) h.refused (by rw [h.mll₀]; exact h.missed) ?_
  intro g lc ll ck m hm
  obtain ⟨e1, e2, e3, e4⟩ := s.hop_eq k
  have hd := h.den
  exact hl.good m hm _ ⟨hd.stack.trans (by rw [e1]), hd.regs.trans e2.symm, by rw [e3]; rfl, hd.cp, hd.gv, hd.libs, hd.mll,
    by rw [e4]; exact Nat.succ_le_succ hd.chain, hd.com⟩ rfl rfl

/-- An exception in a chain of jumps: raised, or (in the jump to the handler) the end of the run. -/
theorem once_raiseInChain {R : Array BitString} {x y : VmState} {e : Int} (hr : RaiseOk Γ.P n x)
    (hP : ∀ r : StepResult, r.state.cstate = x.cstate → Γ.P r) (h1 : SameEnv x y) (h2 : y.librariesRefused = R)
    (h3 : x.maxLibraryLoads = none → y.librariesMissed = #[]) (he : 2 ≤ e) : OnceP Γ.P n R x.maxLibraryLoads (y.raiseInChain e) := by
  unfold VmState.raiseInChain
  split
  · refine ⟨h2, h3, Or.inr (Or.inl ⟨_, _, rfl, ?_⟩)⟩
    have : ¬((~~~ e) = -1 ∨ (~~~ e) = -2) := by rw [VM.int_complement]; omega
    unfold VmState.haltResult
    rw [if_neg this]
    exact hP _ h1.1
  · exact hr _ _ R h1 h2 h3 he

set_option maxHeartbeats 2000000 in
theorem loopK_sound {k : SCont} {s : SState} (hw : loopK k K s) (hK : ∀ s, K s → Later Γ n s) {x : VmState}
    (hd : Den Γ (s.setCc k) x) (hH : Handler Γ n s.c2 s.c1) (hch : s.ch < freeNestedContJump) (h1 : x.librariesRefused = #[])
    (h2 : x.librariesMissed = #[]) : Γ.P (VmState.runWith execInstr n x) := by
  refine (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.runWith_once) (cs := x.cstate) rfl h1 h2 (.all hd.com rfl) (fun R => ?_)
  generalize hxR : ({ x with librariesRefused := R, librariesMissed := #[] } : VmState) = x₁
  have hh : Here Γ x₁ R (s.setCc k) x₁ := by
    subst hxR
    refine ⟨⟨hd.stack, hd.regs, hd.cc, hd.cp, hd.gv, hd.libs, hd.mll, hd.chain, hd.com⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hd.mll, rfl, fun _ => rfl⟩
  have hcc : x₁.cc = k.den := by rw [hh.den.cc]; cases s; rfl
  have hml : x.maxLibraryLoads = x₁.maxLibraryLoads := by subst hxR; rfl
  have hcs : x.cstate = x₁.cstate := by subst hxR; rfl
  have hcom : ∀ r : StepResult, r.state.cstate = x₁.cstate → Γ.P r := by rw [← hcs]; exact hd.com
  have hr0 : RaiseOk Γ.P n x₁ := raiseOk hH (by rw [hh.den.regs]; cases s; rfl) (by rw [hh.den.regs]; cases s; rfl) hh.den.cp hh.den.gv hh.den.libs hh.den.mll hh.den.com
  rw [hml]
  clear hxR hd h1 h2 hcs hml
  -- the body entered
  have hbody : ∀ {b r : SCont} {s' : SState} {y : VmState}, Here Γ x₁ R s' y → s'.ch < freeNestedContJump → bodyK b r K s' →
      (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.Once) Γ.P n R x₁.maxLibraryLoads
        (if b.den.hasC0 then VmState.jumped { y with cc := b.den }
          else VmState.jumped { y with regs := { y.regs with c0 := r.den }, cc := b.den }) := by
    intro b r s' y hy hc hw
    unfold bodyK at hw
    split at hw
    · exact hw.elim
    · rename_i hb; rw [if_pos (hasC0?_den hb)]; exact once_jumped hy.after hc (hK _ hw)
    · rename_i hb
      rw [if_neg (by rw [hasC0?_den hb]; decide)]
      exact once_jumped (hy.setC0 r).after (by cases s'; exact hc) (hK _ hw)
  -- the condition popped
  have hpop : ∀ {F : (p : Prop) → Decidable p → List SVal → Prop} {A : Bool → VmState → StepResult},
      popBoolK s.stack F →
      (∀ (p : Prop) (d : Decidable p) l y, F p d l → Here Γ x₁ R ((s.setCc k).setStack l) y →
        (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.Once) Γ.P n R x₁.maxLibraryLoads (A (@decide p d) y)) →
      (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.Once) Γ.P n R x₁.maxLibraryLoads
        (match ExceptT.run VM.popBool x₁ with
          | (.error e, st') => st'.raiseInChain e.toInt
          | (.ok true, st') => A true st'
          | (.ok false, st') => A false st') := by
    intro F A hF hA
    have ho := Out.popBool hh (F := F) (by have : (s.setCc k).stack = s.stack := by cases s; rfl
                                           rw [this]; exact hF)
      (Q := fun b y => (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.Once) Γ.P n R x₁.maxLibraryLoads (A b y))
      (fun p d l h1 h2 => hA p d l _ h1 h2)
    revert ho
    generalize ExceptT.run VM.popBool x₁ = r
    intro ho
    rcases r with ⟨e | b, y⟩
    · obtain ⟨e1, e2, e3, e4, e5⟩ := ho
      exact once_raiseInChain hr0 hcom e5 e2 e3 e4
    · cases b <;> exact ho
  have hs : ∀ l, ((s.setCc k).setStack l).ch = s.ch := by intro l; cases s; rfl
  have hhop : ∀ l k', ((s.setCc k).setStack l).hop k' = (s.setStack l).hop k' := by intro l k'; cases s; rfl
  have hhop' : ∀ k', (s.setCc k).hop k' = s.hop k' := by intro k'; cases s; rfl
  have hbd : ∀ {b r : SCont} {s' : SState}, bodyK b r K s' → bodyK b r K (s'.setCc k) := by
    intro b r s' h
    unfold bodyK at h ⊢
    cases s'; exact h
  have hset : ∀ l, (s.setCc k).setStack l = (s.setStack l).setCc k := by intro l; cases s; rfl
  unfold VmState.stepOnceWith
  rw [hcc]
  cases k with
  | whileCond c b a =>
    unfold loopK at hw
    simp only at hw
    refine hpop (A := fun q st' => match q with
      | true => if b.den.hasC0 then VmState.jumped { st' with cc := b.den }
          else VmState.jumped { st' with regs := { st'.regs with c0 := .whileBody c.den b.den a.den }, cc := b.den }
      | false => VmState.jumped { st' with cc := a.den }) hw ?_
    intro p d l y hw hy
    by_cases hp : p
    · rw [decide_eq_true hp]
      exact hbody (r := .whileBody c b a) hy (by rw [hs]; exact hch) (by rw [hset]; exact hbd (hw.1 hp))
    · rw [decide_eq_false hp]
      exact once_jumped hy.after (by rw [hs]; exact hch) (hK _ (by rw [hhop]; exact hw.2 hp))
  | whileBody c b a => exact hbody (r := .whileCond c b a) hh (by cases s; exact hch) (hbd hw)
  | untilBody b a =>
    unfold loopK at hw
    simp only at hw
    refine hpop (A := fun q st' => match q with
      | true => VmState.jumped { st' with cc := a.den }
      | false => if b.den.hasC0 then VmState.jumped { st' with cc := b.den }
          else VmState.jumped { st' with regs := { st'.regs with c0 := .untilBody b.den a.den }, cc := b.den }) hw ?_
    intro p d l y hw hy
    by_cases hp : p
    · rw [decide_eq_true hp]
      exact once_jumped hy.after (by rw [hs]; exact hch) (hK _ (by rw [hhop]; exact hw.1 hp))
    · rw [decide_eq_false hp]
      exact hbody (r := .untilBody b a) hy (by rw [hs]; exact hch) (by rw [hset]; exact hbd (hw.2 hp))
  | repeatBody b a m =>
    cases m with
    | zero => exact once_jumped hh.after (by cases s; exact hch) (hK _ (by rw [hhop']; exact hw))
    | succ m => exact hbody (r := .repeatBody b a m) hh (by cases s; exact hch) (hbd hw)
  | againBody b => exact hbody (r := .againBody b) hh (by cases s; exact hch) (hbd hw)
  | env k r =>
    unfold loopK at hw
    simp only at hw
    have hw1 : enterK r (s.setCc (.env k r)) fun s => handledK K s.c2 s.c1 (K (s.hop k)) := by
      cases s
      cases r with
      | none => exact hw
      | mk => simp only [enterK, SState.setCc, optK_eq] at hw ⊢; exact hw
    obtain ⟨s', hw2, hch', hd'⟩ := enterK_sound hw1 hh.den (Slice.ofCell Cell.empty) (.unk _)
    have e1 : ({ x₁ with regs := regsWith x₁.regs r.den, cc := k.den } : VmState) =
        { entered x₁ (Slice.ofCell Cell.empty) r.den with cc := k.den } := rfl
    simp only [SCont.den, VmState.enteredCdata_empty, OrdCdata.empty_needsMoreArgs, Bool.false_eq_true, if_false,
      (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.apply_eq)]
    have hg : x₁.ranOutEntering { x₁ with regs := regsWith x₁.regs r.den } = false := VmState.ranOutEntering_self_gas _ _ rfl
    rw [hg, if_neg (by decide)]
    have hy : After Γ x₁ R (s'.setCc (.code (Slice.ofCell Cell.empty) (.unk _) .none)) (entered x₁ (Slice.ofCell Cell.empty) r.den) :=
      ⟨hd', hh.com, hh.mll₀, hh.refused, hh.missed⟩
    refine once_jumped hy (by cases s'; cases s; simp only at hch'; subst hch'; exact hch) (hK _ ?_)
    have : (s'.setCc (.code (Slice.ofCell Cell.empty) (.unk _) .none)).hop k = s'.hop k := by cases s'; rfl
    rw [this]; exact (handledK_ok hw2).2
  | _ => exact hw.elim

theorem stepK_sound {s : SState} (hw : stepK T Γ K K' U s) (hΓ : Γ.Ok)
    (hK : ∀ s, K s → Later Γ n s) (hK' : ∀ s, K' s → Later Γ n s) (hU : ∀ s, U s → Good Γ n s) : Good Γ n s := by
  intro x hd h1 h2
  obtain ⟨l, c0, c1, c2, c3, c4, c5, c7, cc, ch⟩ := s
  unfold stepK at hw
  simp only at hw
  split at hw
  · exact hw.elim
  · rename_i hch
    have hch : ch < freeNestedContJump := Nat.le_of_ble_eq_true hch
    have hchx : x.chainJumps < freeNestedContJump := Nat.lt_of_le_of_lt hd.chain hch
    have hcc := hd.cc
    -- code entered with its saved registers
    have code : ∀ {l : List SVal} {t : Slice} {c : Code t} {r : SRegs} {x : VmState},
        (enterK r ⟨l, c0, c1, c2, c3, c4, c5, c7, .quit 0, ch⟩ fun s => handledK K' s.c2 s.c1 (codeK T Γ K K' U c s)) →
        Den Γ ⟨l, c0, c1, c2, c3, c4, c5, c7, .code t c r, ch⟩ x → x.librariesRefused = #[] → x.librariesMissed = #[] →
        Γ.P (VmState.runWith execInstr n x) := by
      intro l t c r x hw hd h1 h2
      have hchx : x.chainJumps < freeNestedContJump := Nat.lt_of_le_of_lt hd.chain hch
      refine runWith_entered (cs := x.cstate) (code := t) (cregs := r.den) hd.cc hchx rfl (.all hd.com rfl) ?_
      have hw' : enterK r ⟨l, c0, c1, c2, c3, c4, c5, c7, .code t c r, ch⟩ fun s => handledK K' s.c2 s.c1 (codeK T Γ K K' U c s) := by
        cases r with
        | none => exact hw
        | mk r0 r1 r2 r3 r4 r5 r7 =>
          simp only [enterK, optK_eq] at hw ⊢
          exact hw
      obtain ⟨s', h3, h4, h5⟩ := enterK_sound hw' hd t c
      obtain ⟨hH, h3⟩ := handledK_ok h3
      exact codeK_sound h3 hΓ (hH.mono hK') hK hK' hU h5 hchx h1 h2
    split at hw
    · rename_i k
      exact runWith_quit (cs := x.cstate) (n := k) hcc hchx rfl h1 h2 (.all hd.com rfl)
        (endK_fin (x := { x with chainJumps := x.chainJumps + 1 }) hΓ hw (by show x.regs.c4 = _; rw [hd.regs]; rfl)
          (by show x.regs.c5 = _; rw [hd.regs]; rfl) hd.com)
    · unfold excK at hw
      split at hw
      · exact hw.elim
      · split at hw
        · rename_i n'
          exact runWith_excQuit (cs := x.cstate) (e := n') hcc hd.stack ⟨hw.1, hw.2.1⟩ hchx rfl h1 h2 (.all hd.com rfl)
            (endK_fin (x := { x with stack := _, chainJumps := x.chainJumps + 1 }) hΓ hw.2.2 (by show x.regs.c4 = _; rw [hd.regs]; rfl)
              (by show x.regs.c5 = _; rw [hd.regs]; rfl) hd.com)
        · exact hw.elim
    · rename_i t c r
      exact code (l := l) hw hd h1 h2
    · rename_i t c r l' na
      split at hw
      · split at hw
        · exact good_clo (fun x hd h1 h2 => code (l := l ++ l') hw hd h1 h2) x hd h1 h2
        · exact hw.elim
      · exact hw.elim
    · obtain ⟨hH, hw⟩ := handledK_ok hw
      exact loopK_sound hw hK' (s := ⟨l, c0, c1, c2, c3, c4, c5, c7, .quit 0, ch⟩) hd (hH.mono hK') hch h1 h2

theorem runOn_later {N : Nat} {s : SState} (hΓ : Γ.Ok) (hw : runOn T Γ n N s) : Later Γ n s := by
  induction N generalizing s with
  | zero => exact hw
  | succ N ih =>
    rcases restK_or hw with hw | hw
    · exact hw
    refine ⟨fun m hm => ?_⟩
    exact stepK_sound hw hΓ (fun s h => (ih h).mono (Nat.le_of_lt hm)) (fun s h => h.mono (Nat.le_of_lt hm))
      (fun s h => h.good m hm)

theorem run_later {N : Nat} {s : SState} (hΓ : Γ.Ok) (hw : run T Γ n N s) : Later Γ n s := by
  cases N with
  | zero => exact hw
  | succ N =>
    refine ⟨fun m hm => ?_⟩
    exact stepK_sound hw hΓ (fun s h => (runOn_later hΓ h).mono (Nat.le_of_lt hm)) (fun s h => h.mono (Nat.le_of_lt hm))
      (fun s h => h.good m hm)

/-- **The theorem of the engine**: the proposition `run` computes implies that every run from `s` has the
property. -/
theorem run_sound {N : Nat} {s : SState} (hΓ : Γ.Ok) (hw : run1 T Γ n N s) : Good Γ n s :=
  stepK_sound hw hΓ (fun _ h => runOn_later hΓ h) (fun _ h => h) (fun _ h => h.elim)

/-- The code decoded further: a state says of its code only what it is. -/
theorem Later.recode {l : List SVal} {c0 c1 c2 c3 : SCont} {c4 c5 : Cell} {c7 : List SVal} {t : Slice} {c : Code t} {r : SRegs}
    {ch : Nat} (c' : Code t) (h : Later Γ n ⟨l, c0, c1, c2, c3, c4, c5, c7, .code t c' r, ch⟩) :
    Later Γ n ⟨l, c0, c1, c2, c3, c4, c5, c7, .code t c r, ch⟩ :=
  ⟨fun m hm x hd => h.good m hm x ⟨hd.stack, hd.regs, hd.cc, hd.cp, hd.gv, hd.libs, hd.mll, hd.chain, hd.com⟩⟩

theorem Good.recode {l : List SVal} {c0 c1 c2 c3 : SCont} {c4 c5 : Cell} {c7 : List SVal} {t : Slice} {c : Code t} {r : SRegs}
    {ch : Nat} (c' : Code t) (h : Good Γ n ⟨l, c0, c1, c2, c3, c4, c5, c7, .code t c' r, ch⟩) :
    Good Γ n ⟨l, c0, c1, c2, c3, c4, c5, c7, .code t c r, ch⟩ :=
  fun x hd => h x ⟨hd.stack, hd.regs, hd.cc, hd.cp, hd.gv, hd.libs, hd.mll, hd.chain, hd.com⟩

/-- `Later` for a state whose chain of jumps is shorter. -/
theorem Later.chain {l : List SVal} {c0 c1 c2 c3 : SCont} {c4 c5 : Cell} {c7 : List SVal} {cc : SCont} {ch ch' : Nat} (h : ch ≤ ch')
    (hl : Later Γ n ⟨l, c0, c1, c2, c3, c4, c5, c7, cc, ch'⟩) : Later Γ n ⟨l, c0, c1, c2, c3, c4, c5, c7, cc, ch⟩ :=
  ⟨fun m hm x hd => hl.good m hm x ⟨hd.stack, hd.regs, hd.cc, hd.cp, hd.gv, hd.libs, hd.mll, Nat.le_trans hd.chain h, hd.com⟩⟩

/-- The induction of a loop: `Q m` says that the runs of at most `m` steps from every state of a family are good. -/
theorem loop_rec {Q : Nat → Prop} (n : Nat) (h : ∀ k, k ≤ n → (∀ m, m < k → Q m) → Q k) : ∀ m, m < n → Q m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih => exact fun hm => h m (Nat.le_of_lt hm) fun j hj => ih j hj (Nat.lt_trans hj hm)

end

end TvmLean.Engine
