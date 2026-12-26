import TvmLean.Proofs.Engine.Prims

/-!
# The engine: rules of the stack
-/

namespace TvmLean.Engine

open TvmLean Framed

/-- False: an instruction the engine has no rule for. (A structure, for the report.) -/
structure Stuck (i : Instr) : Prop where
  no : False

/-- An instruction the engine does not know: it stops there. -/
def wUnknown (i : Instr) : Wp := fun _ _ _ _ => Stuck i

theorem unknown_rule (i : Instr) : Rule i (wUnknown i) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw => hw.no.elim

set_option hygiene false in
/-- The beginning of the proof of a rule: the handler opened, the hypotheses named. -/
macro "rule_start" : tactic => `(tactic| (intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw; vm_open))

theorem setStack_setStack (s : SState) (l l' : List SVal) : (s.setStack l).setStack l' = s.setStack l' := by cases s; rfl

/-! ## Moves of the stack -/

/-- What an instruction does to the stack by the primitives `VM.swap`, `VM.fetch` and `VM.push` (what was
fetched), `VM.pop`. -/
inductive StkOp
  | swap (i j : Nat)
  | fetch (k : Nat)
  | drop

def StkOp.act : StkOp → VM Unit
  | .swap i j => VM.swap i j
  | .fetch k => VM.fetch k >>= VM.push
  | .drop => VM.pop >>= fun _ => pure ()

def StkOp.K (o : StkOp) (l : List SVal) (f : List SVal → Prop) : Prop :=
  match o with
  | .swap i j => swapK l i j f
  | .fetch k => fetchK l k fun v => f (v :: l)
  | .drop => popK l fun _ l => f l

def stkK (p : List StkOp) (l : List SVal) (f : List SVal → Prop) : Prop :=
  match p with
  | [] => f l
  | o :: p => o.K l fun l => stkK p l f

def wStk (p : List StkOp) : Wp := fun _ K _ s => stkK p s.stack fun l => K (s.setStack l)

section
variable {Γ : Ctx} {x₀ : VmState} {R : Array BitString} {s : SState} {x : VmState} {Q : Unit → VmState → Prop}

theorem Out.stkOp {o : StkOp} {F : List SVal → Prop} (h : Here Γ x₀ R s x) (hw : o.K s.stack F)
    (k : ∀ l y, F l → Here Γ x₀ R (s.setStack l) y → Q () y) : Out x₀ R (ExceptT.run o.act x) Q := by
  cases o with
  | swap i j => exact Out.swap h hw fun l hl hh => k l _ hl hh
  | fetch i => exact Out.bind (Out.fetch h hw fun v hv => Out.push h v fun hh => k _ _ hv hh)
  | drop => exact Out.bind (Out.pop h hw fun _ l hl hh => k l _ hl hh)

/-- One move, then others. -/
theorem Out.stk {o : StkOp} {p : List StkOp} {F : List SVal → Prop} {f : VM Unit} (h : Here Γ x₀ R s x)
    (hw : stkK (o :: p) s.stack F)
    (k : ∀ l y, stkK p l F → Here Γ x₀ R (s.setStack l) y → Out x₀ R (ExceptT.run f y) Q) :
    Out x₀ R (ExceptT.run (o.act >>= fun _ => f) x) Q :=
  Out.bind (Out.stkOp h hw fun l y hl hh => k l y hl hh)

theorem Out.stkLast {o : StkOp} {F : List SVal → Prop} (h : Here Γ x₀ R s x) (hw : stkK [o] s.stack F)
    (k : ∀ l y, F l → Here Γ x₀ R (s.setStack l) y → Q () y) : Out x₀ R (ExceptT.run o.act x) Q :=
  Out.stkOp h hw fun l y hl hh => k l y hl hh

/-- The moves of a list one after the other. -/
def StkOp.all : List StkOp → VM Unit
  | [] => pure ()
  | o :: p => o.act >>= fun _ => StkOp.all p

theorem Out.stkAll {p : List StkOp} {F : List SVal → Prop} (h : Here Γ x₀ R s x) (hw : stkK p s.stack F)
    (k : ∀ l y, F l → Here Γ x₀ R (s.setStack l) y → Q () y) : Out x₀ R (ExceptT.run (StkOp.all p) x) Q := by
  induction p generalizing s x with
  | nil =>
    refine Out.pure (k s.stack x hw ?_)
    have : s.setStack s.stack = s := by cases s; rfl
    rw [this]; exact h
  | cons o p ih =>
    refine Out.stk h hw fun l y hl hh => ?_
    refine ih hh (by rw [setStack_stack]; exact hl) fun l' y' hl' hh' => ?_
    rw [setStack_setStack] at hh'
    exact k l' y' hl' hh'

end

/-- A rule for an instruction whose handler makes the moves `p`, or fails for the depth of the stack. -/
theorem stk_rule {i : Instr} (p : List StkOp)
    (e : ∀ x, ExceptT.run (execInstr i) x = ExceptT.run (StkOp.all p) x ∨ ExceptT.run (execInstr i) x = (.error .stkUnd, x)) :
    Rule i (wStk p) := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw
  rcases e x with e | e <;> rw [e]
  · exact Out.stkAll h hw fun l y hl hh => hh.next (hK _ hl)
  · exact h.err' (by decide)

theorem bind_unit (m : VM Unit) (x : VmState) : ExceptT.run (m >>= fun _ => (pure () : VM Unit)) x = ExceptT.run m x := by
  rw [VM.run_bind]
  rcases ExceptT.run m x with ⟨_ | _, y⟩ <;> rfl

theorem bind_unit' (m : VM Unit) : (m >>= fun _ => (pure () : VM Unit)) = m := by
  funext x; exact bind_unit m x

theorem bind_assoc' {α β γ : Type} (m : VM α) (f : α → VM β) (g : β → VM γ) :
    (m >>= f) >>= g = m >>= fun a => f a >>= g := by
  funext x
  show ExceptT.run ((m >>= f) >>= g) x = ExceptT.run (m >>= fun a => f a >>= g) x
  simp only [VM.run_bind]
  rcases ExceptT.run m x with ⟨_ | a, y⟩
  · rfl
  · show _ = ExceptT.run (f a >>= g) y
    rw [VM.run_bind]; rfl

theorem pure_bind' {α β : Type} (a : α) (f : α → VM β) : (pure a : VM α) >>= f = f a := by
  funext x; rfl

/-- The proof that the handler makes the moves. -/
macro "stk_eq" : tactic => `(tactic| (intro x; vm_open; simp only [StkOp.all, StkOp.act, bind_unit', bind_assoc', pure_bind']; first | exact Or.inl trivial | exact Or.inl rfl | (split; exact Or.inl rfl; exact Or.inr rfl)))

def wNop : Wp := fun _ K _ s => K s
theorem nop_rule : Rule .nop wNop := by
  rule_start
  exact Out.pure (h.next (hK _ hw))

theorem push_rule (k : Nat) : Rule (.push k) (wStk [.fetch k]) := stk_rule _ (by stk_eq)
theorem pop_rule (k : Nat) : Rule (.pop k) (wStk [.swap 0 k, .drop]) := stk_rule _ (by stk_eq)
theorem xchg0_rule (k : Nat) : Rule (.xchg0 k) (wStk [.swap 0 k]) := stk_rule _ (by stk_eq)
theorem xchg1_rule (k : Nat) : Rule (.xchg1 k) (wStk [.swap 1 k]) := stk_rule _ (by stk_eq)
theorem xchg2_rule (x y : Nat) : Rule (.xchg2 x y) (wStk [.swap 1 x, .swap 0 y]) := stk_rule _ (by stk_eq)
theorem xchg3_rule (x y z : Nat) : Rule (.xchg3 x y z) (wStk [.swap 2 x, .swap 1 y, .swap 0 z]) := stk_rule _ (by stk_eq)
theorem xcpu_rule (x y : Nat) : Rule (.xcpu x y) (wStk [.swap 0 x, .fetch y]) := stk_rule _ (by stk_eq)
theorem xc2pu_rule (x y z : Nat) : Rule (.xc2pu x y z) (wStk [.swap 1 x, .swap 0 y, .fetch z]) := stk_rule _ (by stk_eq)
theorem xcpuxc_rule (x y z : Nat) : Rule (.xcpuxc x y z) (wStk [.swap 1 x, .fetch y, .swap 0 1, .swap 0 z]) := stk_rule _ (by stk_eq)
theorem xcpu2_rule (x y z : Nat) : Rule (.xcpu2 x y z) (wStk [.swap 0 x, .fetch y, .fetch (z + 1)]) := stk_rule _ (by stk_eq)
theorem puxc2_rule (x y z : Nat) : Rule (.puxc2 x y z) (wStk [.fetch x, .swap 0 2, .swap 1 y, .swap 0 z]) := stk_rule _ (by stk_eq)
theorem puxc_rule (x y : Nat) : Rule (.puxc x y) (wStk [.fetch x, .swap 0 1, .swap 0 y]) := stk_rule _ (by stk_eq)
theorem puxcpu_rule (x y z : Nat) : Rule (.puxcpu x y z) (wStk [.fetch x, .swap 0 1, .swap 0 y, .fetch z]) := stk_rule _ (by stk_eq)
theorem pu2xc_rule (x y z : Nat) : Rule (.pu2xc x y z) (wStk [.fetch x, .swap 0 1, .fetch y, .swap 0 1, .swap 0 z]) := stk_rule _ (by stk_eq)
theorem push2_rule (x y : Nat) : Rule (.push2 x y) (wStk [.fetch x, .fetch (y + 1)]) := stk_rule _ (by stk_eq)
theorem push3_rule (x y z : Nat) : Rule (.push3 x y z) (wStk [.fetch x, .fetch (y + 1), .fetch (z + 2)]) := stk_rule _ (by stk_eq)
theorem rot_rule : Rule .rot (wStk [.swap 1 2, .swap 0 1]) := stk_rule _ (by stk_eq)
theorem rotRev_rule : Rule .rotRev (wStk [.swap 0 1, .swap 1 2]) := stk_rule _ (by stk_eq)
theorem twoSwap_rule : Rule .twoSwap (wStk [.swap 1 3, .swap 0 2]) := stk_rule _ (by stk_eq)
theorem twoDup_rule : Rule .twoDup (wStk [.fetch 1, .fetch 1]) := stk_rule _ (by stk_eq)
theorem twoOver_rule : Rule .twoOver (wStk [.fetch 3, .fetch 3]) := stk_rule _ (by stk_eq)
theorem tuck_rule : Rule .tuck (wStk [.swap 0 1, .fetch 1]) := stk_rule _ (by stk_eq)

end TvmLean.Engine
