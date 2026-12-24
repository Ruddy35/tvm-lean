import TvmLean.Proofs.Engine.RulesStack
import TvmLean.Proofs.Exec.Spec.Stack

/-!
# The engine: rules of integers and truth values
-/

namespace TvmLean.Engine

open TvmLean Framed

section
variable {Γ : Ctx} {x₀ : VmState} {R : Array BitString} {s : SState} {x : VmState} {n : Nat} {K : SState → Prop}

/-- The end of a handler: a value pushed, the run goes on. -/
theorem Out.pushLast (hK : ∀ s, K s → Later Γ n s) (h : Here Γ x₀ R s x) (v : SVal) {w : Value} (e : w = v.den)
    (hw : K (s.setStack (v :: s.stack))) : Out x₀ R (ExceptT.run (VM.push w) x) (fun _ y => Next Γ x₀ R n y) := by
  subst e
  exact Out.push h v fun hh => hh.next (hK _ hw)

theorem Out.smallLast (hK : ∀ s, K s → Later Γ n s) (h : Here Γ x₀ R s x) (v : SVal) {k : Int} (e : .int (.num k) = v.den)
    (hw : K (s.setStack (v :: s.stack))) : Out x₀ R (ExceptT.run (VM.pushSmallInt k) x) (fun _ y => Next Γ x₀ R n y) := by
  rw [VM.run_pushSmallInt, e, h.den.stack]
  exact Here.next (h.setStack (v :: s.stack)) (hK _ hw)

theorem Out.intLast (hK : ∀ s, K s → Later Γ n s) (h : Here Γ x₀ R s x) {i : IntVal} {quiet : Bool}
    (hw : pushIntK i quiet fun v => K (s.setStack (v :: s.stack))) :
    Out x₀ R (ExceptT.run (VM.pushIntQuiet i quiet) x) (fun _ y => Next Γ x₀ R n y) :=
  Out.pushIntQuiet h hw fun _ _ hv hh => hh.next (hK _ hv)

end

/-- `PUSHINT`: a literal that fits, by a comparison of numerals. -/
def fitsLit (n : Int) : Bool :=
  match n with
  | .ofNat n => Nat.blt n 115792089237316195423570985008687907853269984665640564039457584007913129639936
  | .negSucc n => Nat.blt n 115792089237316195423570985008687907853269984665640564039457584007913129639936

theorem fitsLit_fits {n : Int} (h : fitsLit n = true) : Fits n := by
  unfold fitsLit at h
  split at h
  · have := Nat.le_of_ble_eq_true h
    constructor <;> simp only [Int.ofNat_eq_coe] <;> omega
  · have := Nat.le_of_ble_eq_true h
    constructor <;> omega

def wPushInt (i : IntVal) : Wp := fun _ K _ s =>
  match i with
  | .nan => False
  | .num n => match fitsLit n with
    | true => K (s.setStack (.int n :: s.stack))
    | false => False

theorem pushInt_rule (i : IntVal) : Rule (.pushInt i) (wPushInt i) := by
  rule_start
  cases i with
  | nan => exact hw.elim
  | num k =>
    unfold wPushInt at hw
    simp only at hw
    split at hw
    · exact Out.intLast (K := K) hK h (fun _ => hw)
    · exact hw.elim

/-- `PUSHPOW2 e`, `PUSHPOW2DEC e`, `PUSHNEGPOW2 e`: a number known when the code is. -/
def wPushNum (n : Int) : Wp := fun _ K _ s => K (s.setStack (.int n :: s.stack))

theorem pushPow2_rule (e : Nat) : Rule (.pushPow2 e) (wPushNum (2 ^ e)) := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw
  rw [Spec.pushPow2]
  exact Here.next (h.setStack' (l := .int (2 ^ e) :: s.stack) (l' := x.stack.push _) (by rw [h.den.stack]; rfl)) (hK _ hw)

/-- An instruction of two integers with an integer result. -/
def wBin (f : IntVal → IntVal → IntVal) (quiet : Bool) : Wp := fun _ K _ s =>
  popIntK s.stack fun y l => popIntK l fun x l => pushIntK (f x y) quiet fun v => K (s.setStack (v :: l))

theorem bin_rule {i : Instr} (f : IntVal → IntVal → IntVal) (quiet : Bool)
    (e : ∀ x, ExceptT.run (execInstr i) x = ExceptT.run (VM.checkUnderflow 2 >>= fun _ => VM.popInt >>= fun y => VM.popInt >>= fun x =>
      VM.pushIntQuiet (f x y) quiet) x) : Rule i (wBin f quiet) := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw
  rw [e]
  refine Out.bind (Out.checkUnderflow h ?_)
  refine Out.bind (Out.popInt h hw ?_)
  intro y l hw hh
  refine Out.bind (Out.popInt (F := fun x l => pushIntK (f x y) quiet fun v => K (s.setStack (v :: l))) hh
    (by rw [setStack_stack]; exact hw) ?_)
  intro x' l hw hh
  rw [setStack_setStack] at hh
  exact Out.intLast (K := K) hK hh (by simpa only [setStack_setStack, setStack_stack] using hw)

theorem add_rule : Rule .add (wBin IntVal.add false) := bin_rule _ _ (by intro x; vm_open)
theorem sub_rule' : Rule .sub (wBin IntVal.sub false) := bin_rule _ _ (by intro x; vm_open)
theorem mul_rule : Rule .mul (wBin IntVal.mul false) := bin_rule _ _ (by intro x; vm_open)

/-- An instruction of one integer with an integer result. -/
def wUn (f : IntVal → IntVal) (quiet : Bool) : Wp := fun _ K _ s =>
  popIntK s.stack fun x l => pushIntK (f x) quiet fun v => K (s.setStack (v :: l))

theorem un_rule {i : Instr} (f : IntVal → IntVal) (quiet : Bool)
    (e : ∀ x, ExceptT.run (execInstr i) x = ExceptT.run (VM.popInt >>= fun x => VM.pushIntQuiet (f x) quiet) x) : Rule i (wUn f quiet) := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw
  rw [e]
  refine Out.bind (Out.popInt h hw ?_)
  intro y l hw hh
  exact Out.intLast (K := K) hK hh (by simpa only [setStack_setStack, setStack_stack] using hw)

theorem inc_rule : Rule .inc (wUn IntVal.inc false) := un_rule _ _ (by intro x; vm_open)
theorem dec_rule : Rule .dec (wUn IntVal.dec false) := un_rule _ _ (by intro x; vm_open)

/-- Two finite integers, else an exception. -/
def numsK (x y : IntVal) (f : Int → Int → Prop) : Prop :=
  match x with
  | .nan => True
  | .num a => match y with
    | .nan => True
    | .num b => f a b

/-- A comparison of two integers. -/
def wCmp (p : Int → Int → Prop) (d : ∀ a b, Decidable (p a b)) : Wp := fun _ K _ s =>
  popIntK s.stack fun y l => popIntK l fun x l => numsK x y fun a b => K (s.setStack (.flag (p a b) (d a b) :: l))

theorem cmp_rule {i : Instr} (p : Int → Int → Prop) [d : ∀ a b, Decidable (p a b)] (f : IntVal → IntVal → VM Unit)
    (e : ∀ x, ExceptT.run (execInstr i) x = ExceptT.run (VM.checkUnderflow 2 >>= fun _ => VM.popInt >>= fun y => VM.popInt >>= fun x =>
      f x y) x) (e1 : ∀ y, f .nan y = VM.pushIntQuiet .nan false) (e2 : ∀ a, f (.num a) .nan = VM.pushIntQuiet .nan false)
    (e3 : ∀ a b, f (.num a) (.num b) = VM.pushSmallInt (if p a b then -1 else 0)) : Rule i (wCmp p d) := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw
  rw [e]
  refine Out.bind (Out.checkUnderflow h ?_)
  refine Out.bind (Out.popInt h hw ?_)
  intro y l hw hh
  refine Out.bind (Out.popInt (F := fun x l => numsK x y fun a b => K (s.setStack (.flag (p a b) (d a b) :: l))) hh
    (by rw [setStack_stack]; exact hw) ?_)
  intro x' l hw hh
  rw [setStack_setStack] at hh
  cases x' with
  | nan => rw [e1]; exact hh.err' (e := .intOv) (by decide)
  | num a =>
    cases y with
    | nan => rw [e2]; exact hh.err' (e := .intOv) (by decide)
    | num b =>
      rw [e3]
      exact Out.smallLast (K := K) hK hh (.flag (p a b) (d a b)) rfl (by simpa only [setStack_setStack, setStack_stack] using hw)

set_option hygiene false in
macro "cmp_eq" : tactic => `(tactic| (refine cmp_rule _ ?f (fun x => ?h) ?a ?b ?c; (case h => (vm_open; rfl)); (case a => (intro y; cases y <;> rfl)); (case b => exact fun _ => rfl); (case c => exact fun _ _ => rfl)))

theorem leq_rule : Rule .leq (wCmp (· ≤ ·) inferInstance) := by cmp_eq
theorem less_rule : Rule .less (wCmp (· < ·) inferInstance) := by cmp_eq
theorem greater_rule : Rule .greater (wCmp (· > ·) inferInstance) := by cmp_eq
theorem geq_rule : Rule .geq (wCmp (· ≥ ·) inferInstance) := by cmp_eq
theorem equal_rule : Rule .equal (wCmp (· = ·) inferInstance) := by cmp_eq
theorem neq_rule : Rule .neq (wCmp (· ≠ ·) inferInstance) := by cmp_eq

/-- A comparison with a literal (`LESSINT n`, ...). -/
def wCmpInt (p : Int → Int → Prop) (d : ∀ a b, Decidable (p a b)) (k : Int) : Wp := fun _ K _ s =>
  popIntK s.stack fun x l => numsK x (.num 0) fun a _ => K (s.setStack (.flag (p a k) (d a k) :: l))

theorem cmpInt_rule {i : Instr} (p : Int → Int → Prop) [d : ∀ a b, Decidable (p a b)] (k : Int) (f : IntVal → VM Unit)
    (e : ∀ x, ExceptT.run (execInstr i) x = ExceptT.run (VM.popInt >>= fun x => f x) x)
    (e1 : f .nan = VM.pushIntQuiet .nan false)
    (e3 : ∀ a, f (.num a) = VM.pushSmallInt (if p a k then -1 else 0)) : Rule i (wCmpInt p d k) := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw
  rw [e]
  refine Out.bind (Out.popInt h hw ?_)
  intro x' l hw hh
  cases x' with
  | nan => rw [e1]; exact hh.err' (e := .intOv) (by decide)
  | num a =>
    rw [e3]
    exact Out.smallLast (K := K) hK hh (.flag (p a k) (d a k)) rfl (by simpa only [setStack_setStack, setStack_stack] using hw)

set_option hygiene false in
macro "cmpInt_eq" : tactic => `(tactic| (refine cmpInt_rule _ _ ?f (fun x => ?h) ?a ?b; (case h => (vm_open; rfl)); (case a => exact rfl); (case b => exact fun _ => rfl)))

theorem lessInt_rule (k : Int) : Rule (.lessInt k) (wCmpInt (· < ·) inferInstance k) := by cmpInt_eq
theorem gtInt_rule (k : Int) : Rule (.gtInt k) (wCmpInt (· > ·) inferInstance k) := by cmpInt_eq
theorem eqInt_rule (k : Int) : Rule (.eqInt k) (wCmpInt (· = ·) inferInstance k) := by cmpInt_eq
theorem neqInt_rule (k : Int) : Rule (.neqInt k) (wCmpInt (· ≠ ·) inferInstance k) := by cmpInt_eq

end TvmLean.Engine
