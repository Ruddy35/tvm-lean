import TvmLean.Proofs.Engine.Run
import TvmLean.Proofs.Check.Upgrade

/-!
# The engine: what the runs of `contract-check` are about

The contexts (`Ctx`) of the statements `Keeps P` and `KeepsActs P A` of TvmLean/Proofs/Check/Tactic.lean.
-/

namespace TvmLean.Engine

open TvmLean Framed Check

/-- The context of `Keeps P`. -/
def keepsCtx (P : Option Cell → Prop) (gv lo : Nat) (libs : Array Cell) (mll : Option Nat) : Ctx where
  P := Keeps P
  End _ c4 c5 := P (some c4) ∧ SafeActs c5
  Com c4 c5 := P (some c4) ∧ SafeActs c5
  gv := gv
  lo := lo
  libs := libs
  mll := mll

theorem keepsCtx_ok {P : Option Cell → Prop} {gv lo : Nat} (h : lo ≤ gv) (libs : Array Cell) (mll : Option Nat) :
    (keepsCtx P gv lo libs mll).Ok where
  ver := h
  fin ec st hec hc he := by
    refine keeps_haltResult ec st (fun hcm => ?_) (fun _ => he)
    have := hc (.halt 0 st) rfl
    exact this hcm
  com c4 c5 h r hr := by
    intro _
    rw [hr]; exact h

/-- The context of `KeepsActs P A`. -/
def keepsActsCtx (P : Option Cell → Prop) (A : Cell → Cell → Prop) (gv lo : Nat) (libs : Array Cell) (mll : Option Nat) : Ctx where
  P := KeepsActs P A
  End _ c4 c5 := P (some c4) ∧ A c4 c5
  Com c4 c5 := P (some c4) ∧ A c4 c5
  gv := gv
  lo := lo
  libs := libs
  mll := mll

theorem keepsActsCtx_ok {P : Option Cell → Prop} {A : Cell → Cell → Prop} {gv lo : Nat} (h : lo ≤ gv) (libs : Array Cell)
    (mll : Option Nat) : (keepsActsCtx P A gv lo libs mll).Ok where
  ver := h
  fin ec st hec hc he := by
    refine keepsActs_haltResult ec st (fun hcm => ?_) (fun _ => he)
    have := hc (.halt 0 st) rfl
    exact this hcm
  com c4 c5 h r hr := by
    intro _
    rw [hr]; exact h

theorem atEnd_data {P : Option Cell → Prop} {gv lo : Nat} {libs : Array Cell} {mll : Option Nat} {c4 : Cell}
    (h : AtEnd (keepsCtx P gv lo libs mll) (-1) c4 Cell.empty) : P (some c4) := h.holds.1

theorem atEnd_both {P : Option Cell → Prop} {gv lo : Nat} {libs : Array Cell} {mll : Option Nat} {ec : Int} {c4 c5 : Cell}
    (h : SafeActs c5) (hp : P (some c4)) : AtEnd (keepsCtx P gv lo libs mll) ec c4 c5 := ⟨hp, h⟩

theorem atCom_both {P : Option Cell → Prop} {gv lo : Nat} {libs : Array Cell} {mll : Option Nat} {c4 c5 : Cell}
    (h : SafeActs c5) (hp : P (some c4)) : AtCom (keepsCtx P gv lo libs mll) c4 c5 := ⟨hp, h⟩

theorem atEndActs_data {P : Option Cell → Prop} {A : Cell → Cell → Prop} {gv lo : Nat} {libs : Array Cell} {mll : Option Nat} {c4 : Cell}
    (h : AtEnd (keepsActsCtx P A gv lo libs mll) (-1) c4 Cell.empty) : P (some c4) := h.holds.1

theorem atEndActs_both {P : Option Cell → Prop} {A : Cell → Cell → Prop} {gv lo : Nat} {libs : Array Cell} {mll : Option Nat} {ec : Int}
    {c4 c5 : Cell} (h : A c4 c5) (hp : P (some c4)) : AtEnd (keepsActsCtx P A gv lo libs mll) ec c4 c5 := ⟨hp, h⟩

theorem atComActs_both {P : Option Cell → Prop} {A : Cell → Cell → Prop} {gv lo : Nat} {libs : Array Cell} {mll : Option Nat}
    {c4 c5 : Cell} (h : A c4 c5) (hp : P (some c4)) : AtCom (keepsActsCtx P A gv lo libs mll) c4 c5 := ⟨hp, h⟩

/-- An end of `Keeps P` whose action list is known. -/
theorem atEnd_acts {P : Option Cell → Prop} {gv lo : Nat} {libs : Array Cell} {mll : Option Nat} {ec : Int} {c4 c5 : Cell}
    (h : SafeActs c5) (hp : True → P (some c4) ∧ SafeActs Cell.empty) : AtEnd (keepsCtx P gv lo libs mll) ec c4 c5 :=
  ⟨(hp trivial).1, h⟩

theorem atCom_acts {P : Option Cell → Prop} {gv lo : Nat} {libs : Array Cell} {mll : Option Nat} {c4 c5 : Cell}
    (h : SafeActs c5) (hp : True → P (some c4) ∧ SafeActs Cell.empty) : AtCom (keepsCtx P gv lo libs mll) c4 c5 :=
  ⟨(hp trivial).1, h⟩

/-- An evaluation stopped at a `match` on the sign of an integer. -/
theorem int_sign {f g : Nat → Prop} (n : Int) (h : 0 ≤ n → f n.toNat) (h' : ∀ m, n = .negSucc m → g m) :
    Int.rec (motive := fun _ => Prop) f g n := by
  cases n with
  | ofNat m => exact h (Int.natCast_nonneg m)
  | negSucc m => exact h' m rfl

/-- An evaluation stopped at a `match` on an optional cell. -/
theorem opt_cases {α : Type} {f : α → Prop} {g : Prop} (o : Option α) (h : o = none → g) (h' : ∀ c, o = some c → f c) :
    Option.rec (motive := fun _ => Prop) g f o := by
  cases o with
  | none => exact h rfl
  | some c => exact h' c rfl

/-! ## A value taken apart again

A value that was looked at before (`o = some a`) is the same when it is looked at again: no new variable. -/

theorem again_some {o : Option Cell} {a : Cell} {P : Cell → Prop} (h : o = some a) (p : P a) : ∀ b, o = some b → P b := by
  subst h; intro b hb; cases hb; exact p
theorem again_ok {o : Except Excno Slice} {a : Slice} {P : Slice → Prop} (h : o = .ok a) (p : P a) : ∀ b, o = .ok b → P b := by
  subst h; intro b hb; cases hb; exact p
theorem again_num {v : Value} {a : Int} {P : Int → Prop} (h : v = .int (.num a)) (p : P a) : ∀ b, v = .int (.num b) → P b := by
  subst h; intro b hb; cases hb; exact p
theorem again_tuple {v : Value} {a : Array Value} {P : Array Value → Prop} (h : v = .tuple a) (p : P a) : ∀ b, v = .tuple b → P b := by
  subst h; intro b hb; cases hb; exact p
theorem again_cell {v : Value} {a : Cell} {P : Cell → Prop} (h : v = .cell a) (p : P a) : ∀ b, v = .cell b → P b := by
  subst h; intro b hb; cases hb; exact p
theorem again_slice {v : Value} {a : Slice} {P : Slice → Prop} (h : v = .slice a) (p : P a) : ∀ b, v = .slice b → P b := by
  subst h; intro b hb; cases hb; exact p
theorem again_builder {v : Value} {a : Builder} {P : Builder → Prop} (h : v = .builder a) (p : P a) : ∀ b, v = .builder b → P b := by
  subst h; intro b hb; cases hb; exact p

theorem int_inj {a b : IntVal} (h : Value.int a = Value.int b) : a = b := by cases h; rfl

/-- The action list a run starts with: a name of its own, for the places of a proof where it is the action list. -/
@[reducible] def emptyActs : Cell := Cell.empty

theorem emptyActs_safe : SafeActs emptyActs := .empty

theorem emptyActs_acts (K : Cell → Prop) : Acts K emptyActs := .empty

/-! ## An action list read from a message

A contract that installs an action list it was given walks over it first: each node with the tag of `action_send_msg`, down
to an empty slice. The walk keeps `SafeActs x → SafeActs c`, `x` the node it is at, `c` the list. -/

/-- A step of the walk: the tag was compared (`SDBEGINS`), the walk goes on at the first reference. -/
theorem walk_step {c x : Cell} {p q k : Nat} {tag : BitString} (h : SafeActs x → SafeActs c)
    (htag : (Slice.haveBits ⟨x, p, q⟩ k && Slice.readBits ⟨x, p, q⟩ k == tag) = true) (hp : p = 0) (hk : k = 32)
    (ht : tag = natToBits 0x0ec3c86d 32) : SafeActs x.refs[0]! → SafeActs c := fun h' => h (.sendTag (by
  subst hp hk ht
  simp only [Bool.and_eq_true, beq_iff_eq] at htag
  exact htag.2) h')

/-- The end of the walk: nothing is left of the node. -/
theorem walk_end {x : Cell} {p r : Nat} (h : x.bits.size ≤ p ∧ x.refs.size ≤ r) (hp : p = 0) (hr : r = 0) : SafeActs x := by
  subst hp hr
  exact .terminal ⟨Nat.le_zero.mp h.1, Nat.le_zero.mp h.2⟩

end TvmLean.Engine
