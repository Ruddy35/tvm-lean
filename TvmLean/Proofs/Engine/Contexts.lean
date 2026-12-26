import TvmLean.Proofs.Engine.Run
import TvmLean.Proofs.Check.Upgrade
import TvmLean.Proofs.Tx.ActsBy
import TvmLean.Proofs.Tx.Counter
import TvmLean.Proofs.Layout.MsgAddr
import TvmLean.Proofs.Check.MsgAddr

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

/-! ## What may be done without a master (`Tx.Guarded`)

The rule asks of the data and of the actions one by one: each is kept along a run (`GuardData`, `ActsBy`), so that a state may forget
the rest. -/

/-- What `Tx.Guarded` asks of the data `c4`, with the invariant. -/
def GuardData (P : Option Cell → Prop) (F : List Tx.Place) (M D : List Tx.Who) (e : Tx.Env) (old c4 : Cell) : Prop :=
  P (some c4) ∧ (∀ s ∈ F, s.Same c4 old ∨ Tx.Authorised M e old) ∧ (c4 = old ∨ Tx.Authorised D e old)

/-- What it asks of the actions. -/
abbrev GuardActs (S T K B : List Tx.Who) (e : Tx.Env) (old : Cell) : Cell → Prop :=
  ActsBy (fun held mode msg => Tx.Authorised S e old ∧ (Tx.Authorised B e old ∨ Tx.Answers e mode msg) ∧ (Tx.Authorised T e old ∨ held = true ∨ Tx.Carries e mode msg)) (fun _ => Tx.Authorised K e old)
    (Tx.Authorised T e old) (e.balance ≤ e.value + ·) false true

/-- What a run with the rule has to end with, for codes of which nothing is asked (`k`). -/
abbrev GuardEnd (k : Cell → Prop) (F : List Tx.Place) (M D S T K B : List Tx.Who) (e : Tx.Env) (old : Cell) : Cell → Cell → Prop :=
  fun c4 c5 => Acts k c5 ∧ Tx.Guarded F M D S T K B e old c4 c5

/-- The data are an ordinary cell. -/
def Ordinary (d : Option Cell) : Prop := (d.getD Cell.empty).special = false

section
variable {P : Option Cell → Prop} {k : Cell → Prop} {F : List Tx.Place} {M D S T K B : List Tx.Who} {e : Tx.Env} {old : Cell} {gv lo : Nat} {libs : Array Cell}
  {mll : Option Nat}

theorem guardEnd_of (hk : ∀ c, k c) {c4 c5 : Cell} (h5 : GuardActs S T K B e old c5) (h4 : GuardData Ordinary F M D e old c4) :
    GuardEnd k F M D S T K B e old c4 c5 := ⟨.any hk, fun _ => ⟨.inl h4.1, h4.2.1, h4.2.2, h5⟩⟩

theorem atEnd_guard {ec : Int} {c4 c5 : Cell} (hP : ∀ d, P d) (hk : ∀ c, k c) (h5 : GuardActs S T K B e old c5) (h4 : GuardData Ordinary F M D e old c4) :
    AtEnd (keepsActsCtx P (GuardEnd k F M D S T K B e old) gv lo libs mll) ec c4 c5 := ⟨hP _, guardEnd_of hk h5 h4⟩

theorem atCom_guard {c4 c5 : Cell} (hP : ∀ d, P d) (hk : ∀ c, k c) (h5 : GuardActs S T K B e old c5) (h4 : GuardData Ordinary F M D e old c4) :
    AtCom (keepsActsCtx P (GuardEnd k F M D S T K B e old) gv lo libs mll) c4 c5 := ⟨hP _, guardEnd_of hk h5 h4⟩

/-- **A run that need not be followed**: told by one of each list whatever it does is allowed (a new code that runs at once, an instruction the engine does not
know). -/
theorem later_free {n : Nat} {s : SState} (hP : ∀ d, P d) (hk : ∀ c, k c) (hM : ∀ x ∈ F, Tx.Authorised M e old) (hD : Tx.Authorised D e old)
    (hS : Tx.Authorised S e old) (hT : Tx.Authorised T e old) (hK : Tx.Authorised K e old) (hB : Tx.Authorised B e old) :
    Later (keepsActsCtx P (GuardEnd k F M D S T K B e old) gv lo libs mll) n s :=
  ⟨fun _ _ _ _ _ _ _ => ⟨hP _, .any hk, fun _ => ⟨.inr hK, fun x hx => .inr (hM x hx), .inr hD, .any (fun _ _ _ => ⟨hS, .inl hB, .inl hT⟩) (fun _ => hK) hT⟩⟩⟩

/-- As `later_free`, of the end of a run. -/
theorem atEnd_free {ec : Int} {c4 c5 : Cell} (hP : ∀ d, P d) (hk : ∀ c, k c) (hM : ∀ x ∈ F, Tx.Authorised M e old) (hD : Tx.Authorised D e old)
    (hS : Tx.Authorised S e old) (hT : Tx.Authorised T e old) (hK : Tx.Authorised K e old) (hB : Tx.Authorised B e old) :
    AtEnd (keepsActsCtx P (GuardEnd k F M D S T K B e old) gv lo libs mll) ec c4 c5 :=
  ⟨hP _, .any hk, fun _ => ⟨.inr hK, fun x hx => .inr (hM x hx), .inr hD, .any (fun _ _ _ => ⟨hS, .inl hB, .inl hT⟩) (fun _ => hK) hT⟩⟩

theorem atCom_free {c4 c5 : Cell} (hP : ∀ d, P d) (hk : ∀ c, k c) (hM : ∀ x ∈ F, Tx.Authorised M e old) (hD : Tx.Authorised D e old)
    (hS : Tx.Authorised S e old) (hT : Tx.Authorised T e old) (hK : Tx.Authorised K e old) (hB : Tx.Authorised B e old) :
    AtCom (keepsActsCtx P (GuardEnd k F M D S T K B e old) gv lo libs mll) c4 c5 :=
  ⟨hP _, .any hk, fun _ => ⟨.inr hK, fun x hx => .inr (hM x hx), .inr hD, .any (fun _ _ _ => ⟨hS, .inl hB, .inl hT⟩) (fun _ => hK) hT⟩⟩

/-- As `later_free`, of all the runs of a kind. -/
theorem keeps_free {r : StepResult} (hP : ∀ d, P d) (hk : ∀ c, k c) (hM : ∀ x ∈ F, Tx.Authorised M e old) (hD : Tx.Authorised D e old)
    (hS : Tx.Authorised S e old) (hT : Tx.Authorised T e old) (hK : Tx.Authorised K e old) (hB : Tx.Authorised B e old) : KeepsActs P (GuardEnd k F M D S T K B e old) r :=
  fun _ => ⟨hP _, .any hk, fun _ => ⟨.inr hK, fun x hx => .inr (hM x hx), .inr hD, .any (fun _ _ _ => ⟨hS, .inl hB, .inl hT⟩) (fun _ => hK) hT⟩⟩

/-- Of data that are no ordinary cell nothing is asked. -/
theorem guard_special (hP : ∀ d, P d) (hk : ∀ c, k c) (h : ¬old.special = false) (r : StepResult) :
    KeepsActs P (GuardEnd k F M D S T K B e old) r := fun _ => ⟨hP _, .any hk, fun h' => absurd h' h⟩

end

/-! ### With the counter of the data (`Tx.CounterBy`) beside it

A run that need not be followed may do anything, with the counter too: there is no `later_free` of these. -/

/-- As `GuardEnd`, with the counter. -/
abbrev GuardCount (k : Cell → Prop) (F : List Tx.Place) (M D S T K B : List Tx.Who) (s : Tx.Place) (w q w' q' : Nat) (W : List Tx.Who) (e : Tx.Env) (old : Cell) :
    Cell → Cell → Prop := fun c4 c5 => Acts k c5 ∧ Tx.Guarded F M D S T K B e old c4 c5 ∧ Tx.CounterBy s w q w' q' W e old c4 c5

/-- What it asks of data that were changed, beside `GuardData`: that they are an ordinary cell, and of their counter (`Tx.CountData`). -/
def Counts (s : Tx.Place) (w q w' q' : Nat) (W : List Tx.Who) (e : Tx.Env) (old : Cell) (d : Option Cell) : Prop :=
  Ordinary d ∧ Tx.CountData s w q w' q' W e old (d.getD Cell.empty)

section
variable {P : Option Cell → Prop} {k : Cell → Prop} {F : List Tx.Place} {M D S T K B W : List Tx.Who} {e : Tx.Env} {old : Cell} {gv lo : Nat} {libs : Array Cell}
  {mll : Option Nat} {s : Tx.Place} {w q w' q' : Nat}

theorem GuardData.counted {c : Cell} (h : GuardData Ordinary F M D e old c) (hc : Tx.CountData s w q w' q' W e old c) : GuardData (Counts s w q w' q' W e old) F M D e old c :=
  ⟨⟨h.1, hc⟩, h.2⟩
theorem GuardData.ordinary {c : Cell} (h : GuardData (Counts s w q w' q' W e old) F M D e old c) : GuardData Ordinary F M D e old c := ⟨h.1.1, h.2⟩
theorem GuardData.count {c : Cell} (h : GuardData (Counts s w q w' q' W e old) F M D e old c) : Tx.CountData s w q w' q' W e old c := h.1.2
theorem GuardData.special {c : Cell} (h : GuardData Ordinary F M D e old c) : c.special = false := h.1

theorem atEnd_count {ec : Int} {c4 c5 : Cell} (hP : ∀ d, P d) (hk : ∀ c, k c) (h5 : GuardActs S T K B e old c5) (h4 : GuardData Ordinary F M D e old c4)
    (hc : Tx.CounterBy s w q w' q' W e old c4 c5) : AtEnd (keepsActsCtx P (GuardCount k F M D S T K B s w q w' q' W e old) gv lo libs mll) ec c4 c5 :=
  ⟨hP _, .any hk, (guardEnd_of hk h5 h4).2, hc⟩

theorem atCom_count {c4 c5 : Cell} (hP : ∀ d, P d) (hk : ∀ c, k c) (h5 : GuardActs S T K B e old c5) (h4 : GuardData Ordinary F M D e old c4)
    (hc : Tx.CounterBy s w q w' q' W e old c4 c5) : AtCom (keepsActsCtx P (GuardCount k F M D S T K B s w q w' q' W e old) gv lo libs mll) c4 c5 :=
  ⟨hP _, .any hk, (guardEnd_of hk h5 h4).2, hc⟩

theorem count_special (hP : ∀ d, P d) (hk : ∀ c, k c) (h : ¬old.special = false) (r : StepResult) :
    KeepsActs P (GuardCount k F M D S T K B s w q w' q' W e old) r := fun _ => ⟨hP _, .any hk, fun h' => absurd h' h, fun h' => absurd h' h⟩

end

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
/-! The fields `F` of the data, one by one. -/

theorem fields_same {F : List Tx.Place} {Q : Prop} {old : Cell} : ∀ s ∈ F, s.Same old old ∨ Q := fun s _ => Or.inl (by
  unfold Tx.Place.Same; split <;> rfl)
theorem fields_told {F : List Tx.Place} {Q : Prop} {new old : Cell} (h : Q) : ∀ s ∈ F, s.Same new old ∨ Q := fun _ _ => Or.inr h
theorem fields_nil {Q : Prop} {new old : Cell} : ∀ s ∈ ([] : List Tx.Place), s.Same new old ∨ Q := fun _ h => nomatch h
theorem fields_cons {p : Tx.Place} {F : List Tx.Place} {Q : Prop} {new old : Cell} (h : p.Same new old) (t : ∀ s ∈ F, s.Same new old ∨ Q) :
    ∀ s ∈ p :: F, s.Same new old ∨ Q := List.forall_mem_cons.2 ⟨Or.inl h, t⟩

/-- Where the address at the bit `p` of the cell `c` ends: a term, not a variable, so that two paths that read the same address have the same
rest; and one with `p` in it once, so that the place after many addresses is no larger than their number. -/
def addrEnd (c : Cell) (p gv : Nat) : Nat := match Slice.skipMessageAddr ⟨c, p, 0⟩ gv with
  | .ok r => r.bitPos
  | .error _ => p

/-- What is left of a slice after the address it starts with. -/
@[reducible] def afterAddr (s : Slice) (gv : Nat) : Slice := ⟨s.cell, addrEnd s.cell s.bitPos gv, s.refPos⟩

theorem skip_afterAddr {s r : Slice} {gv : Nat} (h : s.skipMessageAddr gv = .ok r) : r = afterAddr s gv := by
  obtain ⟨q, rfl, h1, h2⟩ := Slice.skipMessageAddr_shape h
  obtain ⟨c, p, k⟩ := s
  obtain ⟨n, hn, hs, hl⟩ := Layout.Local.msgAddr gv c p k _ (Nat.le_trans h1 h2) h
  have e := hl c p 0 hs rfl
  simp only at e
  simp only [afterAddr, addrEnd, e]
  exact hn

theorem addr_rest (c : Cell) (p k gv : Nat) (P : Slice → Prop)
    (h : Slice.skipMessageAddr ⟨c, p, k⟩ gv = .ok ⟨c, addrEnd c p gv, k⟩ → P ⟨c, addrEnd c p gv, k⟩) : ∀ r, Slice.skipMessageAddr ⟨c, p, k⟩ gv = .ok r → P r := by
  intro r hr
  have e := skip_afterAddr hr
  subst e
  exact h hr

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
