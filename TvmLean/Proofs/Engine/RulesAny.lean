import TvmLean.Proofs.Engine.RulesSize
import TvmLean.Proofs.Exec.FramedExtraBalance

/-!
# The engine: instructions of which only the kinds of the results are said

`wAny k alts`: the instruction takes `k` entries and leaves, for one of the lists of `alts`, any values of these kinds (the last the top one). For
the instructions that are rare in the codes met, and whose results a rule seldom rests on; the proof is one of the steps of the handler (`Steps`: nothing but
the stack changes).
-/

namespace TvmLean.Engine

open TvmLean Framed

/-- The kinds of a value nothing more is known of. -/
inductive Kind
  | int
  /-- this number -/
  | lit (n : Int)
  | cell | slice | builder | tuple | any

def Kind.Is : Kind → Value → Prop
  | .int, v => ∃ n, v = .int (.num n)
  | .lit n, v => v = .int (.num n)
  | .cell, v => ∃ c, v = .cell c
  | .slice, v => ∃ s, v = .slice s
  | .builder, v => ∃ b, v = .builder b
  | .tuple, v => ∃ t, v = .tuple t
  | .any, _ => True

/-- Values of these kinds put on the stack. -/
def Gives : List Kind → Stack → Stack → Prop
  | [], s, s' => s' = s
  | k :: ks, s, s' => ∃ v, k.Is v ∧ Gives ks (s.push v) s'

/-- `k` entries taken, for one of the lists values given. -/
def Eff : Nat → List (List Kind) → Stack → Stack → Prop
  | 0, alts, s, s' => ∃ ks ∈ alts, Gives ks s s'
  | k + 1, alts, s, s' => ∃ s0 v, s = Array.push s0 v ∧ Eff k alts s0 s'

def givesK : List Kind → List SVal → (List SVal → Prop) → Prop
  | [], l, f => f l
  | k :: ks, l, f => match k with
    | .int => ∀ n : Int, givesK ks (.int n :: l) f
    | .lit n => givesK ks (.int n :: l) f
    | .cell => ∀ c : Cell, givesK ks (.cell c :: l) f
    | .slice => ∀ (c : Cell) (b r : Nat), givesK ks (.slice c b 0 r :: l) f
    | .builder => ∀ b : Builder, givesK ks (.builder b :: l) f
    | .tuple => ∀ t : Array Value, givesK ks (.any (.tuple t) :: l) f
    | .any => ∀ v : Value, givesK ks (.any v :: l) f

def altsK : List (List Kind) → (List Kind → Prop) → Prop
  | [], _ => True
  | ks :: l, f => match l with
    | [] => f ks
    | _ => f ks ∧ altsK l f

def wAny (k : Nat) (alts : List (List Kind)) : Wp := fun _ K _ s => underK s.stack k fun l => altsK alts fun ks => givesK ks l fun l' => K (s.setStack l')

theorem altsK_mem {alts : List (List Kind)} {f : List Kind → Prop} (h : altsK alts f) : ∀ ks ∈ alts, f ks := by
  induction alts with
  | nil => nofun
  | cons a l ih =>
    intro ks hks
    cases l with
    | nil => cases hks with
      | head => exact h
      | tail _ h => cases h
    | cons b l => cases hks with
      | head => exact h.1
      | tail _ hks => exact ih h.2 ks hks

theorem givesK_ok {ks : List Kind} {l : List SVal} {f : List SVal → Prop} (h : givesK ks l f) {s' : Stack} (hg : Gives ks (denStack l) s') :
    ∃ l', s' = denStack l' ∧ f l' := by
  induction ks generalizing l with
  | nil => exact ⟨l, hg, h⟩
  | cons k ks ih =>
    obtain ⟨v, hv, hg⟩ := hg
    cases k with
    | int => obtain ⟨n, rfl⟩ := hv; exact ih (l := .int n :: l) (h n) hg
    | lit n => obtain rfl := hv; exact ih (l := .int n :: l) h hg
    | cell => obtain ⟨n, rfl⟩ := hv; exact ih (l := .cell n :: l) (h n) hg
    | slice => obtain ⟨s, rfl⟩ := hv; exact ih (l := .slice s.cell s.bitPos 0 s.refPos :: l) (h s.cell s.bitPos s.refPos) hg
    | builder => obtain ⟨n, rfl⟩ := hv; exact ih (l := .builder n :: l) (h n) hg
    | tuple => obtain ⟨n, rfl⟩ := hv; exact ih (l := .any (.tuple n) :: l) (h n) hg
    | any => exact ih (l := .any v :: l) (h v) hg

theorem eff_under {k : Nat} {alts : List (List Kind)} {l : List SVal} {s' : Stack} (h : Eff k alts (denStack l) s') {f : List SVal → Prop}
    (hf : underK l k f) : ∃ l', f l' ∧ ∃ ks ∈ alts, Gives ks (denStack l') s' := by
  induction k generalizing l with
  | zero => exact ⟨l, by unfold underK at hf; exact hf, h⟩
  | succ k ih =>
    obtain ⟨s0, v, hs, h⟩ := h
    obtain ⟨v', l', rfl, rfl, _⟩ := denStack_push hs
    exact ih h hf

/-- The rule of an instruction whose handler has these steps. -/
theorem any_rule {i : Instr} {m : VM Unit} (k : Nat) (alts : List (List Kind)) (e : ∀ x, ExceptT.run (execInstr i) x = ExceptT.run m x)
    (hm : Steps m (fun _ s s' => Eff k alts s s')) : Rule i (wAny k alts) :=
  steps_rule e hm fun _ _ _ s hw _ h => by
    obtain ⟨l, hl, ks, hks, hg⟩ := eff_under h hw
    obtain ⟨l', e, hk⟩ := givesK_ok (altsK_mem hl ks hks) hg
    exact ⟨l', e, Or.inl hk⟩

theorem Steps.pushIntQuiet_kind (i : IntVal) : Steps (VM.pushIntQuiet i false) (fun _ s s' => ∃ n, s' = s.push (.int (.num n))) := by
  cases i with
  | nan =>
    refine Steps.mono (P := fun _ _ _ => False) ?_ fun _ _ _ h => h.elim
    unfold VM.pushIntQuiet
    exact Steps.throw _ (by decide) _
  | num x => exact Steps.mono (Steps.pushIntQuiet_num x) fun _ s s' h => ⟨x, h⟩

theorem Steps.pushIntQuiet_kind_bind {β : Type} {i : IntVal} {f : Unit → VM β} {R : Stack → Stack → Prop}
    (hf : ∀ a, Steps (f a) (fun _ s1 s' => ∀ s n, s1 = s.push (.int (.num n)) → R s s')) : Steps (VM.pushIntQuiet i false >>= f) (fun _ s s' => R s s') :=
  Steps.mono (Steps.bind (Steps.pushIntQuiet_kind i) hf) (by
    rintro _ s s'' ⟨_, s1, ⟨n, h1⟩, h2⟩
    exact h2 s n h1)

theorem Steps.pushIntQuiet_kind_end {i : IntVal} {R : Stack → Stack → Prop} (h : ∀ s n, R s (s.push (.int (.num n)))) :
    Steps (VM.pushIntQuiet i false) (fun _ s s' => R s s') :=
  Steps.mono (Steps.pushIntQuiet_kind i) (fun _ s s' ⟨n, h'⟩ => by rw [h']; exact h s n)

theorem Steps.tupleGas (n : Nat) : Steps (modify fun st => st.consumeTupleGas n : VM Unit) (fun _ s s' => s' = s) := by
  intro st
  rw [VM.run_modify]
  have h : Frame st (st.consumeTupleGas n) ∧ (st.consumeTupleGas n).stack = st.stack ∧ (st.consumeTupleGas n).librariesMissed = st.librariesMissed := by
    unfold VmState.consumeTupleGas; try split
    all_goals exact ⟨rfl, rfl, rfl⟩
  exact ⟨h.1, fun _ _ => h.2.1, nofun, fun _ => h.2.2⟩

theorem Steps.checkNewCellDepth (refs : Array Cell) : Steps (VM.checkNewCellDepth refs) (fun _ s s' => s' = s) := by
  intro st
  unfold VM.checkNewCellDepth
  split
  · simp only [VM.run_bind, VM.run_get, VM.bindRes_ok]
    split
    · simp only [VM.run_bind, VM.run_throw, VM.bindRes_error]; exact ⟨Frame.refl _, nofun, fun _ h => by cases h; decide, fun _ => trivial⟩
    · exact ⟨Frame.refl _, nofun, fun _ h => by cases h; decide, fun _ => rfl⟩
  · rw [VM.run_pure]; exact ⟨Frame.refl _, fun _ _ => rfl, nofun, fun _ => rfl⟩

theorem intToBitsTwos_err {n : Int} {k : Nat} {e : Excno} (h : intToBitsTwos n k = .error e) : 2 ≤ e.toInt := by
  cases k with
  | zero => simp [intToBitsTwos, pure, Except.pure] at h
  | succ k =>
    rw [intToBitsTwos_eq _ _ (by omega)] at h
    split at h
    · cases h
    · cases h; decide

macro_rules
  | `(tactic| steps_keep) => `(tactic| first | exact Steps.tupleGas _ | exact Steps.checkNewCellDepth _)

macro_rules
  | `(tactic| steps_err) => `(tactic| exact intToBitsTwos_err (by assumption))

macro_rules
  | `(tactic| steps_pop) => `(tactic| exact Steps.pop)

section
variable {k : Nat} {alts : List (List Kind)} {ks : List Kind} {s s' : Stack} {a b c d : Kind} {v w x y : Value}
theorem Eff.pop (h : Eff k alts s s') : Eff (k + 1) alts (s.push v) s' := ⟨s, v, rfl, h⟩
theorem Eff.give (h : Gives ks s s') : Eff 0 (ks :: alts) s s' := ⟨ks, .head _, h⟩
theorem Eff.skip (h : Eff 0 alts s s') : Eff 0 (ks :: alts) s s' := h.imp fun _ h => ⟨.tail _ h.1, h.2⟩
theorem gives0 : Gives [] s s := rfl
theorem gives1 (ha : a.Is v) : Gives [a] s (s.push v) := ⟨v, ha, rfl⟩
theorem gives2 (ha : a.Is v) (hb : b.Is w) : Gives [a, b] s ((s.push v).push w) := ⟨v, ha, w, hb, rfl⟩
theorem gives3 (ha : a.Is v) (hb : b.Is w) (hc : c.Is x) : Gives [a, b, c] s (((s.push v).push w).push x) := ⟨v, ha, w, hb, x, hc, rfl⟩
theorem gives4 (ha : a.Is v) (hb : b.Is w) (hc : c.Is x) (hd : d.Is y) : Gives [a, b, c, d] s ((((s.push v).push w).push x).push y) :=
  ⟨v, ha, w, hb, x, hc, y, hd, rfl⟩
theorem isInt (n : Int) : Kind.int.Is (.int (.num n)) := ⟨n, rfl⟩
theorem isLit (n : Int) : (Kind.lit n).Is (.int (.num n)) := rfl
theorem isCell (n : Cell) : Kind.cell.Is (.cell n) := ⟨n, rfl⟩
theorem isSlice (n : Slice) : Kind.slice.Is (.slice n) := ⟨n, rfl⟩
theorem isBuilder (n : Builder) : Kind.builder.Is (.builder n) := ⟨n, rfl⟩
theorem isTuple (n : Array Value) : Kind.tuple.Is (.tuple n) := ⟨n, rfl⟩
theorem isAny (v : Value) : Kind.any.Is v := trivial
end

/-- One of the kinds of results: `Gives ks s (((s.push _).push _)..)`, by its form. -/
macro "gives_close" : tactic => `(tactic| (with_reducible first
  | exact gives0
  | refine gives1 ?_
  | refine gives2 ?_ ?_
  | refine gives3 ?_ ?_ ?_
  | refine gives4 ?_ ?_ ?_ ?_) <;> with_reducible first
    | exact isInt _ | exact isLit _ | exact isCell _ | exact isSlice _ | exact isBuilder _ | exact isTuple _ | exact isAny _)

macro "eff_close" : tactic => `(tactic| (
  repeat (with_reducible refine Eff.pop ?_)
  first
    | (with_reducible refine Eff.give ?_; gives_close)
    | (with_reducible refine Eff.skip (Eff.give ?_); gives_close)
    | (with_reducible refine Eff.skip (Eff.skip (Eff.give ?_)); gives_close)))

/-- As `steps_auto`, for `Eff`, by the forms of the programs. -/
macro "eff_steps" : tactic => `(tactic| repeat' (first
  | (with_reducible simp only [pure_bind, bind_assoc, VM.pushSmallInt, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false, reduceIte])
  | (with_reducible refine Steps.keep_bind ?_ (fun _ => ?_); with_reducible steps_keep)
  | (with_reducible refine Steps.pop_bind ?_ (fun _ => ?_); with_reducible steps_pop)
  | (with_reducible refine Steps.push_bind (fun _ => ?_))
  | (with_reducible refine Steps.pushIntQuiet_bind (fun _ => ?_))
  | (with_reducible refine Steps.pushIntQuiet_kind_bind (fun _ => ?_))
  | (with_reducible refine Steps.push_end ?_)
  | (with_reducible refine Steps.pushIntQuiet_end ?_)
  | (with_reducible refine Steps.pushIntQuiet_kind_end ?_)
  | (with_reducible refine Steps.pure_end ?_)
  | (with_reducible refine Steps.keep_end ?_ ?_; with_reducible steps_keep)
  | (with_reducible refine Steps.throw_bind ?_; steps_err)
  | (with_reducible refine Steps.throw_R ?_; steps_err)
  | (with_reducible refine Steps.ite_bind (fun _ => ?_) (fun _ => ?_))
  | (with_reducible refine Steps.ite_R (fun _ => ?_) (fun _ => ?_))
  | (intros; subst_vars; eff_close)
  | split))

/-- `any_rule`, the handler followed by its steps. -/
macro "any_steps" : tactic => `(tactic| (
  refine any_rule (m := ?m) _ _ ?e ?h
  case e => intro x; vm_open; exact rfl
  case h =>
    try dsimp only [execTupleOpExplode, execTupleOpExplodeVar, execTupleOpIndex, execTupleOpIndex2, execTupleOpIndex3, execTupleOpIndexQ, execTupleOpIndexVar, execTupleOpIndexVarQ, execTupleOpIsTuple, execTupleOpLast, execTupleOpMktuple, execTupleOpMktupleVar, execTupleOpQtlen, execTupleOpSetIndex, execTupleOpSetIndexQ, execTupleOpSetIndexVar, execTupleOpSetIndexVarQ, execTupleOpTlen, execTupleOpTpop, execTupleOpTpush, execTupleOpUnpackFirst, execTupleOpUnpackFirstVar, execTupleOpUntuple, execTupleOpUntupleVar, execCellOpBbitrefs, execCellOpBchk, execCellOpBchkBitsImm, execCellOpBdepth, execCellOpBrefs, execCellOpBrembitrefs, execCellOpBrembits, execCellOpBremrefs, execCellOpCdepthI, execCellOpCdepthIX, execCellOpChashI, execCellOpChashIX, execCellOpClevel, execCellOpClevelMask, execCellOpExt, execCellOpLdOnes, execCellOpLdSame, execCellOpLdZeroes, execCellOpLoadLeInt, execCellOpPldRefVar, execCellOpSchkBitRefs, execCellOpSchkBits, execCellOpSchkRefs, execCellOpSdepth, execCellOpSplit, execCellOpSubslice]
    eff_steps))

set_option maxHeartbeats 1000000

theorem loadIntVar_rule (u p : Bool) : Rule (.loadIntVar u p false) (wAny 2 (if p then [[.int]] else [[.int, .slice]])) := by cases p <;> any_steps
theorem pow2_rule : Rule (.contExt .pow2) (wAny 1 [[.int]]) := by any_steps
theorem lshift_rule : Rule (.lshift) (wAny 2 [[.int]]) := by any_steps
theorem rshift_rule : Rule (.rshift) (wAny 2 [[.int]]) := by any_steps
theorem sgn_rule : Rule (.sgn) (wAny 1 [[.int]]) := by any_steps
theorem bbits_rule : Rule (.bbits) (wAny 1 [[.int]]) := by any_steps
theorem sdSubstr_rule : Rule (.cellOp .sdSubstr) (wAny 3 [[.slice]]) := by any_steps
theorem indexVar_rule : Rule (.tupleOp .indexVar) (wAny 2 [[.any]]) := by any_steps
theorem tlen_rule : Rule (.tupleOp .tlen) (wAny 1 [[.int]]) := by any_steps
theorem loadIntQ_rule (u p : Bool) (k : Nat) : Rule (.loadInt u p true k) (wAny 1 (if p then [[.int, .lit (-1)], [.lit 0]] else [[.int, .slice, .lit (-1)], [.slice, .lit 0]])) := by cases p <;> any_steps
theorem ubitsize_rule : Rule (.ubitsize false) (wAny 1 [[.int]]) := by any_steps
theorem tpop_any : Rule (.tupleOp .tpop) (wAny 1 [[.tuple, .any]]) := by any_steps
theorem tpush_any : Rule (.tupleOp .tpush) (wAny 2 [[.tuple]]) := by any_steps
theorem setIndexVar_rule : Rule (.tupleOp .setIndexVar) (wAny 3 [[.tuple]]) := by any_steps
theorem indexQ_rule (k : Nat) : Rule (.tupleOp (.indexQ k)) (wAny 1 [[.any]]) := by any_steps
theorem stSame_rule : Rule (.stSame) (wAny 3 [[.builder]]) := by any_steps
theorem stOnes_rule : Rule (.stOnes) (wAny 2 [[.builder]]) := by any_steps
theorem sdCntLead0_rule : Rule (.sdCntLead0) (wAny 1 [[.int]]) := by any_steps
theorem sdCntTrail1_rule : Rule (.cellOp .sdCntTrail1) (wAny 1 [[.int]]) := by any_steps
theorem strDump_rule : Rule (.debugOp .strDump) (wAny 0 [[]]) := by any_steps
theorem dump_rule (k : Nat) : Rule (.debugOp (.dump k)) (wAny 0 [[]]) := by any_steps
theorem sskipfirst_rule : Rule (.cellOp .sskipfirst) (wAny 3 [[.slice]]) := by any_steps
theorem scutlast_rule : Rule (.cellOp .scutlast) (wAny 3 [[.slice]]) := by any_steps
theorem scutfirst_rule : Rule (.cellOp .scutfirst) (wAny 3 [[.slice]]) := by any_steps
theorem split_rule : Rule (.cellOp (.split false)) (wAny 3 [[.slice, .slice]]) := by any_steps
theorem pldRefVar_rule : Rule (.cellOp .pldRefVar) (wAny 2 [[.cell]]) := by any_steps
theorem chashIX_rule : Rule (.cellOp .chashIX) (wAny 2 [[.int]]) := by any_steps
theorem brefs_rule : Rule (.cellOp .brefs) (wAny 1 [[.int]]) := by any_steps
theorem fitsConst_rule (u : Bool) (k : Nat) : Rule (.arithExt (.fitsConst u false k)) (wAny 1 [[.int]]) := by cases u <;> any_steps
theorem setIndex_any (k : Nat) : Rule (.tupleOp (.setIndex k)) (wAny 2 [[.tuple]]) := by any_steps
theorem last_rule : Rule (.tupleOp .last) (wAny 1 [[.any]]) := by any_steps
theorem qtlen_rule : Rule (.tupleOp .qtlen) (wAny 1 [[.int]]) := by any_steps
theorem index2_rule (i j : Nat) : Rule (.tupleOp (.index2 i j)) (wAny 1 [[.any]]) := by any_steps
theorem index3_rule (i j k : Nat) : Rule (.tupleOp (.index3 i j k)) (wAny 1 [[.any]]) := by any_steps
theorem sdempty_rule : Rule .sdempty (wAny 1 [[.int]]) := by any_steps
theorem stIntVar_rule (u r : Bool) : Rule (.stIntVar u r false) (wAny 3 [[.builder]]) := by cases r <;> any_steps
theorem endcst_rule : Rule .endcst (wAny 2 [[.builder]]) := by any_steps
theorem stIntFixedLe_rule (u : Bool) (k : Nat) : Rule (.stIntFixed u true false k) (wAny 2 [[.builder]]) := by any_steps
theorem gasConsumed_rule : Rule (.tonEnvOp .gasConsumed) (wAny 0 [[.int]]) := by
  refine any_rule (m := ?m) _ _ ?e ?h
  case e => intro x; vm_open; exact rfl
  case h => exact fun st => ⟨rfl, fun _ _ => ⟨_, .head _, _, ⟨_, rfl⟩, rfl⟩, nofun, fun _ => rfl⟩

end TvmLean.Engine
