import TvmLean.Proofs.Exec.Step

/-!
# What a run commits, as a predicate: `MapsTo`

The goal of the exploration that builds the behaviour map of a contract
(TvmLean/Proofs/Check/Map.lean, `tools/contract-map`), as `Keeps` is that of `ran_case`
(TvmLean/Proofs/Check/Tactic.lean): if the run `r` commits, `Q` holds of its exit code and of the data
`c4` and the action list `c5` it commits. `Q` is unknown while the paths are explored: each end of a
path adds the case `Q` must have there, and the map is the least such predicate (an inductive
predicate, one constructor per path), of which `MapsTo` is then a theorem.

The first argument (`Kept`) holds nothing: the goal mentions there the variables of the conditions
of the path, so that no step of the run clears a condition whose variables the state no longer
mentions (`vm_clear_unused`).
-/

namespace TvmLean

/-- The exit code of a run's result as the VM returns it (`-1` of a normal exit is C++'s exit code 0,
`-2` is 1, an exception its number). -/
def StepResult.exitCode : StepResult → Int
  | .halt ec _ => ec
  | .continue _ => 0

namespace Check

/-- The variables a goal keeps (see the module docstring): nothing. -/
structure Kept : Type

/-- Nothing kept. -/
def Kept.nil : Kept := {}

/-- `x` and the variables of `k`. -/
@[irreducible] def Kept.var {α : Type} (_x : α) (_k : Kept) : Kept := {}

/-- What the run `r` commits satisfies `Q`: of its exit code, its committed `c4` and `c5`. Nothing is
said of a run that commits nothing. -/
def MapsTo (_kept : Kept) (Q : Int → Cell → Cell → Prop) (r : StepResult) : Prop :=
  r.state.cstate.committed = true → Q r.exitCode r.state.cstate.c4 r.state.cstate.c5

/-- A run that commits nothing satisfies any `Q`. -/
theorem mapsTo_of_not_committed {κ : Kept} {Q : Int → Cell → Cell → Prop} (r : StepResult)
    (h : r.state.cstate.committed = false) : MapsTo κ Q r := by
  intro h'
  rw [h] at h'
  cases h'

theorem MapsTo.mono {κ κ' : Kept} {Q Q' : Int → Cell → Cell → Prop} {r : StepResult} (h : MapsTo κ Q r)
    (hq : ∀ ec c4 c5, Q ec c4 c5 → Q' ec c4 c5) : MapsTo κ' Q' r :=
  fun hc => hq _ _ _ (h hc)

/-- A run left as it is (a place the exploration does not go on from): what it commits, if it does. -/
theorem mapsTo_of_run {κ : Kept} {Q : Int → Cell → Cell → Prop} {r : StepResult}
    (h : r.state.cstate.committed = true → Q r.exitCode r.state.cstate.c4 r.state.cstate.c5) :
    MapsTo κ Q r := h

/-- The commit at a normal exit (`VmState.tryCommit`): `c4` and `c5` committed, or nothing. -/
theorem tryCommit_or (st : VmState) :
    st.tryCommit = (true, { st with cstate := { c4 := st.regs.c4, c5 := st.regs.c5, committed := true } }) ∨
      st.tryCommit = (false, st) := by
  unfold VmState.tryCommit
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The end of a run after a `COMMIT`: on a normal exit (`-1`, `-2`) its `c4` and `c5` are committed,
or, if they cannot be (`cell_ov`, C++ `VmState::try_commit`), what was committed stays; on any other
exit what was committed stays. -/
theorem mapsTo_haltResult_committed {κ : Kept} {Q : Int → Cell → Cell → Prop} {ec : Int} {st : VmState}
    (h : ec = -1 ∨ ec = -2 → Q ec st.regs.c4 st.regs.c5)
    (h1 : ∀ x, Q x st.cstate.c4 st.cstate.c5) :
    MapsTo κ Q (VmState.haltResult ec st) := by
  unfold MapsTo VmState.haltResult
  by_cases hec : ec = -1 ∨ ec = -2
  · rw [if_pos hec]
    rcases tryCommit_or st with hc | hc
    · rw [hc]; exact fun _ => h hec
    · rw [hc]; exact fun _ => h1 _
  · rw [if_neg hec]
    exact fun _ => h1 _

/-- The end of a run that nothing committed before (`VmState.haltResult`): on a normal exit its `c4`
and `c5` are committed. -/
theorem mapsTo_haltResult {κ : Kept} {Q : Int → Cell → Cell → Prop} {ec : Int} {st : VmState}
    (h0 : st.cstate.committed = false) (h : ec = -1 ∨ ec = -2 → Q ec st.regs.c4 st.regs.c5) :
    MapsTo κ Q (VmState.haltResult ec st) := by
  unfold MapsTo VmState.haltResult
  by_cases hec : ec = -1 ∨ ec = -2
  · rw [if_pos hec]
    rcases tryCommit_or st with hc | hc
    · rw [hc]; exact fun _ => h hec
    · rw [hc]; exact fun h' => absurd (h0.symm.trans h') Bool.false_ne_true
  · rw [if_neg hec]
    exact fun h' => absurd (h0.symm.trans h') Bool.false_ne_true

/-- A run that halts at once (`StepResult.halt`: out of fuel, out of gas) after a `COMMIT`: what was
committed stays. -/
theorem mapsTo_halt_committed {κ : Kept} {Q : Int → Cell → Cell → Prop} {ec : Int} {st : VmState}
    (h1 : ∀ x, Q x st.cstate.c4 st.cstate.c5) : MapsTo κ Q (StepResult.halt ec st) :=
  fun _ => h1 _

/-- The end of a run after a jump counted (`VmState.countJump`, which only charges gas) is that before. -/
theorem mapsTo_haltResult_countJump {κ : Kept} {Q : Int → Cell → Cell → Prop} {ec : Int} {st : VmState}
    (h : MapsTo κ Q (VmState.haltResult ec st)) : MapsTo κ Q (VmState.haltResult ec st.countJump) := by
  have h1 : st.countJump.regs = st.regs := by simp only [VmState.countJump]; split <;> rfl
  have h2 : st.countJump.cstate = st.cstate := by simp only [VmState.countJump]; split <;> rfl
  have h3 : st.countJump.maxDataDepth = st.maxDataDepth := by simp only [VmState.countJump]; split <;> rfl
  have h4 : st.countJump.tryCommit.1 = st.tryCommit.1 ∧
      st.countJump.tryCommit.2.cstate = st.tryCommit.2.cstate := by
    unfold VmState.tryCommit
    rw [h1, h3]
    split <;> simp [h2]
  unfold MapsTo VmState.haltResult at h ⊢
  by_cases hec : ec = -1 ∨ ec = -2
  · rw [if_pos hec] at h ⊢
    generalize st.countJump.tryCommit = p at h4 ⊢
    generalize st.tryCommit = p' at h4 h
    obtain ⟨ok, s1⟩ := p
    obtain ⟨ok', s2⟩ := p'
    simp only at h4
    obtain ⟨rfl, h5⟩ := h4
    cases ok
    · simp only [Bool.false_eq_true, if_false, StepResult.state, StepResult.exitCode, h5] at h ⊢
      exact h
    · simp only [if_true, StepResult.state, StepResult.exitCode, h5] at h ⊢
      exact h
  · rw [if_neg hec] at h ⊢
    simp only [StepResult.state, StepResult.exitCode, h2] at h ⊢
    exact h

/-- **The induction of a loop** (over the steps left): a run from every state of the family
`S x⃗` satisfies `Q x⃗` if it does given that every shorter run from a state of the family does. The
family is given as a predicate on the fuel. -/
theorem fuel_rec {P : Nat → Prop} (h : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n :=
  Nat.strongRecOn n h

end Check

end TvmLean
