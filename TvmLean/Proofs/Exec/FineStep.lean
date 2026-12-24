import TvmLean.Proofs.Exec.Framed
import TvmLean.Proofs.Exec.Havoc
import TvmLean.Proofs.Exec.Spec.TonEnv

/-!
# A step of a run by the outcome of its instruction alone

`runWith_fine`: a run about to execute the instruction `i` satisfies a property `P` that every result
which commits nothing more satisfies (`Keeps`), if the outcome of `i` is fine (`Fine`): an exception (or
out of gas) ends the run without a commit, and after a success `P` holds of the run from the state
the instruction leaves, with any gas, loaded cells and libraries and count of signatures. What a step
does besides its instruction (its gas and the checks of it, the exception handler, the runs of the
step again for libraries refused, `max_library_loads`) is dealt with here, once, instead of being
unfolded in the goal at every step. As `Framed.runWith_framed`, for instructions whose outcome is
known exactly: the outcome is the right side of the instruction's specification (`vm_spec`), its
branches taken by `Fine.ite`.

The hypotheses: an ordinary continuation without saved registers or closure data, codepage 0, nothing
said of what is committed (`cs`: nothing, or the state a `COMMIT` before committed), and (for the
exceptions) `c2` the handler `excQuit`.
-/

namespace TvmLean.Framed

open TvmLean

/-! ## Results that commit nothing more -/

/-- The result is not of a run stopped in front of code when its `fuel` was used up (`VmState.runWith` 0: the exit code
`fatal`, 12, which no halt of the VM has): it halted, or was about to enter the exception handler. -/
def Calm : StepResult → Prop
  | .halt ec st => ec = Excno.fatal.toInt → st.cc = .excQuit
  | .continue _ => True

theorem calm_runCont_halt (n : Nat) {ec : Int} (h : ec ≠ Excno.fatal.toInt) (st : VmState) : Calm (VmState.runCont execInstr n (.halt ec st)) := by
  rw [VmState.runCont_halt]
  unfold VmState.haltResult
  repeat' split
  all_goals
    intro he
    first | exact absurd he h | exact absurd he (by decide)

/-- The exit code of the handler `excQuit` is not that of a run stopped (`excQuit_step`). -/
theorem excQuit_ne (st : VmState) (e : Int) (hcc : st.cc = .excQuit)
    (hs : st.stack = #[.int (.num 0), .int (.num e)]) (he : 2 ≤ e) {ec : Int} {st' : VmState}
    (h : st.stepOnceWith execInstr = .halt ec st') : ec ≠ Excno.fatal.toInt := by
  have h12 : Excno.fatal.toInt = 12 := rfl
  have hpop : ExceptT.run VM.popInt st = (.ok (.num e), { st with stack := #[.int (.num 0)] }) := by
    rw [VM.run_popInt, hs]; rfl
  unfold VmState.stepOnceWith at h
  rw [hcc] at h
  simp only [VM.run_bind, hpop, VM.bindRes_ok] at h
  have key : ∀ (n : Int) (s : VmState), 0 ≤ n →
      (if s.jumpRanOut = true then s.countJump.outOfGasHalt else StepResult.halt (~~~n) s.countJump) = StepResult.halt ec st' → ec ≠ Excno.fatal.toInt := by
    intro n s h0 h
    split at h
    · simp only [VmState.outOfGasHalt, StepResult.halt.injEq] at h
      rw [← h.1]; decide
    · simp only [StepResult.halt.injEq] at h
      rw [← h.1, VM.int_complement, h12]; omega
  by_cases hr : e < 0 ∨ e > 65535
  · rw [if_pos hr] at h
    exact key _ _ (by decide) h
  · rw [if_neg hr] at h
    exact key e _ (by omega) h

/-- A step result after which a run keeps the committed state `cs`, whatever its fuel, and runs no code. -/
def Kept (cs : CommittedState) (r : StepResult) : Prop :=
  ∀ fuel, (VmState.runCont execInstr fuel r).state.cstate = cs ∧ Calm (VmState.runCont execInstr fuel r)

/-- What a property `P` of results is to satisfy at the state `st` of a run: it holds of the run stopped there, its fuel used
up, and of every result that commits nothing more than `cs` and stopped in front of no code. -/
structure Ends (P : StepResult → Prop) (cs : CommittedState) (st : VmState) : Prop where
  here : P (.halt Excno.fatal.toInt st)
  dead : ∀ r : StepResult, r.state.cstate = cs → Calm r → P r

/-- A property of what a run committed says nothing of a run stopped. -/
theorem Ends.all {P : StepResult → Prop} {cs : CommittedState} {st : VmState} (h : ∀ r : StepResult, r.state.cstate = cs → P r)
    (hc : st.cstate = cs) : Ends P cs st := ⟨h _ hc, fun r hr _ => h r hr⟩

/-- A halt that is not a normal exit (-1, -2) commits nothing. -/
theorem kept_halt {cs : CommittedState} {ec : Int} {st : VmState} (h1 : ec ≠ -1) (h2 : ec ≠ -2) (h0 : ec ≠ Excno.fatal.toInt) (hc : st.cstate = cs) :
    Kept cs (.halt ec st) := by
  intro fuel
  refine ⟨?_, calm_runCont_halt _ h0 _⟩
  simp only [VmState.runCont_halt, VmState.haltResult, h1, h2, or_self, if_false, StepResult.state_halt, hc]

/-- The handler `excQuit` ends the run without a commit on an exception of code at least 2 (as
`dead_excQuit`). -/
theorem kept_excQuit {cs : CommittedState} {st : VmState} {e : Int} (hcc : st.cc = .excQuit)
    (hs : st.stack = #[.int (.num 0), .int (.num e)]) (he : 2 ≤ e) (hc : st.cstate = cs)
    (hr : st.librariesRefused = #[]) (hm : st.librariesMissed = #[]) : Kept cs (.continue st) := by
  intro fuel
  rw [VmState.runCont_continue]
  cases fuel with
  | zero => exact ⟨hc, fun _ => hcc⟩
  | succ n =>
    obtain ⟨ec, st', h1, h2, h3, h4, h5⟩ := excQuit_step st e hcc hs he
    have h0 := excQuit_ne st e hcc hs he h1
    rw [VmState.runWith_succ', VmState.stepWith_unfold _ _ hr hm, h1]
    have hh : ∀ st'' : VmState, st''.cstate = st.cstate →
        (VmState.runCont execInstr n (.halt ec st'')).state.cstate = cs ∧ Calm (VmState.runCont execInstr n (.halt ec st'')) :=
      fun st'' hst => kept_halt h2 h3 h0 (by rw [hst]; exact hc) n
    split
    · exact hh st' h4
    · simp only [StepResult.state_halt, h5, hm, Array.isEmpty_empty, if_true, StepResult.mapState_halt]
      exact hh _ h4

theorem kept_outOfGas {cs : CommittedState} {st : VmState} (h : st.cstate = cs) :
    Kept cs (st.outOfGasHalt.mapState clearLibs) :=
  kept_halt (by decide) (by decide) (by decide) h

/-- An exception of code at least 2 raised with the handler `excQuit` (as `raise_dead`). -/
theorem kept_raise {cs : CommittedState} {st : VmState} {x : Int} (hc2 : st.regs.c2 = .excQuit) (hcom : st.cstate = cs)
    (hx : 2 ≤ x) :
    Kept cs ((st.raiseException x).mapState clearLibs) ∧ (st.raiseException x).state.librariesRefused = st.librariesRefused ∧
      (st.raiseException x).state.librariesMissed = st.librariesMissed := by
  unfold VmState.raiseException
  simp only [VmState.throwException, VmState.consumeGas, VmState.excHandlerNeedsMoreArgs, hc2]
  split
  · exact ⟨kept_outOfGas hcom, rfl, rfl⟩
  · simp only [Bool.false_eq_true, if_false]
    split
    · exact ⟨kept_outOfGas hcom, rfl, rfl⟩
    · exact ⟨kept_excQuit (e := x) rfl rfl hx hcom rfl rfl, rfl, rfl⟩

/-! ## The outcome of an instruction -/

/-- The state an instruction runs from: the code after it `rest`, the gas `g` left, the step counted,
the libraries `R` refused. -/
def before (st : VmState) (rest : Slice) (g : GasLimits) (R : Array BitString) : VmState :=
  { st with cc := .plain rest, gas := g, chainJumps := 0, handlingExc := false, steps := st.steps + 1,
            librariesRefused := R, librariesMissed := #[] }

/-- The state `s` with other gas, loaded cells and libraries and count of signatures, the libraries of
the step cleared: what the run goes on from. -/
def onward (s : VmState) (g : GasLimits) (lc : Array (Array UInt8)) (ll : Array BitString) (ck : Nat) : VmState :=
  { s with gas := g, loadedCells := lc, loadedLibraries := ll, chksgnCounter := ck,
           librariesRefused := #[], librariesMissed := #[] }

/-- The outcome `x` of an instruction is fine for `P` and runs of less than `fuel` steps. `R`, `mll`: the
libraries refused in the step and `max_library_loads`. -/
def Fine (P : StepResult → Prop) (cs : CommittedState) (fuel : Nat) (R : Array BitString) (mll : Option Nat)
    (x : Except Excno Unit × VmState) : Prop :=
  x.2.cstate = cs ∧ x.2.librariesRefused = R ∧ (mll = none → x.2.librariesMissed = #[]) ∧
    match x.1 with
    | .error e => 2 ≤ e.toInt ∧ x.2.regs.c2 = .excQuit
    | .ok _ => ∀ g lc ll ck n, n < fuel → P (VmState.runWith execInstr n (onward x.2 g lc ll ck))

theorem Fine.error {P : StepResult → Prop} {cs : CommittedState} {fuel : Nat} {R : Array BitString} {mll : Option Nat} {e : Excno}
    {s : VmState} (h1 : s.cstate = cs) (h2 : s.librariesRefused = R) (h3 : mll = none → s.librariesMissed = #[])
    (h4 : 2 ≤ e.toInt) (h5 : s.regs.c2 = .excQuit) : Fine P cs fuel R mll (.error e, s) :=
  ⟨h1, h2, h3, h4, h5⟩

theorem Fine.ok {P : StepResult → Prop} {cs : CommittedState} {fuel : Nat} {R : Array BitString} {mll : Option Nat} {u : Unit}
    {s : VmState} (h1 : s.cstate = cs) (h2 : s.librariesRefused = R) (h3 : mll = none → s.librariesMissed = #[])
    (h : ∀ g lc ll ck n, n < fuel → P (VmState.runWith execInstr n (onward s g lc ll ck))) :
    Fine P cs fuel R mll (.ok u, s) :=
  ⟨h1, h2, h3, h⟩

theorem Fine.ite {P : StepResult → Prop} {cs : CommittedState} {fuel : Nat} {R : Array BitString} {mll : Option Nat} {c c' : Prop}
    [Decidable c] {x y : Except Excno Unit × VmState} (hc : c = c') (hx : c' → Fine P cs fuel R mll x)
    (hy : ¬c' → Fine P cs fuel R mll y) : Fine P cs fuel R mll (if c then x else y) := by
  subst hc
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem Fine.ite_pos {P : StepResult → Prop} {cs : CommittedState} {fuel : Nat} {R : Array BitString} {mll : Option Nat} {c : Prop}
    [Decidable c] {x y : Except Excno Unit × VmState} (hc : c) (hx : Fine P cs fuel R mll x) :
    Fine P cs fuel R mll (if c then x else y) := by
  rw [if_pos hc]; exact hx

theorem Fine.ite_neg {P : StepResult → Prop} {cs : CommittedState} {fuel : Nat} {R : Array BitString} {mll : Option Nat} {c : Prop}
    [Decidable c] {x y : Except Excno Unit × VmState} (hc : ¬c) (hy : Fine P cs fuel R mll y) :
    Fine P cs fuel R mll (if c then x else y) := by
  rw [if_neg hc]; exact hy

/-- An exception an instruction throws to the handler `excQuit` (`THROW`, `THROWIF`): with a number of at
least 2 the run ends without a commit. -/
theorem Fine.throwToHandler {P : StepResult → Prop} {cs : CommittedState} {fuel : Nat} {R : Array BitString} {mll : Option Nat}
    {e : Int} {s : VmState} (hP : ∀ r : StepResult, r.state.cstate = cs → Calm r → P r)
    (h1 : s.cstate = cs) (h2 : s.librariesRefused = R) (h3 : mll = none → s.librariesMissed = #[])
    (h4 : 2 ≤ e) (h5 : s.regs.c2 = .excQuit) :
    Fine P cs fuel R mll (ExceptT.run (VM.throwToHandler fun st => st.throwException e) s) := by
  rw [VM.run_throwToHandler]
  have hc2 : ((s.throwException e).consumeGas exceptionGasPrice).regs.c2 = .excQuit := h5
  split
  · exact Fine.error h1 h2 h3 (by decide) hc2
  · split
    · exact Fine.error h1 h2 h3 (by decide) hc2
    · refine Fine.ok h1 h2 h3 (fun g lc ll ck n _ => ?_)
      have := kept_excQuit (cs := cs) (st := onward ((s.throwException e).consumeGas exceptionGasPrice) g lc ll ck)
        (e := e) h5 rfl h4 h1 rfl rfl n
      rw [VmState.runCont_continue] at this
      exact hP _ this.1 this.2

/-- A load of a cell in the outcome: it changes the gas and the loaded cells only, which are any. -/
theorem Fine.load {P : StepResult → Prop} {cs : CommittedState} {fuel : Nat} {R : Array BitString} {mll : Option Nat} {s : VmState}
    {c : Cell} (f : VmState → Except Excno Unit × VmState)
    (h : ∀ g lc, Fine P cs fuel R mll (f { s with gas := g, loadedCells := lc })) :
    Fine P cs fuel R mll (f (s.registerCellLoad c)) := by
  have e : s.registerCellLoad c = { s with gas := (s.registerCellLoad c).gas, loadedCells := (s.registerCellLoad c).loadedCells } := by
    unfold VmState.registerCellLoad
    simp only
    split <;> rfl
  rw [e]
  exact h _ _

/-- A signature check counted (`register_chksgn_call`): it changes the gas and the counters of the cheap
checks, which are any. -/
theorem Fine.chkSgn {P : StepResult → Prop} {cs : CommittedState} {fuel : Nat} {R : Array BitString}
    {mll : Option Nat} {s : VmState} (f : VmState → Except Excno Unit × VmState)
    (h : ∀ g ck fc, Fine P cs fuel R mll (f { s with gas := g, chksgnCounter := ck, freeGasConsumed := fc })) :
    Fine P cs fuel R mll (f s.registerChkSgnCall) := by
  have e : s.registerChkSgnCall = { s with gas := s.registerChkSgnCall.gas,
                                           chksgnCounter := s.registerChkSgnCall.chksgnCounter,
                                           freeGasConsumed := s.registerChkSgnCall.freeGasConsumed } := by
    unfold VmState.registerChkSgnCall
    split
    · rfl
    · simp only
      split <;> rfl
  rw [e]
  exact h _ _ _

/-- Loads of known cells in the outcome (`Havoc.loads`: the cells of the code a dictionary lookup
visits): they go through, or run out of gas, with any gas, loaded cells and libraries after them. -/
theorem Fine.loads {P : StepResult → Prop} {cs : CommittedState} {fuel : Nat} {R : Array BitString} {mll : Option Nat}
    {cells : List Cell} {s : VmState}
    (f : Except Excno Unit × VmState → Except Excno Unit × VmState)
    (hs : s.maxLibraryLoads = mll) (hm : s.librariesMissed = #[])
    (hok : ∀ g lc ll lm, (mll = none → lm = #[]) →
      Fine P cs fuel R mll (f (.ok (), { s with gas := g, loadedCells := lc, loadedLibraries := ll, librariesMissed := lm })))
    (herr : ∀ g lc ll lm, (mll = none → lm = #[]) →
      Fine P cs fuel R mll (f (.error .outOfGas,
        { s with gas := g, loadedCells := lc, loadedLibraries := ll, librariesMissed := lm }))) :
    Fine P cs fuel R mll (f (Havoc.loads cells s)) := by
  obtain ⟨r, st', h, hf, hr⟩ := VM.registerCellLoadList_frame cells s
  rw [← Havoc.loads_eq, h, hf.eq]
  have hlm : mll = none → st'.librariesMissed = #[] := fun hn => by rw [(hf.2 (hs.trans hn)).2, hm]
  rcases hr with rfl | rfl
  · exact hok _ _ _ _ hlm
  · exact herr _ _ _ _ hlm

/-- A step result after which `P` holds of the run, whatever its fuel. -/
def Done (P : StepResult → Prop) (r : StepResult) : Prop := ∀ fuel, P (VmState.runCont execInstr fuel r)

theorem Kept.done {P : StepResult → Prop} {cs : CommittedState} {r : StepResult}
    (hP : ∀ r : StepResult, r.state.cstate = cs → Calm r → P r) (h : Kept cs r) : Done P r := fun fuel => hP _ (h fuel).1 (h fuel).2

/-- What one run of a step gives, the libraries `R` refused: a state to go on from, a halt of which `P`
holds, or a result that commits nothing. -/
private def Once (P : StepResult → Prop) (fuel : Nat) (R : Array BitString) (mll : Option Nat) (r : StepResult) :
    Prop :=
  r.state.librariesRefused = R ∧ (mll = none → r.state.librariesMissed = #[]) ∧
    ((∃ s, r = .continue s ∧
        ∀ g lc ll ck n, n < fuel → P (VmState.runWith execInstr n (onward s g lc ll ck))) ∨
      (∃ ec s, r = .halt ec s ∧ P (VmState.haltResult ec (clearLibs s))) ∨ Done P (r.mapState clearLibs))

/-- What the step gives. -/
private def Whole (P : StepResult → Prop) (fuel : Nat) (r : StepResult) : Prop :=
  (∃ s, r = .continue s ∧ s.librariesRefused = #[] ∧ s.librariesMissed = #[] ∧
      ∀ g lc ll ck n, n < fuel → P (VmState.runWith execInstr n (onward s g lc ll ck))) ∨
    (∃ ec s, r = .halt ec s ∧ P (VmState.haltResult ec s)) ∨ Done P r

private theorem once_outOfGas {P : StepResult → Prop} {cs : CommittedState} {fuel : Nat} {R : Array BitString} {mll : Option Nat}
    {s : VmState} (hP : ∀ r : StepResult, r.state.cstate = cs → Calm r → P r) (h1 : s.cstate = cs) (h2 : s.librariesRefused = R)
    (h3 : mll = none → s.librariesMissed = #[]) : Once P fuel R mll s.outOfGasHalt :=
  ⟨h2, h3, Or.inr (Or.inr ((kept_outOfGas h1).done hP))⟩

/-- Out of gas at the end of a step, the jump of which C++ makes first before version 4
(`VmState.finishJump`): only the gas and the steps depend on it. -/
private theorem once_finishJump {P : StepResult → Prop} {cs : CommittedState} {fuel : Nat} {R : Array BitString}
    {mll : Option Nat} {s : VmState} (hP : ∀ r : StepResult, r.state.cstate = cs → Calm r → P r) (h1 : s.cstate = cs)
    (h2 : s.librariesRefused = R) (h3 : mll = none → s.librariesMissed = #[]) :
    Once P fuel R mll s.finishJump.outOfGasHalt := by
  rw [VmState.finishJump_eq]
  exact once_outOfGas hP h1 h2 h3

private theorem once_raise {P : StepResult → Prop} {cs : CommittedState} {fuel : Nat} {R : Array BitString} {mll : Option Nat}
    {s : VmState} {x : Int} (hP : ∀ r : StepResult, r.state.cstate = cs → Calm r → P r) (h1 : s.cstate = cs) (h2 : s.librariesRefused = R)
    (h3 : mll = none → s.librariesMissed = #[]) (hx : 2 ≤ x) (hc2 : s.regs.c2 = .excQuit) :
    Once P fuel R mll (s.raiseException x) := by
  obtain ⟨d, e1, e2⟩ := kept_raise (x := x) hc2 h1 hx
  exact ⟨by rw [e1, h2], fun hn => by rw [e2, h3 hn], Or.inr (Or.inr (d.done hP))⟩

private theorem once_continue {P : StepResult → Prop} {fuel : Nat} {R : Array BitString} {mll : Option Nat}
    {s : VmState} (h2 : s.librariesRefused = R) (h3 : mll = none → s.librariesMissed = #[])
    (h : ∀ g lc ll ck n, n < fuel → P (VmState.runWith execInstr n (onward s g lc ll ck))) :
    Once P fuel R mll (.continue s) :=
  ⟨h2, h3, Or.inl ⟨s, rfl, h⟩⟩

private theorem once_instrEnd {P : StepResult → Prop} {cs : CommittedState} {fuel : Nat} {R : Array BitString} {mll : Option Nat}
    {x : Except Excno Unit × VmState}
    (hP : ∀ r : StepResult, r.state.cstate = cs → Calm r → P r) (h : Fine P cs fuel R mll x) : Once P fuel R mll (VmState.instrEnd x) := by
  obtain ⟨res, s⟩ := x
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  cases res with
  | ok u =>
    simp only [VmState.instrEnd]
    split
    · exact once_finishJump hP h1 h2 h3
    · exact once_continue h2 h3 h4
  | error e =>
    simp only [VmState.instrEnd]
    split
    · exact once_outOfGas hP h1 h2 h3
    · exact once_raise hP h1 h2 h3 h4.1 h4.2

private theorem once_retEnd {P : StepResult → Prop} {cs : CommittedState} {fuel : Nat} {R : Array BitString} {mll : Option Nat}
    {x : Except Excno Unit × VmState}
    (hP : ∀ r : StepResult, r.state.cstate = cs → Calm r → P r) (h : Fine P cs fuel R mll x) : Once P fuel R mll (VmState.retEnd x) := by
  obtain ⟨res, s⟩ := x
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  cases res with
  | ok u =>
    simp only [VmState.retEnd]
    split
    · exact once_finishJump hP h1 h2 h3
    · exact once_continue h2 h3 h4
  | error e =>
    simp only [VmState.retEnd]
    exact once_raise hP h1 h2 h3 h4.1 h4.2

private theorem whole_of_once {P : StepResult → Prop} {fuel : Nat} {R : Array BitString} {mll : Option Nat}
    {r : StepResult} (h : Once P fuel R mll r) : Whole P fuel (r.mapState clearLibs) := by
  obtain ⟨-, -, ⟨s, rfl, hs⟩ | ⟨ec, s, rfl, hs⟩ | hd⟩ := h
  · exact Or.inl ⟨clearLibs s, rfl, rfl, rfl, hs⟩
  · exact Or.inr (Or.inl ⟨ec, clearLibs s, rfl, hs⟩)
  · exact Or.inr (Or.inr hd)

private theorem whole_stepRefusing {st : VmState} {P : StepResult → Prop} {fuel : Nat}
    (hex : ∀ R, Once P fuel R st.maxLibraryLoads
      (VmState.stepOnceWith execInstr { st with librariesRefused := R, librariesMissed := #[] })) :
    ∀ (k : Nat) (R : Array BitString), Whole P fuel (st.stepRefusingWith execInstr R k) := by
  intro k
  induction k with
  | zero => intro R; exact whole_of_once (hex R)
  | succ k ih =>
    intro R
    unfold VmState.stepRefusingWith
    simp only
    split
    · exact whole_of_once (hex R)
    · exact ih _

/-- A run by what its first step gives, whatever libraries the step refuses. -/
private theorem runWith_once {cs : CommittedState} {st : VmState} (hcom : st.cstate = cs)
    (hr : st.librariesRefused = #[]) (hm : st.librariesMissed = #[]) {P : StepResult → Prop}
    (hP : Ends P cs st) {fuel : Nat}
    (hex : ∀ R, Once P fuel R st.maxLibraryLoads
      (VmState.stepOnceWith execInstr { st with librariesRefused := R, librariesMissed := #[] })) :
    P (VmState.runWith execInstr fuel st) := by
  have hstep : Whole P fuel (st.stepWith execInstr) := by
    unfold VmState.stepWith
    split
    · rename_i hn
      have hn' : st.maxLibraryLoads = none := by simpa using hn
      have e : { st with librariesRefused := #[], librariesMissed := #[] } = st := by
        obtain ⟨⟩ := st; simp only at hr hm; subst hr hm; rfl
      have h1 := hex #[]
      rw [e] at h1
      have e1 : (st.stepOnceWith execInstr).mapState clearLibs = st.stepOnceWith execInstr := by
        apply StepResult.mapState_self
        obtain ⟨hR, hM, -⟩ := h1
        have hM := hM hn'
        generalize (st.stepOnceWith execInstr).state = S at hR hM
        obtain ⟨⟩ := S
        simp only at hR hM
        rw [hR, hM]
      have h2 := whole_of_once h1
      rwa [e1] at h2
    · exact whole_stepRefusing hex _ _
  cases fuel with
  | zero => exact hP.here
  | succ n =>
    rw [VmState.runWith_succ']
    rcases hstep with ⟨s, he, h1, h2, hs⟩ | ⟨ec, s, he, hs⟩ | hd
    · rw [he, VmState.runCont_continue]
      have := hs s.gas s.loadedCells s.loadedLibraries s.chksgnCounter n (Nat.lt_succ_self n)
      have e : onward s s.gas s.loadedCells s.loadedLibraries s.chksgnCounter = s := by
        obtain ⟨⟩ := s; simp only at h1 h2; subst h1 h2; rfl
      rwa [e] at this
    · rw [he, VmState.runCont_halt]
      exact hs
    · exact hd n

/-! ## Entering a continuation with saved registers -/

/-- The registers after a continuation with the saved registers `cregs` is entered: those saved, else
the ones before. -/
def regsWith (r : Regs) (cregs : OrdCregs) : Regs :=
  { c0 := cregs.c0.getD r.c0, c1 := cregs.c1.getD r.c1, c2 := cregs.c2.getD r.c2, c3 := cregs.c3.getD r.c3,
    c4 := cregs.c4.getD r.c4, c5 := cregs.c5.getD r.c5, c7 := cregs.c7.getD r.c7 }

private theorem apply_eq (st : VmState) (cregs : OrdCregs) :
    st.applyCregsCdata cregs OrdCdata.empty = { st with regs := regsWith st.regs cregs } := by
  rw [VmState.applyCregsCdata_emptyCdata]
  obtain ⟨c0, c1, c2, c3, c4, c5, c7⟩ := cregs
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> cases c7 <;> rfl

/-- The state `st` with the continuation `code` entered: its saved registers `cregs` set. -/
def entered (st : VmState) (code : Slice) (cregs : OrdCregs) : VmState :=
  { st with cc := .plain code, regs := regsWith st.regs cregs }

private theorem stepOnce_entered {st : VmState} {code : Slice} {cregs : OrdCregs}
    (hcc : st.cc = .ordinary code (.quit 0) cregs OrdCdata.empty) (hchain : st.chainJumps < freeNestedContJump) :
    st.stepOnceWith execInstr = (entered st code cregs).stepOnceWith execInstr := by
  rw [VmState.stepOnceWith_ordinary' execInstr st code (.quit 0) cregs hcc,
    VmState.stepOnceWith_ordinary' execInstr (entered st code cregs) code (.quit 0) OrdCregs.empty rfl,
    VmState.applyCregsCdata_empty]
  have h1 : (st.applyCregsCdata cregs OrdCdata.empty).chainJumps < freeNestedContJump := by rw [apply_eq]; exact hchain
  have h2 : (entered st code cregs).chainJumps < freeNestedContJump := hchain
  rw [VmState.jumpRanOut_of_lt _ h1, VmState.jumpRanOut_of_lt _ h2, if_neg (by decide), if_neg (by decide)]
  rw [VmState.enter_empty _ _ h2]
  unfold VmState.enter
  rw [VmState.countJump_of_lt _ h1, apply_eq]
  rfl

private theorem stepWith_entered {st : VmState} {code : Slice} {cregs : OrdCregs}
    (hcc : st.cc = .ordinary code (.quit 0) cregs OrdCdata.empty) (hchain : st.chainJumps < freeNestedContJump) :
    st.stepWith execInstr = (entered st code cregs).stepWith execInstr := by
  have hR : ∀ R M : Array BitString,
      VmState.stepOnceWith execInstr { st with librariesRefused := R, librariesMissed := M } =
        VmState.stepOnceWith execInstr { entered st code cregs with librariesRefused := R, librariesMissed := M } :=
    fun R M => stepOnce_entered (st := { st with librariesRefused := R, librariesMissed := M }) hcc hchain
  have hS : ∀ (k : Nat) (R : Array BitString),
      st.stepRefusingWith execInstr R k = (entered st code cregs).stepRefusingWith execInstr R k := by
    intro k
    induction k with
    | zero => intro R; unfold VmState.stepRefusingWith; rw [hR]
    | succ k ih => intro R; unfold VmState.stepRefusingWith; simp only [hR, ih]
  unfold VmState.stepWith
  rw [stepOnce_entered hcc hchain, hS]
  rfl

/-- **A run about to enter a continuation with saved registers** (the return from an `IF`, a call): that
of the state with the registers set. -/
theorem runWith_entered {cs : CommittedState} {st : VmState} {code : Slice} {cregs : OrdCregs}
    (hcc : st.cc = .ordinary code (.quit 0) cregs OrdCdata.empty) (hchain : st.chainJumps < freeNestedContJump)
    (hcom : st.cstate = cs) {P : StepResult → Prop} (hP : Ends P cs st) {fuel : Nat}
    (h : P (VmState.runWith execInstr fuel (entered st code cregs))) : P (VmState.runWith execInstr fuel st) := by
  cases fuel with
  | zero => exact hP.here
  | succ n =>
    rw [VmState.runWith_succ', stepWith_entered hcc hchain, ← VmState.runWith_succ']
    exact h

/-- The hypotheses of `runWith_fine` on the state about to run `i` (decoded from `code`, the code after
it `rest`), but for the outcome. -/
structure AtFine (cs : CommittedState) (i : Instr) (st : VmState) (code rest : Slice) : Prop where
  cc : st.cc = .plain code
  cp : st.cp = 0
  bits : code.bitsRemaining ≠ 0
  ver : cp0RequiredVersion code.opcode24 ≤ st.globalVersion
  dec : ∃ n, decodeCp0WithBits code = .ok (i, n, rest)
  chain : st.chainJumps < freeNestedContJump
  com : st.cstate = cs

/-- **A step by the outcome of its instruction**: if every result that commits nothing satisfies `P` and
the outcome of the instruction `i` that the run in `st` is about to execute is fine for `P` (from
`st` with any gas and libraries refused in the step), `P` holds of the run. -/
theorem runWith_fine {i : Instr} {cs : CommittedState} {st : VmState} {code rest : Slice} (h : AtFine cs i st code rest)
    (hr : st.librariesRefused = #[]) (hm : st.librariesMissed = #[]) {P : StepResult → Prop}
    (hP : Ends P cs st) {fuel : Nat}
    (hex : ∀ g R, Fine P cs fuel R st.maxLibraryLoads (ExceptT.run (execInstr i) (before st rest g R))) :
    P (VmState.runWith execInstr fuel st) := by
  obtain ⟨hcc, hcp, hbits, hver, ⟨n, hdec⟩, hchain, hcom⟩ := h
  refine runWith_once hcom hr hm hP (fun R => ?_)
  rw [VmState.stepOnceWith_instr' execInstr { st with librariesRefused := R, librariesMissed := #[] } code rest (.quit 0) OrdCregs.empty i n _ _ hcc hcp rfl hbits rfl
    hver hdec]
  rw [VmState.applyCregsCdata_empty,
    VmState.countJump_of_lt { st with librariesRefused := R, librariesMissed := #[] } hchain,
    VmState.enter_empty { st with librariesRefused := R, librariesMissed := #[] } _ hchain, VmState.instrStep_eq]
  split
  · exact once_outOfGas hP.dead hcom rfl fun _ => rfl
  · split
    · exact once_outOfGas hP.dead hcom rfl fun _ => rfl
    · exact once_instrEnd hP.dead (hex _ R)

/-- **The implicit `RET` at the end of a cell** (`code` empty): by the outcome of `VM.ret`. -/
theorem runWith_implicitRet {cs : CommittedState} {st : VmState} {code : Slice} (hcc : st.cc = .plain code)
    (hbits : code.bitsRemaining = 0) (hrefs : code.refsRemaining = 0) (hchain : st.chainJumps < freeNestedContJump)
    (hcom : st.cstate = cs) (hr : st.librariesRefused = #[]) (hm : st.librariesMissed = #[])
    {P : StepResult → Prop} (hP : Ends P cs st) {fuel : Nat}
    (hex : ∀ g R, Fine P cs fuel R st.maxLibraryLoads (ExceptT.run VM.ret (before st code g R))) :
    P (VmState.runWith execInstr fuel st) := by
  refine runWith_once hcom hr hm hP (fun R => ?_)
  rw [VmState.stepOnceWith_implicitRet' execInstr { st with librariesRefused := R, librariesMissed := #[] } code (.quit 0) OrdCregs.empty hcc hbits hrefs]
  rw [VmState.applyCregsCdata_empty,
    VmState.countJump_of_lt { st with librariesRefused := R, librariesMissed := #[] } hchain,
    VmState.enter_empty { st with librariesRefused := R, librariesMissed := #[] } _ hchain, VmState.retStep_eq]
  split
  · exact once_outOfGas hP.dead hcom rfl fun _ => rfl
  · split
    · exact once_outOfGas hP.dead hcom rfl fun _ => rfl
    · exact once_retEnd hP.dead (hex _ R)

private theorem load_cstate (s : VmState) (c : Cell) : (s.registerCellLoad c).cstate = s.cstate := by
  rw [VmState.registerCellLoad_eq]
private theorem load_refused (s : VmState) (c : Cell) : (s.registerCellLoad c).librariesRefused = s.librariesRefused := by
  rw [VmState.registerCellLoad_eq]
private theorem load_missed (s : VmState) (c : Cell) : (s.registerCellLoad c).librariesMissed = s.librariesMissed := by
  rw [VmState.registerCellLoad_eq]

private theorem jmpRefStep_ordinary (s : VmState) (code : Slice) (c : Cell)
    (hpos : code.refPos < code.cell.refs.size) (hc : code.cell.refs[code.refPos]! = c) (hs : c.special = false) :
    s.jmpRefStep code =
      if decide (s.gas.remaining < 0) then s.outOfGasHalt
      else if (s.registerCellLoad c).gasExhaustedNow then (s.registerCellLoad c).outOfGasHalt
      else if decide ((s.registerCellLoad c).gas.remaining < 0) then (s.registerCellLoad c).outOfGasHalt
      else .continue { s.registerCellLoad c with cc := .plain (Slice.ofCell c) } := by
  have hl : s.libraryLoads c = #[] := VM.libraryLoads_ordinary s c hs
  have hv : ∀ libs gv r, (libraryResolveLoads libs gv c r).2 = .ok c := by
    intro libs gv r
    unfold libraryResolveLoads libraryChainBound libraryResolveLoadsAux
    simp [hs]
  unfold VmState.jmpRefStep
  rw [if_pos hpos]
  simp only [hc, hl, VmState.registerCellLoads]
  by_cases h1 : decide (s.gas.remaining < 0) = true
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : (s.registerCellLoad c).gasExhaustedNow = true
    · simp only [h2, if_true]
    · simp only [h2, Bool.false_eq_true, if_false, hv]

/-- **The implicit `JMPREF` to the first reference `c` of the code left**, an ordinary cell: the run
goes on in it. -/
theorem runWith_implicitJmpRef {cs : CommittedState} {st : VmState} {code : Slice} {c : Cell} (hcc : st.cc = .plain code)
    (hbits : code.bitsRemaining = 0) (hrefs : code.refsRemaining ≠ 0) (hpos : code.refPos < code.cell.refs.size)
    (hc : code.cell.refs[code.refPos]! = c) (hs : c.special = false) (hchain : st.chainJumps < freeNestedContJump)
    (hcom : st.cstate = cs) (hr : st.librariesRefused = #[]) (hm : st.librariesMissed = #[])
    {P : StepResult → Prop} (hP : Ends P cs st) {fuel : Nat}
    (h : ∀ g lc ll ck n, n < fuel →
      P (VmState.runWith execInstr n (onward (before st (Slice.ofCell c) g #[]) g lc ll ck))) :
    P (VmState.runWith execInstr fuel st) := by
  refine runWith_once hcom hr hm hP (fun R => ?_)
  rw [VmState.stepOnceWith_implicitJmpRef' execInstr { st with librariesRefused := R, librariesMissed := #[] } code (.quit 0) OrdCregs.empty _ hcc hbits rfl hrefs]
  rw [VmState.applyCregsCdata_empty,
    VmState.countJump_of_lt { st with librariesRefused := R, librariesMissed := #[] } hchain,
    VmState.enter_empty { st with librariesRefused := R, librariesMissed := #[] } _ hchain]
  split
  · exact once_outOfGas hP.dead hcom rfl fun _ => rfl
  · rw [jmpRefStep_ordinary _ code c hpos hc hs]
    split
    · exact once_outOfGas hP.dead hcom rfl fun _ => rfl
    · split
      · exact once_outOfGas hP.dead ((load_cstate _ _).symm ▸ hcom) (load_refused _ _) fun _ => load_missed _ _
      · split
        · exact once_outOfGas hP.dead ((load_cstate _ _).symm ▸ hcom) (load_refused _ _) fun _ => load_missed _ _
        · refine once_continue (load_refused _ _) (fun _ => load_missed _ _) ?_
          intro g lc ll ck n hn
          rw [VmState.registerCellLoad_eq]
          exact h g lc ll ck n hn

private theorem once_jmpRef {cs : CommittedState} {P : StepResult → Prop} (hP : ∀ r : StepResult, r.state.cstate = cs → Calm r → P r)
    {fuel : Nat} {R : Array BitString} {mll : Option Nat} {s : VmState} {code : Slice} {c : Cell} (hcom : s.cstate = cs)
    (hr : s.librariesRefused = R) (hm : s.librariesMissed = #[]) (hmll : s.maxLibraryLoads = mll) (hc2 : s.regs.c2 = .excQuit)
    (hpos : code.refPos < code.cell.refs.size) (hc : code.cell.refs[code.refPos]! = c)
    (h : ∀ root, (libraryResolveLoads s.libraries s.globalVersion c R).2 = .ok root → ∀ g lc ll ck n, n < fuel →
      P (VmState.runWith execInstr n (onward { s with cc := .plain (Slice.ofCell root) } g lc ll ck))) :
    Once P fuel R mll (s.jmpRefStep code) := by
  unfold VmState.jmpRefStep
  by_cases h0 : decide (s.gas.remaining < 0) = true
  · rw [if_pos h0]; exact once_outOfGas hP hcom hr fun _ => hm
  rw [if_neg h0, if_pos hpos, hc]
  dsimp only
  obtain ⟨hf, hfm⟩ := LoadFrame.registerCellLoads s (.cell c :: (s.libraryLoads c).toList)
  generalize s.registerCellLoads (.cell c :: (s.libraryLoads c).toList) = A at hf hfm
  obtain ⟨st1, ex⟩ := A
  dsimp only at hf hfm ⊢
  have h1 : st1.cstate = cs := by rw [hf]; exact hcom
  have h2 : st1.librariesRefused = R := by rw [hf]; exact hr
  have h3 : mll = none → st1.librariesMissed = #[] := fun hn => (hfm (hmll.trans hn)).trans hm
  have h4 : st1.regs.c2 = .excQuit := by rw [hf]; exact hc2
  have h5 : st1.libraries = s.libraries := by rw [hf]
  have h6 : st1.globalVersion = s.globalVersion := by rw [hf]
  split
  · exact once_outOfGas hP h1 h2 h3
  · have hres : (libraryResolveLoads st1.libraries st1.globalVersion c st1.librariesRefused).2 =
        (libraryResolveLoads s.libraries s.globalVersion c R).2 := by rw [h5, h6, h2]
    rw [hres]
    split
    · rename_i root hroot
      split
      · exact once_outOfGas hP h1 h2 h3
      · refine once_continue h2 h3 fun g lc ll ck n hn => ?_
        have e : onward { st1 with cc := .ordinary (Slice.ofCell root) (.quit 0) OrdCregs.empty OrdCdata.empty } g lc ll ck =
            onward { s with cc := .plain (Slice.ofCell root) } g lc ll ck := by
          rw [hf]; rfl
        rw [e]
        exact h root hroot g lc ll ck n hn
    · rename_i e he
      rw [libraryResolveLoadsAux_error _ _ _ _ _ _ _ he]
      exact once_raise hP h1 h2 h3 (by decide) h4

/-- **The implicit `JMPREF` to any cell `c`**, a library cell too: the run goes on in what `c` loads as
(`libraryResolveLoads`: the root of its library, whatever libraries `R` the step refuses), or it ends with an exception
(gas, a library that is missing) that commits nothing. -/
theorem runWith_implicitJmpRef_any {cs : CommittedState} {st : VmState} {code : Slice} {c : Cell} (hcc : st.cc = .plain code)
    (hbits : code.bitsRemaining = 0) (hrefs : code.refsRemaining ≠ 0) (hpos : code.refPos < code.cell.refs.size)
    (hc : code.cell.refs[code.refPos]! = c) (hchain : st.chainJumps < freeNestedContJump) (hc2 : st.regs.c2 = .excQuit)
    (hcom : st.cstate = cs) (hr : st.librariesRefused = #[]) (hm : st.librariesMissed = #[])
    {P : StepResult → Prop} (hP : Ends P cs st) {fuel : Nat}
    (h : ∀ R root, (libraryResolveLoads st.libraries st.globalVersion c R).2 = .ok root → ∀ g lc ll ck n, n < fuel →
      P (VmState.runWith execInstr n (onward (before st (Slice.ofCell root) g #[]) g lc ll ck))) :
    P (VmState.runWith execInstr fuel st) := by
  refine runWith_once hcom hr hm hP (fun R => ?_)
  rw [VmState.stepOnceWith_implicitJmpRef' execInstr { st with librariesRefused := R, librariesMissed := #[] } code (.quit 0) OrdCregs.empty _ hcc hbits rfl hrefs]
  rw [VmState.applyCregsCdata_empty,
    VmState.countJump_of_lt { st with librariesRefused := R, librariesMissed := #[] } hchain,
    VmState.enter_empty { st with librariesRefused := R, librariesMissed := #[] } _ hchain]
  split
  · exact once_outOfGas hP.dead hcom rfl fun _ => rfl
  · refine once_jmpRef hP.dead hcom rfl rfl rfl hc2 hpos hc fun root hroot g lc ll ck n hn => ?_
    exact h R root hroot g lc ll ck n hn

private theorem stepOnce_quit (s : VmState) {n : Int} (h : s.cc = .quit n) (hc : s.chainJumps < freeNestedContJump) :
    s.stepOnceWith execInstr = .halt (~~~ n) { s with chainJumps := s.chainJumps + 1 } := by
  generalize hT : StepResult.halt (~~~ n) { s with chainJumps := s.chainJumps + 1 } = T
  unfold VmState.stepOnceWith
  rw [h]
  simp only
  rw [VmState.jumpRanOut_of_lt s hc, VmState.countJump_of_lt s hc, ← hT]
  rfl

private theorem stepOnce_excQuit (st : VmState) {s : Stack} {e : Int} (h : st.cc = .excQuit)
    (hs : st.stack = s.push (.int (.num e))) (he : 0 ≤ e ∧ e ≤ 65535) (hc : st.chainJumps < freeNestedContJump) :
    st.stepOnceWith execInstr = .halt (~~~ e) { st with stack := s, chainJumps := st.chainJumps + 1 } := by
  have hpop : ExceptT.run VM.popInt st = (.ok (.num e), { st with stack := s }) := by
    vm_simp [hs]
  have hne : ¬(e < 0 ∨ e > 65535) := by omega
  generalize hT : StepResult.halt (~~~ e) { st with stack := s, chainJumps := st.chainJumps + 1 } = T
  unfold VmState.stepOnceWith
  rw [h]
  simp only [VM.run_bind, hpop, VM.bindRes_ok, if_neg hne, VM.run_pure]
  have h1 : ({ st with stack := s } : VmState).chainJumps < freeNestedContJump := hc
  rw [VmState.jumpRanOut_of_lt _ h1, VmState.countJump_of_lt _ h1, ← hT]
  rfl

/-- **An opcode of a later global version** than the run's: the invalid opcode, an exception. -/
theorem runWith_oldVersion {cs : CommittedState} {st : VmState} {code : Slice} {k : Nat} (hcc : st.cc = .plain code)
    (hcp : st.cp = 0) (hbits : code.bitsRemaining ≠ 0) (hver : cp0RequiredVersion code.opcode24 = k)
    (hk : ¬k ≤ st.globalVersion) (hchain : st.chainJumps < freeNestedContJump) (hcom : st.cstate = cs)
    (hr : st.librariesRefused = #[]) (hm : st.librariesMissed = #[]) (hc2 : st.regs.c2 = .excQuit)
    {P : StepResult → Prop} (hP : Ends P cs st) {fuel : Nat} :
    P (VmState.runWith execInstr fuel st) := by
  refine runWith_once hcom hr hm hP (fun R => ?_)
  rw [VmState.stepOnceWith_instrOld' execInstr { st with librariesRefused := R, librariesMissed := #[] } code (.quit 0) OrdCregs.empty _ k hcc hcp rfl hbits
    hver hk]
  rw [VmState.applyCregsCdata_empty,
    VmState.countJump_of_lt { st with librariesRefused := R, librariesMissed := #[] } hchain,
    VmState.enter_empty { st with librariesRefused := R, librariesMissed := #[] } _ hchain]
  split
  · exact once_outOfGas hP.dead hcom rfl fun _ => rfl
  · split
    · exact once_outOfGas hP.dead hcom rfl fun _ => rfl
    · exact once_raise hP.dead hcom rfl (fun _ => rfl) (by decide) hc2

/-- **`COMMIT`**: `c4` and `c5` committed, the run goes on with any gas; or cell_ov, as an exception. The
results that commit nothing more satisfy `P` whether they keep what was committed before (`hP`) or
the state `COMMIT` commits (`hP'`). -/
theorem runWith_commit {cs : CommittedState} {st : VmState} {code rest : Slice}
    (h : AtFine cs (.tonEnvOp .commit) st code rest) (hr : st.librariesRefused = #[]) (hm : st.librariesMissed = #[])
    (hc2 : st.regs.c2 = .excQuit) {P : StepResult → Prop} (hP : Ends P cs st)
    (hP' : ∀ r : StepResult, r.state.cstate = { c4 := st.regs.c4, c5 := st.regs.c5, committed := true } → Calm r → P r)
    {fuel : Nat}
    (hok : ∀ g lc ll ck n, n < fuel → P (VmState.runWith execInstr n (onward { before st rest g #[] with
      cstate := { c4 := st.regs.c4, c5 := st.regs.c5, committed := true } } g lc ll ck))) :
    P (VmState.runWith execInstr fuel st) := by
  obtain ⟨hcc, hcp, hbits, hver, ⟨n, hdec⟩, hchain, hcom⟩ := h
  refine runWith_once hcom hr hm hP (fun R => ?_)
  rw [VmState.stepOnceWith_instr' execInstr { st with librariesRefused := R, librariesMissed := #[] } code rest (.quit 0) OrdCregs.empty _ n _ _ hcc hcp rfl hbits rfl
    hver hdec]
  rw [VmState.applyCregsCdata_empty,
    VmState.countJump_of_lt { st with librariesRefused := R, librariesMissed := #[] } hchain,
    VmState.enter_empty { st with librariesRefused := R, librariesMissed := #[] } _ hchain, VmState.instrStep_eq]
  split
  · exact once_outOfGas hP.dead hcom rfl fun _ => rfl
  · split
    · exact once_outOfGas hP.dead hcom rfl fun _ => rfl
    · rw [Spec.commit]
      unfold VmState.tryCommit
      split
      · simp only [if_true, VmState.instrEnd]
        split
        · exact once_finishJump hP' rfl rfl fun _ => rfl
        · exact once_continue rfl (fun _ => rfl) hok
      · simp only [Bool.false_eq_true, if_false, VmState.instrEnd]
        exact once_raise hP.dead hcom rfl (fun _ => rfl) (by decide) hc2

/-- **The run halts at `quit n`** with the exit code `~n`. -/
theorem runWith_quit {cs : CommittedState} {st : VmState} {n : Int} (hcc : st.cc = .quit n) (hchain : st.chainJumps < freeNestedContJump)
    (hcom : st.cstate = cs) (hr : st.librariesRefused = #[]) (hm : st.librariesMissed = #[])
    {P : StepResult → Prop} (hP : Ends P cs st) {fuel : Nat}
    (h : P (VmState.haltResult (~~~ n) { st with chainJumps := st.chainJumps + 1 })) :
    P (VmState.runWith execInstr fuel st) := by
  refine runWith_once hcom hr hm hP (fun R => ?_)
  rw [stepOnce_quit { st with librariesRefused := R, librariesMissed := #[] } hcc hchain]
  refine ⟨rfl, fun _ => rfl, Or.inr (Or.inl ⟨_, _, rfl, ?_⟩)⟩
  have e2 : clearLibs { st with librariesRefused := R, librariesMissed := #[], chainJumps := st.chainJumps + 1 } =
      { st with chainJumps := st.chainJumps + 1 } := by
    obtain ⟨⟩ := st; simp only at hr hm; subst hr hm; rfl
  rw [e2]
  exact h

/-- **The run halts in the exception handler `excQuit`** with the exit code `~e` for the number `e` on
the stack (`THROW 0`, `THROW 1`: a normal exit, as C++ `ExcQuitCont::jump` returns `~n`). -/
theorem runWith_excQuit {cs : CommittedState} {st : VmState} {s : Stack} {e : Int} (hcc : st.cc = .excQuit)
    (hs : st.stack = s.push (.int (.num e))) (he : 0 ≤ e ∧ e ≤ 65535) (hchain : st.chainJumps < freeNestedContJump)
    (hcom : st.cstate = cs) (hr : st.librariesRefused = #[]) (hm : st.librariesMissed = #[])
    {P : StepResult → Prop} (hP : Ends P cs st) {fuel : Nat}
    (h : P (VmState.haltResult (~~~ e) { st with stack := s, chainJumps := st.chainJumps + 1 })) :
    P (VmState.runWith execInstr fuel st) := by
  refine runWith_once hcom hr hm hP (fun R => ?_)
  rw [stepOnce_excQuit { st with librariesRefused := R, librariesMissed := #[] } hcc hs he hchain]
  refine ⟨rfl, fun _ => rfl, Or.inr (Or.inl ⟨_, _, rfl, ?_⟩)⟩
  have e2 : clearLibs { st with stack := s, librariesRefused := R, librariesMissed := #[],
                                chainJumps := st.chainJumps + 1 } =
      { st with stack := s, chainJumps := st.chainJumps + 1 } := by
    obtain ⟨⟩ := st; simp only at hr hm; subst hr hm; rfl
  rw [e2]
  exact h

/-! ## The continuations of a loop

A step at the end of a loop's condition or body (C++ `WhileCont::jump`, `UntilCont::jump`, ...): no instruction
runs, the run goes on in the body, in the condition or after the loop. The next body or condition has no `c0` of
its own (`hasC0`), as the code of a `PUSHCONT` has none. -/

/-- A step that only jumps: to `x` what `VmState.jumped` gives. -/
private theorem runWith_jumped {cs : CommittedState} {st : VmState} (hcom : st.cstate = cs)
    (hr : st.librariesRefused = #[]) (hm : st.librariesMissed = #[]) {P : StepResult → Prop}
    (hP : Ends P cs st) {fuel : Nat} (t : Array BitString → VmState)
    (hstep : ∀ R, VmState.stepOnceWith execInstr { st with librariesRefused := R, librariesMissed := #[] } = (t R).jumped)
    (hchain : ∀ R, (t R).chainJumps < freeNestedContJump)
    (hex : ∀ R, Fine P cs fuel R st.maxLibraryLoads (.ok (), { t R with chainJumps := (t R).chainJumps + 1 })) :
    P (VmState.runWith execInstr fuel st) := by
  refine runWith_once hcom hr hm hP (fun R => ?_)
  rw [hstep, VmState.jumped, VmState.jumpRanOut_of_lt _ (hchain R), if_neg (by decide), VmState.countJump_of_lt _ (hchain R)]
  obtain ⟨h1, h2, h3, h4⟩ := hex R
  exact once_continue h2 h3 h4

/-- The state `st` with the stack `s`, the register `c0` and the continuation `cc`, the libraries `R` refused. -/
def loopTo (st : VmState) (s : Stack) (c0 cc : Continuation) (R : Array BitString) : VmState :=
  { st with stack := s, regs := { st.regs with c0 := c0 }, cc := cc, librariesRefused := R, librariesMissed := #[] }

/-- The state after a jump of a loop from `st`. -/
def looped (st : VmState) (s : Stack) (c0 cc : Continuation) (R : Array BitString) : VmState :=
  { loopTo st s c0 cc R with chainJumps := st.chainJumps + 1 }

private theorem popBool_num (st : VmState) (s : Stack) (n : Int) (hs : st.stack = s.push (.int (.num n))) :
    VM.popBool.run st = (.ok (n != 0), { st with stack := s }) := by
  unfold VM.popBool
  vm_simp [hs, VM.popInt, IntVal.toBool?]
  rfl

private theorem step_whileCond {st : VmState} {cond body after : Continuation} {s : Stack} {n : Int}
    (hcc : st.cc = .whileCond cond body after) (hs : st.stack = s.push (.int (.num n))) (hb : body.hasC0 = false) :
    st.stepOnceWith execInstr = if n = 0 then VmState.jumped { st with stack := s, cc := after } else
      VmState.jumped { st with stack := s, regs := { st.regs with c0 := .whileBody cond body after }, cc := body } := by
  unfold VmState.stepOnceWith
  rw [hcc]
  dsimp only
  rw [popBool_num st s n hs]
  by_cases hn : n = 0
  · simp only [hn, bne_self_eq_false, if_true]
  · have h : (n != 0) = true := by simpa using hn
    simp only [h, hn, hb, Bool.false_eq_true, if_false]

private theorem step_untilBody {st : VmState} {body after : Continuation} {s : Stack} {n : Int}
    (hcc : st.cc = .untilBody body after) (hs : st.stack = s.push (.int (.num n))) (hb : body.hasC0 = false) :
    st.stepOnceWith execInstr = if n = 0 then
      VmState.jumped { st with stack := s, regs := { st.regs with c0 := .untilBody body after }, cc := body }
      else VmState.jumped { st with stack := s, cc := after } := by
  unfold VmState.stepOnceWith
  rw [hcc]
  dsimp only
  rw [popBool_num st s n hs]
  by_cases hn : n = 0
  · simp only [hn, bne_self_eq_false, if_true, hb, Bool.false_eq_true, if_false]
  · have h : (n != 0) = true := by simpa using hn
    simp only [h, hn, if_false]

private theorem step_whileBody {st : VmState} {cond body after : Continuation}
    (hcc : st.cc = .whileBody cond body after) (hb : cond.hasC0 = false) :
    st.stepOnceWith execInstr = VmState.jumped { st with regs := { st.regs with c0 := .whileCond cond body after }, cc := cond } := by
  unfold VmState.stepOnceWith
  rw [hcc]
  simp only [hb, Bool.false_eq_true, if_false]

private theorem step_againBody {st : VmState} {body : Continuation} (hcc : st.cc = .againBody body) (hb : body.hasC0 = false) :
    st.stepOnceWith execInstr = VmState.jumped { st with regs := { st.regs with c0 := .againBody body }, cc := body } := by
  unfold VmState.stepOnceWith
  rw [hcc]
  simp only [hb, Bool.false_eq_true, if_false]

private theorem step_repeatBody {st : VmState} {body after : Continuation} {count : Nat}
    (hcc : st.cc = .repeatBody body after count) (hb : body.hasC0 = false) :
    st.stepOnceWith execInstr = if count = 0 then VmState.jumped { st with cc := after } else
      VmState.jumped { st with regs := { st.regs with c0 := .repeatBody body after (count - 1) }, cc := body } := by
  unfold VmState.stepOnceWith
  rw [hcc]
  simp only [hb, Bool.false_eq_true, if_false]

variable {cs : CommittedState} {st : VmState} {P : StepResult → Prop} {fuel : Nat}

/-- **The end of the condition of a `WHILE`**, its number `n` on the stack. -/
theorem runWith_whileCond {cond body after : Continuation} {s : Stack} {n : Int}
    (hcc : st.cc = .whileCond cond body after) (hs : st.stack = s.push (.int (.num n))) (hb : body.hasC0 = false)
    (hchain : st.chainJumps < freeNestedContJump) (hcom : st.cstate = cs) (hr : st.librariesRefused = #[])
    (hm : st.librariesMissed = #[]) (hP : Ends P cs st)
    (hex : ∀ R, Fine P cs fuel R st.maxLibraryLoads
      (if n = 0 then (.ok (), looped st s st.regs.c0 after R) else (.ok (), looped st s (.whileBody cond body after) body R))) :
    P (VmState.runWith execInstr fuel st) := by
  have hstep := fun R => step_whileCond (st := { st with librariesRefused := R, librariesMissed := #[] }) hcc hs hb
  by_cases hn : n = 0
  · simp only [if_pos hn] at hex hstep
    exact runWith_jumped hcom hr hm hP (fun R => loopTo st s st.regs.c0 after R) hstep (fun _ => hchain) hex
  · simp only [if_neg hn] at hex hstep
    exact runWith_jumped hcom hr hm hP (fun R => loopTo st s (.whileBody cond body after) body R) hstep (fun _ => hchain) hex

/-- **The end of the body of a `WHILE`**: the condition again. -/
theorem runWith_whileBody {cond body after : Continuation} (hcc : st.cc = .whileBody cond body after) (hb : cond.hasC0 = false)
    (hchain : st.chainJumps < freeNestedContJump) (hcom : st.cstate = cs) (hr : st.librariesRefused = #[])
    (hm : st.librariesMissed = #[]) (hP : Ends P cs st)
    (hex : ∀ R, Fine P cs fuel R st.maxLibraryLoads (.ok (), looped st st.stack (.whileCond cond body after) cond R)) :
    P (VmState.runWith execInstr fuel st) :=
  runWith_jumped hcom hr hm hP (fun R => loopTo st st.stack (.whileCond cond body after) cond R)
    (fun R => step_whileBody (st := { st with librariesRefused := R, librariesMissed := #[] }) hcc hb) (fun _ => hchain) hex

/-- **The end of the body of an `UNTIL`**, its number `n` on the stack. -/
theorem runWith_untilBody {body after : Continuation} {s : Stack} {n : Int}
    (hcc : st.cc = .untilBody body after) (hs : st.stack = s.push (.int (.num n))) (hb : body.hasC0 = false)
    (hchain : st.chainJumps < freeNestedContJump) (hcom : st.cstate = cs) (hr : st.librariesRefused = #[])
    (hm : st.librariesMissed = #[]) (hP : Ends P cs st)
    (hex : ∀ R, Fine P cs fuel R st.maxLibraryLoads
      (if n = 0 then (.ok (), looped st s (.untilBody body after) body R) else (.ok (), looped st s st.regs.c0 after R))) :
    P (VmState.runWith execInstr fuel st) := by
  have hstep := fun R => step_untilBody (st := { st with librariesRefused := R, librariesMissed := #[] }) hcc hs hb
  by_cases hn : n = 0
  · simp only [if_pos hn] at hex hstep
    exact runWith_jumped hcom hr hm hP (fun R => loopTo st s (.untilBody body after) body R) hstep (fun _ => hchain) hex
  · simp only [if_neg hn] at hex hstep
    exact runWith_jumped hcom hr hm hP (fun R => loopTo st s st.regs.c0 after R) hstep (fun _ => hchain) hex

/-- **The end of the body of an `AGAIN`**: the body again. -/
theorem runWith_againBody {body : Continuation} (hcc : st.cc = .againBody body) (hb : body.hasC0 = false)
    (hchain : st.chainJumps < freeNestedContJump) (hcom : st.cstate = cs) (hr : st.librariesRefused = #[])
    (hm : st.librariesMissed = #[]) (hP : Ends P cs st)
    (hex : ∀ R, Fine P cs fuel R st.maxLibraryLoads (.ok (), looped st st.stack (.againBody body) body R)) :
    P (VmState.runWith execInstr fuel st) :=
  runWith_jumped hcom hr hm hP (fun R => loopTo st st.stack (.againBody body) body R)
    (fun R => step_againBody (st := { st with librariesRefused := R, librariesMissed := #[] }) hcc hb) (fun _ => hchain) hex

/-- **The end of the body of a `REPEAT`**, `count` more to run. -/
theorem runWith_repeatBody {body after : Continuation} {count : Nat} (hcc : st.cc = .repeatBody body after count)
    (hb : body.hasC0 = false) (hchain : st.chainJumps < freeNestedContJump) (hcom : st.cstate = cs)
    (hr : st.librariesRefused = #[]) (hm : st.librariesMissed = #[]) (hP : Ends P cs st)
    (hex : ∀ R, Fine P cs fuel R st.maxLibraryLoads
      (if count = 0 then (.ok (), looped st st.stack st.regs.c0 after R)
        else (.ok (), looped st st.stack (.repeatBody body after (count - 1)) body R))) :
    P (VmState.runWith execInstr fuel st) := by
  have hstep := fun R => step_repeatBody (st := { st with librariesRefused := R, librariesMissed := #[] }) hcc hb
  by_cases hn : count = 0
  · simp only [if_pos hn] at hex hstep
    exact runWith_jumped hcom hr hm hP (fun R => loopTo st st.stack st.regs.c0 after R) hstep (fun _ => hchain) hex
  · simp only [if_neg hn] at hex hstep
    exact runWith_jumped hcom hr hm hP (fun R => loopTo st st.stack (.repeatBody body after (count - 1)) body R) hstep
      (fun _ => hchain) hex

/-- The facts of a place of the code as one equation, which the kernel checks at once: the bits left, the
opcode, the instruction decoded. -/
theorem code_facts {code : Slice} {b opcode : Nat} {d : Except Excno (Instr × Nat × Slice)}
    (h : (code.bitsRemaining, code.opcode24, decodeCp0WithBits code) = (b, opcode, d)) :
    code.bitsRemaining = b ∧ code.opcode24 = opcode ∧ decodeCp0WithBits code = d := by
  simp only [Prod.mk.injEq] at h
  exact h

/-- The version of the range `opcode` is in (`cp0RequiredVersion`), with comparisons the kernel computes
on numerals. -/
def versionIn : List (Nat × Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (lo, hi, v) :: rest, opcode => bif Nat.ble lo opcode && Nat.blt opcode hi then v else versionIn rest opcode

theorem versionIn_eq (opcode : Nat) : cp0RequiredVersion opcode = versionIn cp0VersionedOpcodes.toList opcode := by
  unfold cp0RequiredVersion
  rw [← Array.find?_toList]
  generalize cp0VersionedOpcodes.toList = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨lo, hi, v⟩ := x
    unfold versionIn
    rw [List.find?_cons]
    have e : (Nat.ble lo opcode && Nat.blt opcode hi) = (decide (lo ≤ opcode) && decide (opcode < hi)) := by
      congr 1
      · rw [Bool.eq_iff_iff]; simp
      · rw [Bool.eq_iff_iff]; simp [Nat.blt]; omega
    rw [e]
    cases h : (decide (lo ≤ opcode) && decide (opcode < hi))
    · simp only [h, cond_false]; exact ih
    · simp only [h, cond_true]

/-- The global version the opcode of `code` needs, from the opcode as a numeral. -/
theorem version_of_opcode {code : Slice} {opcode k : Nat} (h1 : code.opcode24 = opcode)
    (h2 : versionIn cp0VersionedOpcodes.toList opcode = k) : cp0RequiredVersion code.opcode24 = k := by
  rw [h1, versionIn_eq, h2]

end TvmLean.Framed
