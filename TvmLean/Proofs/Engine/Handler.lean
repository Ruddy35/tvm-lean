import TvmLean.Proofs.Engine.Sym

/-!
# The engine: exceptions

An exception ends the run without a commit if the handler `c2` is the one a run starts with (`excQuit`). In the body of a `TRY` it goes on
in the handler, with its number and an argument on the stack, whatever the registers are at that place: `Handler Γ n h` says that every
such run is good. It is shown once, at the `TRY`, for any number and argument, and every step of the body uses it (`raiseOk`).
-/

open Lean Elab Term in
/-- The private constant `n` of the module `m`. -/
elab "private_const% " m:ident n:ident : term => do
  let nm := mkPrivateNameCore m.getId n.getId
  let c ← Lean.Meta.mkConstWithFreshMVarLevels nm
  return c

namespace TvmLean.Engine

open TvmLean Framed

/-- What one run of a step gives (`Once`, TvmLean/Proofs/Exec/FineStep.lean). -/
abbrev OnceP (P : StepResult → Prop) (fuel : Nat) (R : Array BitString) (mll : Option Nat) (r : StepResult) : Prop :=
  (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.Once) P fuel R mll r

/-! ## A step whose exceptions go to a handler -/

/-- What an instruction leaves as it is, for the handler of its exceptions. -/
def SameEnv (x y : VmState) : Prop :=
  y.cstate = x.cstate ∧ y.regs.c2 = x.regs.c2 ∧ y.globalVersion = x.globalVersion ∧ y.libraries = x.libraries ∧
    y.maxLibraryLoads = x.maxLibraryLoads ∧ y.cp = x.cp ∧ y.regs.c1 = x.regs.c1

/-- An exception raised from a state with the environment of `x` is fine. -/
def RaiseOk (P : StepResult → Prop) (fuel : Nat) (x : VmState) : Prop :=
  ∀ (y : VmState) (e : Int) (R : Array BitString), SameEnv x y → y.librariesRefused = R → (x.maxLibraryLoads = none → y.librariesMissed = #[]) →
    2 ≤ e → OnceP P fuel R x.maxLibraryLoads (y.raiseException e)

/-- `Framed.Fine` with any handler. -/
def FineH (P : StepResult → Prop) (cs : CommittedState) (fuel : Nat) (R : Array BitString) (mll : Option Nat)
    (x : Except Excno Unit × VmState) : Prop :=
  x.2.cstate = cs ∧ x.2.librariesRefused = R ∧ (mll = none → x.2.librariesMissed = #[]) ∧
    match x.1 with
    | .error e => OnceP P fuel R mll (x.2.raiseException e.toInt)
    | .ok _ => ∀ g lc ll ck n, n < fuel → P (VmState.runWith execInstr n (onward x.2 g lc ll ck))

section
variable {P : StepResult → Prop} {cs : CommittedState} {fuel : Nat} {R : Array BitString} {mll : Option Nat}

theorem once_instrEndH {x : Except Excno Unit × VmState} (hP : ∀ r : StepResult, r.state.cstate = cs → Calm r → P r)
    (h : FineH P cs fuel R mll x) : OnceP P fuel R mll (VmState.instrEnd x) := by
  obtain ⟨res, s⟩ := x
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  cases res with
  | ok u =>
    simp only [VmState.instrEnd]
    split
    · exact (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.once_finishJump) hP h1 h2 h3
    · exact (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.once_continue) h2 h3 h4
  | error e =>
    simp only [VmState.instrEnd]
    split
    · exact (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.once_outOfGas) hP h1 h2 h3
    · exact h4

theorem once_retEndH {x : Except Excno Unit × VmState} (hP : ∀ r : StepResult, r.state.cstate = cs → Calm r → P r)
    (h : FineH P cs fuel R mll x) : OnceP P fuel R mll (VmState.retEnd x) := by
  obtain ⟨res, s⟩ := x
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  cases res with
  | ok u =>
    simp only [VmState.retEnd]
    split
    · exact (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.once_finishJump) hP h1 h2 h3
    · exact (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.once_continue) h2 h3 h4
  | error e =>
    simp only [VmState.retEnd]
    exact h4

/-- `Framed.runWith_fine` with any handler. -/
theorem runWith_fineH {i : Instr} {st : VmState} {code rest : Slice} (h : AtFine cs i st code rest)
    (hr : st.librariesRefused = #[]) (hm : st.librariesMissed = #[]) (hP : Ends P cs st)
    (hex : ∀ g R, FineH P cs fuel R st.maxLibraryLoads (ExceptT.run (execInstr i) (before st rest g R))) :
    P (VmState.runWith execInstr fuel st) := by
  obtain ⟨hcc, hcp, hbits, hver, ⟨n, hdec⟩, hchain, hcom⟩ := h
  refine (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.runWith_once) hcom hr hm hP (fun R => ?_)
  rw [VmState.stepOnceWith_instr' execInstr { st with librariesRefused := R, librariesMissed := #[] } code rest (.quit 0) OrdCregs.empty i n _ _ hcc hcp rfl hbits rfl
    hver hdec]
  rw [VmState.applyCregsCdata_empty,
    VmState.countJump_of_lt { st with librariesRefused := R, librariesMissed := #[] } hchain,
    VmState.enter_empty { st with librariesRefused := R, librariesMissed := #[] } _ hchain, VmState.instrStep_eq]
  split
  · exact (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.once_outOfGas) hP.dead hcom rfl fun _ => rfl
  · split
    · exact (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.once_outOfGas) hP.dead hcom rfl fun _ => rfl
    · exact once_instrEndH hP.dead (hex _ R)

/-- `Framed.runWith_implicitRet` with any handler. -/
theorem runWith_implicitRetH {st : VmState} {code : Slice} (hcc : st.cc = .plain code)
    (hbits : code.bitsRemaining = 0) (hrefs : code.refsRemaining = 0) (hchain : st.chainJumps < freeNestedContJump)
    (hcom : st.cstate = cs) (hr : st.librariesRefused = #[]) (hm : st.librariesMissed = #[]) (hP : Ends P cs st)
    (hex : ∀ g R, FineH P cs fuel R st.maxLibraryLoads (ExceptT.run VM.ret (before st code g R))) :
    P (VmState.runWith execInstr fuel st) := by
  refine (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.runWith_once) hcom hr hm hP (fun R => ?_)
  rw [VmState.stepOnceWith_implicitRet' execInstr { st with librariesRefused := R, librariesMissed := #[] } code (.quit 0) OrdCregs.empty hcc hbits hrefs]
  rw [VmState.applyCregsCdata_empty,
    VmState.countJump_of_lt { st with librariesRefused := R, librariesMissed := #[] } hchain,
    VmState.enter_empty { st with librariesRefused := R, librariesMissed := #[] } _ hchain, VmState.retStep_eq]
  split
  · exact (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.once_outOfGas) hP.dead hcom rfl fun _ => rfl
  · split
    · exact (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.once_outOfGas) hP.dead hcom rfl fun _ => rfl
    · exact once_retEndH hP.dead (hex _ R)

/-- `Framed.runWith_oldVersion` with any handler. -/
theorem runWith_oldVersionH {st : VmState} {code : Slice} {k : Nat} (hcc : st.cc = .plain code)
    (hcp : st.cp = 0) (hbits : code.bitsRemaining ≠ 0) (hver : cp0RequiredVersion code.opcode24 = k)
    (hk : ¬k ≤ st.globalVersion) (hchain : st.chainJumps < freeNestedContJump) (hcom : st.cstate = cs)
    (hr : st.librariesRefused = #[]) (hm : st.librariesMissed = #[]) (hH : RaiseOk P fuel st) (hP : Ends P cs st) :
    P (VmState.runWith execInstr fuel st) := by
  refine (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.runWith_once) hcom hr hm hP (fun R => ?_)
  rw [VmState.stepOnceWith_instrOld' execInstr { st with librariesRefused := R, librariesMissed := #[] } code (.quit 0) OrdCregs.empty _ k hcc hcp rfl hbits
    hver hk]
  rw [VmState.applyCregsCdata_empty,
    VmState.countJump_of_lt { st with librariesRefused := R, librariesMissed := #[] } hchain,
    VmState.enter_empty { st with librariesRefused := R, librariesMissed := #[] } _ hchain]
  split
  · exact (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.once_outOfGas) hP.dead hcom rfl fun _ => rfl
  · split
    · exact (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.once_outOfGas) hP.dead hcom rfl fun _ => rfl
    · exact hH _ _ R ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ => rfl) (by decide)

/-- An exception with a handler of plain code: out of gas, or the handler entered with the number on the stack. -/
theorem once_raise_code {s : VmState} {e : Int} {t : Slice} {q : Continuation} {cr : OrdCregs} {L : Stack}
    (hP : ∀ r : StepResult, r.state.cstate = cs → Calm r → P r) (h1 : s.cstate = cs) (h2 : s.librariesRefused = R)
    (h3 : mll = none → s.librariesMissed = #[]) (hc2 : s.regs.c2 = .ordinary t q cr { stack := L, nargs := -1 })
    (hok : ∀ g lc ll ck k n, n < fuel → P (VmState.runWith execInstr n (onward { s with
      stack := L ++ #[.int (.num 0), .int (.num e)], cc := .ordinary t q cr OrdCdata.empty, chainJumps := 0, handlingExc := true, steps := k } g lc ll ck))) :
    OnceP P fuel R mll (s.raiseException e) := by
  unfold VmState.raiseException
  simp only [VmState.throwException, VmState.consumeGas, VmState.excHandlerNeedsMoreArgs, hc2]
  split
  · exact (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.once_outOfGas) hP h1 h2 h3
  · simp only [show ¬ (2 : Int) < -1 by decide, decide_false, Bool.false_eq_true, if_false]
    unfold VmState.applyCregsCdata
    simp only [OrdCregs.empty, show ¬ (0 : Int) ≤ -1 by decide, decide_false, Bool.false_eq_true, if_false]
    split
    · rename_i he
      have he : L = #[] := by simpa using he
      subst he
      split
      · exact (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.once_outOfGas) hP h1 h2 h3
      · exact (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.once_continue) h2 h3 (fun g lc ll ck n hn => by simpa using hok g lc ll ck _ n hn)
    · split
      · exact (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.once_outOfGas) hP h1 h2 h3
      · exact (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.once_continue) h2 h3 (fun g lc ll ck n hn => hok g lc ll ck _ n hn)

end

/-- `Later` of a state that stands for the same. -/
theorem Later.of_den {Γ : Ctx} {n : Nat} {s s' : SState} (hs : denStack s.stack = denStack s'.stack) (hr : s.regs = s'.regs) (hc : s.cc.den = s'.cc.den)
    (hch : s.ch ≤ s'.ch) (h : Later Γ n s') : Later Γ n s :=
  ⟨fun m hm x hd => h.good m hm x ⟨hd.stack.trans hs, hd.regs.trans hr, hd.cc.trans hc, hd.cp, hd.gv, hd.libs, hd.mll, Nat.le_trans hd.chain hch, hd.com⟩⟩

/-! ## The handler of a symbolic state -/

/-- The states in which the handler `h` starts: its code with the values it carries under the number `e` of the exception and its
argument `v`; `c1` is what it was where the exception was raised, the other registers are any, `c2` the handler itself. -/
def handlerState (t : Slice) (c : Code t) (r : SRegs) (l : List SVal) (h c1 : SCont) (e : Int) (v : Value) (k0 k3 : Continuation) (c4 c5 : Cell)
    (c7 : List Value) : SState :=
  ⟨.int e :: .any v :: l, .any k0, c1, h, .any k3, c4, c5, c7.map .any, .code t c r, 0⟩

/-- `K` holds of every state in which the handler `h` starts; the first handler of a run ends it. -/
def HandlerK (K : SState → Prop) (h c1 : SCont) : Prop :=
  match h with
  | .excQuit => True
  | .code t c r => ∀ (e : Int) (v : Value) (k0 k3 : Continuation) (c4 c5 : Cell) (c7 : List Value), K (handlerState t c r [] h c1 e v k0 k3 c4 c5 c7)
  | .clo t c r l na => match na with
    | none => ∀ (e : Int) (v : Value) (k0 k3 : Continuation) (c4 c5 : Cell) (c7 : List Value), K (handlerState t c r l h c1 e v k0 k3 c4 c5 c7)
    | some _ => False
  | _ => False

/-- The runs from the handler `h` are good, with `c1` in the register. -/
abbrev Handler (Γ : Ctx) (n : Nat) (h c1 : SCont) : Prop := HandlerK (Later Γ n) h c1

theorem HandlerK.mono {K K' : SState → Prop} {h c1 : SCont} (hk : ∀ s, K s → K' s) (hh : HandlerK K h c1) : HandlerK K' h c1 := by
  cases h with
  | excQuit => trivial
  | code => exact fun e v k0 k3 c4 c5 c7 => hk _ (hh e v k0 k3 c4 c5 c7)
  | clo t c r l na => cases na with
    | none => exact fun e v k0 k3 c4 c5 c7 => hk _ (hh e v k0 k3 c4 c5 c7)
    | some => exact hh.elim
  | _ => exact hh.elim

theorem denList_any (l : List Value) : denList (l.map .any) = l := by
  rw [denList_eq, List.map_map]
  conv => rhs; rw [← List.map_id l]
  exact List.map_congr_left fun v _ => by simp only [Function.comp, SVal.den, id]

/-- The state a handler of code starts in, as `handlerState` describes it. -/
theorem den_handler {Γ : Ctx} {x : VmState} {t : Slice} {c : Code t} {r : SRegs} {l : List SVal} {h c1 : SCont} {e : Int} {v : Value}
    {k0 k3 : Continuation} {c4 c5 : Cell} {c7 : List Value}
    (hs : x.stack = (denList l).reverse.toArray ++ #[v, .int (.num e)]) (hcc : x.cc = .ordinary t (.quit 0) r.den OrdCdata.empty)
    (hr : x.regs = { c0 := k0, c1 := c1.den, c2 := h.den, c3 := k3, c4, c5, c7 := c7.toArray })
    (hcp : x.cp = 0) (hgv : x.globalVersion = Γ.gv) (hl : x.libraries = Γ.libs) (hm : x.maxLibraryLoads = Γ.mll) (hch : x.chainJumps = 0)
    (hcom : ∀ r : StepResult, r.state.cstate = x.cstate → Γ.P r) :
    Den Γ (handlerState t c r l h c1 e v k0 k3 c4 c5 c7) x := by
  refine ⟨?_, ?_, hcc, hcp, hgv, hl, hm, by rw [hch]; exact Nat.le_refl 0, hcom⟩
  · rw [hs]
    show _ = (denStack l |>.push v |>.push (.int (.num e)))
    rw [denStack_toArray]
    simp
  · rw [hr]
    unfold handlerState SState.regs
    simp only [SCont.den, denList_any]

/-- **Every exception of the body is fine.** -/
theorem raiseOk {Γ : Ctx} {n : Nat} {h c1 : SCont} (hH : Handler Γ n h c1) {x : VmState} (h2 : x.regs.c2 = h.den) (h1 : x.regs.c1 = c1.den) (hcp : x.cp = 0) (hgv : x.globalVersion = Γ.gv)
    (hl : x.libraries = Γ.libs) (hm : x.maxLibraryLoads = Γ.mll) (hcom : ∀ r : StepResult, r.state.cstate = x.cstate → Γ.P r) :
    RaiseOk Γ.P n x := by
  intro y e R ⟨e1, e2, e3, e4, e5, e6, e7⟩ hR hM he
  have hP : ∀ r : StepResult, r.state.cstate = x.cstate → Calm r → Γ.P r := fun r hr _ => hcom r hr
  have code : ∀ (t : Slice) (c : Code t) (r : SRegs) (l : List SVal), h.den = .ordinary t (.quit 0) r.den { stack := (denList l).reverse.toArray, nargs := -1 } →
      (∀ (e : Int) (v : Value) (k0 k3 : Continuation) (c4 c5 : Cell) (c7 : List Value), Later Γ n (handlerState t c r l h c1 e v k0 k3 c4 c5 c7)) →
      OnceP Γ.P n R x.maxLibraryLoads (y.raiseException e) := by
    intro t c r l hd hk
    refine once_raise_code hP e1 hR hM (e2.trans (h2.trans hd)) (fun g lc ll ck k m hmn => ?_)
    refine (hk e (.int (.num 0)) y.regs.c0 y.regs.c3 y.regs.c4 y.regs.c5 y.regs.c7.toList).good m hmn _ ?_ rfl rfl
    refine den_handler ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rfl
    · rfl
    · show y.regs = _
      rw [← h2, ← e2, ← h1, ← e7]
    · exact e6.trans hcp
    · exact e3.trans hgv
    · exact e4.trans hl
    · exact e5.trans hm
    · rfl
    · exact fun r hr => hcom r (hr.trans e1)
  unfold Handler HandlerK at hH
  split at hH
  · exact (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.once_raise) hP e1 hR hM he (e2.trans h2)
  · rename_i t c r
    exact code t c r [] (by rw [SCont.den]; rfl) hH
  · rename_i t c r l na
    cases na with
    | none => exact code t c r l (by rw [SCont.den]) hH
    | some => exact hH.elim
  · exact hH.elim

/-! ## A continuation with values of its own, entered -/

/-- Two states whose step is the same whatever libraries are refused. -/
theorem stepWith_congr {x y : VmState} (hl : x.maxLibraryLoads = y.maxLibraryLoads) (h0 : x.stepOnceWith execInstr = y.stepOnceWith execInstr)
    (h : ∀ R M : Array BitString, VmState.stepOnceWith execInstr { x with librariesRefused := R, librariesMissed := M } =
      VmState.stepOnceWith execInstr { y with librariesRefused := R, librariesMissed := M }) :
    x.stepWith execInstr = y.stepWith execInstr := by
  have hS : ∀ (k : Nat) (R : Array BitString), x.stepRefusingWith execInstr R k = y.stepRefusingWith execInstr R k := by
    intro k
    induction k with
    | zero => intro R; unfold VmState.stepRefusingWith; rw [h]
    | succ k ih => intro R; unfold VmState.stepRefusingWith; simp only [h, ih]
  unfold VmState.stepWith
  rw [h0, hS, hl]

/-- The state after a continuation with the captured stack `L` is entered at the start of a chain. -/
def mergedAt (x : VmState) (t : Slice) (cr : OrdCregs) (L : Stack) : VmState :=
  { x with stack := L ++ x.stack, cc := .ordinary t (.quit 0) cr OrdCdata.empty, gas := (x.applyCregsCdata cr { stack := L, nargs := -1 }).gas }

theorem apply_merged (x : VmState) (t : Slice) (cr : OrdCregs) (L : Stack) :
    (mergedAt x t cr L).applyCregsCdata cr OrdCdata.empty =
      { x.applyCregsCdata cr { stack := L, nargs := -1 } with cc := .ordinary t (.quit 0) cr OrdCdata.empty } := by
  by_cases h : L.isEmpty = true
  · have h' : L = #[] := by simpa using h
    subst h'
    simp only [mergedAt, VmState.applyCregsCdata, OrdCdata.empty, show ¬ (0 : Int) ≤ -1 by decide, decide_false, Bool.false_eq_true, if_false,
      Array.isEmpty_empty, if_true, Array.empty_append]
  · simp only [mergedAt, VmState.applyCregsCdata, OrdCdata.empty, show ¬ (0 : Int) ≤ -1 by decide, decide_false, Bool.false_eq_true, if_false,
      Array.isEmpty_empty, if_true, h]
    rfl

theorem applyCregsCdata_chain (x : VmState) (cr : OrdCregs) (cd : OrdCdata) : (x.applyCregsCdata cr cd).chainJumps = x.chainJumps := by
  unfold VmState.applyCregsCdata
  simp only
  repeat' split
  all_goals rfl

set_option maxHeartbeats 1000000 in
/-- What entering a continuation leaves as it is. -/
theorem applyCregsCdata_same (x : VmState) (cr : OrdCregs) (cd : OrdCdata) : (x.applyCregsCdata cr cd).cstate = x.cstate ∧
    (x.applyCregsCdata cr cd).librariesRefused = x.librariesRefused ∧ (x.applyCregsCdata cr cd).librariesMissed = x.librariesMissed := by
  unfold VmState.applyCregsCdata
  simp only
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩

theorem applyCregsCdata_libs (x : VmState) (cr : OrdCregs) (cd : OrdCdata) (R M : Array BitString) :
    (VmState.applyCregsCdata { x with librariesRefused := R, librariesMissed := M } cr cd).gas = (x.applyCregsCdata cr cd).gas := by
  unfold VmState.applyCregsCdata
  simp only
  repeat' split
  all_goals rfl

/-- The step that enters a continuation with closure data at the start of a chain of jumps, from the state after them. -/
theorem stepOnce_cdata {x y : VmState} {t : Slice} {cr : OrdCregs} {cd : OrdCdata} (hcc : x.cc = .ordinary t (.quit 0) cr cd)
    (e1 : x.enteredCdata cd = cd) (e2 : cd.needsMoreArgs x.stack.size = false) (hch : (x.applyCregsCdata cr cd).chainJumps < freeNestedContJump)
    (hy : y.cc = .ordinary t (.quit 0) cr OrdCdata.empty)
    (h : y.applyCregsCdata cr OrdCdata.empty = { x.applyCregsCdata cr cd with cc := .ordinary t (.quit 0) cr OrdCdata.empty }) :
    x.stepOnceWith execInstr = if VmState.ranOutEntering x (x.applyCregsCdata cr cd) then (x.applyCregsCdata cr cd).outOfGasHalt
      else y.stepOnceWith execInstr := by
  have hjr := VmState.jumpRanOut_of_lt _ hch
  have hjr' : (y.applyCregsCdata cr OrdCdata.empty).jumpRanOut = false := by rw [h]; exact VmState.jumpRanOut_of_lt _ hch
  have hr : y.stepOnceWith execInstr = VmState.codeStep execInstr t { x.applyCregsCdata cr cd with
      cc := .ordinary t (.quit 0) OrdCregs.empty OrdCdata.empty, chainJumps := 0, handlingExc := false, steps := (x.applyCregsCdata cr cd).steps + 1 } := by
    rw [VmState.stepOnceWith_ordinary execInstr y t (.quit 0) cr hy hjr']
    unfold VmState.enter
    rw [h, VmState.countJump_of_lt _ (by exact hch)]
  rw [hr]
  clear hr h hy hjr'
  unfold VmState.stepOnceWith
  rw [hcc]
  dsimp only
  rw [e1]
  rw [if_neg (by rw [e2]; decide)]
  by_cases hro : VmState.ranOutEntering x (x.applyCregsCdata cr cd) = true
  · rw [if_pos hro, if_pos hro]
  · rw [if_neg hro, if_neg hro, hjr, if_neg (by decide), VmState.countJump_of_lt _ hch]
    generalize x.applyCregsCdata cr cd = A
    unfold VmState.codeStep
    rfl

theorem stepOnce_merged {x : VmState} {t : Slice} {cr : OrdCregs} {L : Stack}
    (hcc : x.cc = .ordinary t (.quit 0) cr { stack := L, nargs := -1 }) (hch : x.chainJumps = 0) :
    x.stepOnceWith execInstr = if VmState.ranOutEntering x (x.applyCregsCdata cr { stack := L, nargs := -1 }) then
        (x.applyCregsCdata cr { stack := L, nargs := -1 }).outOfGasHalt
      else (mergedAt x t cr L).stepOnceWith execInstr :=
  stepOnce_cdata hcc (by unfold VmState.enteredCdata; rw [if_pos (Or.inr hch)]) (by simp [OrdCdata.needsMoreArgs])
    (by rw [applyCregsCdata_chain, hch]; decide) rfl (apply_merged x t cr L)

/-- The state in which a continuation with the values `l` is about to be entered, at the start of a chain of jumps: that of its code with
them under the stack. -/
theorem good_clo {Γ : Ctx} {m : Nat} {a l : List SVal} {c0 c1 c2 c3 : SCont} {c4 c5 : Cell} {c7 : List SVal} {t : Slice} {c : Code t} {r : SRegs}
    (h : Good Γ m ⟨a ++ l, c0, c1, c2, c3, c4, c5, c7, .code t c r, 0⟩) : Good Γ m ⟨a, c0, c1, c2, c3, c4, c5, c7, .clo t c r l none, 0⟩ := by
  intro x hd h1 h2
  have hcc : x.cc = .ordinary t (.quit 0) r.den { stack := (denList l).reverse.toArray, nargs := -1 } := hd.cc
  have hch : x.chainJumps = 0 := Nat.le_zero.mp hd.chain
  have hP : ∀ r : StepResult, r.state.cstate = x.cstate → Calm r → Γ.P r := fun r hr _ => hd.com r hr
  have hLs : (denList l).reverse.toArray = denStack l := (denStack_toArray l).symm
  rw [hLs] at hcc
  generalize hL : denStack l = L at hcc
  have hro : ∀ R M : Array BitString, VmState.ranOutEntering { x with librariesRefused := R, librariesMissed := M }
      (VmState.applyCregsCdata { x with librariesRefused := R, librariesMissed := M } r.den { stack := L, nargs := -1 }) =
      VmState.ranOutEntering x (x.applyCregsCdata r.den { stack := L, nargs := -1 }) := by
    intro R M; unfold VmState.ranOutEntering; rw [applyCregsCdata_libs]
  have hst := fun R M : Array BitString => stepOnce_merged (x := { x with librariesRefused := R, librariesMissed := M }) hcc hch
  simp only [hro] at hst
  by_cases h0 : VmState.ranOutEntering x (x.applyCregsCdata r.den { stack := L, nargs := -1 }) = true
  · refine (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.runWith_once) (cs := x.cstate) rfl h1 h2 (.all hd.com rfl) (fun R => ?_)
    rw [hst, if_pos h0]
    obtain ⟨e1, e2, e3⟩ := applyCregsCdata_same { x with librariesRefused := R, librariesMissed := #[] } r.den { stack := L, nargs := -1 }
    exact (private_const% TvmLean.Proofs.Exec.FineStep TvmLean.Framed.once_outOfGas) hP e1 e2 (fun _ => e3)
  · have hxy : x.stepWith execInstr = (mergedAt x t r.den L).stepWith execInstr := by
      refine stepWith_congr rfl ?_ (fun R M => ?_)
      · rw [stepOnce_merged hcc hch, if_neg h0]
      · rw [hst, if_neg h0]
        congr 1
        unfold mergedAt
        rw [applyCregsCdata_libs]
    cases m with
    | zero => exact hd.com _ rfl
    | succ m =>
      rw [VmState.runWith_succ', hxy, ← VmState.runWith_succ']
      refine h (mergedAt x t r.den L) ⟨?_, hd.regs, rfl, hd.cp, hd.gv, hd.libs, hd.mll, hd.chain, hd.com⟩ h1 h2
      show L ++ x.stack = _
      rw [denStack_append, hL, hd.stack]

theorem later_clo {Γ : Ctx} {n : Nat} {a l : List SVal} {c0 c1 c2 c3 : SCont} {c4 c5 : Cell} {c7 : List SVal} {t : Slice} {c : Code t} {r : SRegs}
    (h : Later Γ n ⟨a ++ l, c0, c1, c2, c3, c4, c5, c7, .code t c r, 0⟩) : Later Γ n ⟨a, c0, c1, c2, c3, c4, c5, c7, .clo t c r l none, 0⟩ :=
  ⟨fun m hm => good_clo (h.good m hm)⟩

end TvmLean.Engine
