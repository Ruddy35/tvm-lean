import TvmLean.Proofs.Tx.Induction
import TvmLean.Proofs.Tx.NoSetCode
import TvmLean.Proofs.Exec.IteInst
import TvmLean.Proofs.Check.Unknown
import TvmLean.Proofs.Contracts.Wallet3Run.Common
import TvmLean.Proofs.Exec.Spec.ArithExt
import TvmLean.Proofs.Exec.Spec.StackExt
import TvmLean.Proofs.Exec.Spec.CellExt
import TvmLean.Proofs.Exec.Spec.Tuple
import TvmLean.Proofs.Exec.Spec.DictSet
import TvmLean.Proofs.Exec.Spec.DictDel
import TvmLean.Proofs.Exec.Spec.DictSetGet
import TvmLean.Proofs.Exec.Spec.MsgAddr
import TvmLean.Proofs.Exec.Spec.MsgExt
import TvmLean.Proofs.Exec.Spec.ArithShift
import TvmLean.Proofs.Exec.Spec.ArithShiftMod
import TvmLean.Proofs.Exec.Spec.ArithMulShift
import TvmLean.Proofs.Exec.Spec.ArithShlDiv
import TvmLean.Proofs.Exec.Spec.TupleVar
import TvmLean.Proofs.Exec.Spec.CellCheck
import TvmLean.Proofs.Exec.Spec.CellIntVar
import TvmLean.Proofs.Exec.Spec.CellSize
import TvmLean.Proofs.Exec.Spec.StackVar
import TvmLean.Proofs.Exec.Spec.LoopBrk
import TvmLean.Proofs.Exec.Closure
import TvmLean.Proofs.Check.Attr
import TvmLean.Proofs.Check.Closers
import TvmLean.Proofs.Check.Conds
import TvmLean.Proofs.Check.Disch
import TvmLean.Proofs.Check.CodeValue
import TvmLean.Proofs.Check.AppendMatch
import TvmLean.Proofs.Check.MapsTo
import TvmLean.Proofs.Tx.Acts
import TvmLean.Proofs.Exec.Spec.SendMsg
import TvmLean.Proofs.Exec.Spec.Runvm
import TvmLean.Proofs.Check.Reruns
import TvmLean.Proofs.Exec.Spec.VarArgs
import TvmLean.Proofs.Exec.Spec.RunvmX
import TvmLean.Proofs.Exec.Spec.ContMany
import TvmLean.Proofs.Exec.Spec.SetContVarArgs
import TvmLean.Proofs.Exec.Spec.HashExt
import TvmLean.Proofs.Exec.Spec.RunvmArgs
import TvmLean.Proofs.Exec.Spec.CellCut
import TvmLean.Proofs.Exec.Spec.ContSave
import TvmLean.Proofs.Exec.Spec.Globals
import TvmLean.Proofs.Exec.Spec.Rand
import TvmLean.Proofs.Exec.Spec.Fees
import TvmLean.Proofs.Exec.Spec.CallArgs
import TvmLean.Proofs.Exec.Spec.FlowFlag
import TvmLean.Proofs.Exec.Spec.CellConst
import TvmLean.Proofs.Exec.Spec.CellCmp
import TvmLean.Proofs.Exec.Spec.Debug
import TvmLean.Proofs.Exec.Spec.FlowExt
import TvmLean.Proofs.Exec.Spec.TupleIdx
import TvmLean.Proofs.Exec.Spec.CellRest
import TvmLean.Proofs.Exec.Spec.CellLe
import TvmLean.Proofs.Exec.Spec.ContCc
import TvmLean.Proofs.Exec.Spec.ContData
import TvmLean.Proofs.Exec.Spec.ContReg
import TvmLean.Proofs.Exec.Spec.ContCtr
import TvmLean.Proofs.Exec.Spec.LoopEnd
import TvmLean.Proofs.Exec.Spec.DictSkip
import TvmLean.Proofs.Exec.Spec.StdAddr
import TvmLean.Proofs.Exec.Spec.GlobalId
import TvmLean.Proofs.Exec.Spec.CryptoBls
import TvmLean.Proofs.Exec.Spec.CellLoad
import TvmLean.Proofs.Exec.Spec.CryptoCheck
import TvmLean.Proofs.Exec.Spec.CryptoSecp
import TvmLean.Proofs.Exec.Spec.PopSave
import TvmLean.Proofs.Exec.Spec.CryptoRistMul
import TvmLean.Proofs.Exec.Spec.DictDelGet

/-!
# Checking an invariant of a contract over all transactions: `ran_preserves`

`Reachable.code_fixed` (TvmLean/Proofs/Tx/Induction.lean) turns an invariant `P` of the data of an
account whose code is `C` into a theorem about every shard account reachable by transactions, given
its obligation about one run of the compute phase:

    ∀ data c4 c5, P data → Ran C data c4 c5 → P (some c4) ∧ ∀ c, ¬ActionIn c5 (.setCode c)

`ran_preserves [hints]` proves that obligation for a closed code literal `C` (a cell term of
`tools/boc2lean`) and a predicate `P` with no proof about the contract: it runs the code
symbolically from every state the compute phase may start it from and checks `P` at the end of every
path that commits.

* `ran_preserves_of`: the obligation from six statements `RunsKeep`, one per kind of transaction
  (`ComputeStack`: an external message, an internal message, tick-tock) and range of global versions
  (from 4: out of gas stops at once and `CHKSIGNU` is counted, C++ vm.h:203-209, 434-443; below 4),
  each about every run from `start` with data satisfying `P` and any `c7`, gas limits, libraries,
  limits and loaded cells (`lc`: with the loaded cells unknown the gas of each cell load stays a
  term, so the kernel never evaluates the hash of a cell of the code), for any number of steps: a
  run that commits leaves data satisfying `P` and an action list of `SENDRAWMSG` and `RAWRESERVE`
  actions only (`Keeps`, `SafeActs`, which has no `SETCODE`: `SafeActs.noSetCode`).
* `ran_case [hints]` proves one `RunsKeep`:
  1. the hypothesis `P data` is unfolded and taken apart (`check_destruct`: `∃` and `∧`, equations of
     variables substituted, the definitions among the hints unfolded), so that the data the run reads
     is the term of `P` (e.g. `Data.encode d` with the hint `Data.encode`);
  2. every path of the run to its end (`check_paths`, one step at a time by `check_one_step`):
     `vm_run`'s steps (TvmLean/Proofs/Exec/Tactic.lean) with every specification of `vm_spec`
     (the modules of TvmLean/Proofs/Exec/Spec/ and the calls of closures,
     TvmLean/Proofs/Exec/Closure.lean, all imported here), the lemmas of a run from the compute
     phase's start (those of `wallet_run`, TvmLean/Proofs/Contracts/Wallet3Run/Common.lean), the fresh
     instances of `if` (TvmLean/Proofs/Exec/IteInst.lean), the reading of bits written by
     `natToBits` (`extract_natToBits_all` and the like), the hints, and every loop by the loop rule
     with the action list invariant `SafeActs` (`vm_loop_c5`); the position in the code is noted at
     each step (`check_mark_pos`). Every `check.cut` steps (default 40) a path is cut (`cutGoal`):
     the rest of the run from there, its gas and its set of loaded cells made variables (no end of
     a path depends on them; the gas term otherwise grows with every load), is proved as an
     auxiliary theorem over the hypotheses it uses, which the kernel checks on its own: no proof
     term holds a whole long run, and paths that reach the same statement share its theorem;
  3. the end of every path (`finishLeaf`): a path that halts with an exception or runs out of fuel
     does not commit (`keeps_haltResult`, `keeps_halt`); a path that exits normally must leave `c4`
     satisfying `P` (unfolded, normalized by `simp` with the hints, its existential witnesses found
     by unification, `checkExists`, the rest by `rfl`, `assumption`, `omega`, `decide`, `simp only`)
     and `c5` made of `SENDRAWMSG` and `RAWRESERVE` actions (`safe_acts_close`).
  A path it cannot close fails the tactic with a report per path: the code position of the last
  step (the cell as `C.refs[i]!...`, the bit, the instruction), the exit code, the path condition
  (the hypotheses of the path but those about the gas, which are counted) and the goal left.
* `ran_preserves [hints]`: the six statements of `ran_preserves_of` by `ran_case` in one proof
  (`tools/contract-check` states them as six theorems instead, which Lean elaborates in parallel).
* A contract whose code may change: `RunsKeepActs`/`KeepsActs` state the runs with the action list
  described by a predicate `A` instead of `SafeActs`, `Acts K` (TvmLean/Proofs/Tx/Acts.lean: the
  actions of every instruction of the model, each `SETCODE` installing a code that satisfies `K`);
  `ran_case` proves them the same way, the action list closed by `acts_close` and the conditions
  `K` it leaves closed as the data is (TvmLean/Proofs/Check/Upgrade.lean: the induction). A loop
  head keeps the invariant `SafeActs` of `c5`, so an action other than `SENDRAWMSG` and `RAWRESERVE`
  before a loop stops the run there.

What it does not do: with `Keeps`, code that changes itself (`SETCODE`) or adds other actions (with
`KeepsActs`, before a loop head only); code that runs a loop inside a loop whose exit it cannot
tell, recursion that is not a loop, and data that `P` does not give as a term the run can read (it
then splits on the unknown sizes of the cell and fails).
-/

namespace TvmLean.Check

open TvmLean.Tx

/-! ## The statements -/

/-- The state the compute phase starts `code` from (`TvmLean.Tx.VmStart` with the code loaded as
itself, `convertCodeCell_ordinary`), with the loaded cells `lc` (the compute phase starts with none). -/
def start (code data : Cell) (stack : Stack) (c7 : Value) (gl gm gc : Int) (gv : Nat)
    (libs : Array Cell) (mdd : Nat) (mll : Option Nat) (lc : Array (Array UInt8)) : VmState :=
  { computePhaseInit code data stack #[c7] gl gm gc gv with
    libraries := libs, maxDataDepth := mdd, maxLibraryLoads := mll, loadedCells := lc }

/-- A run's result keeps `P`: if it committed, the committed data satisfies `P` and the committed
action list is made of `SENDRAWMSG` and `RAWRESERVE` actions. -/
def Keeps (P : Option Cell → Prop) (r : StepResult) : Prop :=
  r.state.cstate.committed = true → P (some r.state.cstate.c4) ∧ SafeActs r.state.cstate.c5

/-- Every run of `code` from the stack `stack`, data satisfying `P`, a global version satisfying
`G`, any `c7`, gas limits, libraries, limits and loaded cells, for any number of steps, keeps `P`. -/
def RunsKeep (code : Cell) (P : Option Cell → Prop) (stack : Stack) (G : Nat → Prop) : Prop :=
  ∀ data : Option Cell, P data → ∀ (c7 : Value) (gl gm gc : Int) (gv : Nat), G gv →
    ∀ (libs : Array Cell) (mdd : Nat) (mll : Option Nat) (lc : Array (Array UInt8)) (fuel : Nat),
      Keeps P (VmState.runWith execInstr fuel
        (start code (data.getD Cell.empty) stack c7 gl gm gc gv libs mdd mll lc))

/-- `Keeps P r` with what the run committed, the data `c4` and the action list `c5`, described by `A c4 c5`
instead of `SafeActs c5`: the action list of a contract that may change its code (`Acts K`,
TvmLean/Proofs/Tx/Acts.lean), the rules on a transaction (`RunsRule`, TvmLean/Proofs/Check/Rules.lean). -/
def KeepsActs (P : Option Cell → Prop) (A : Cell → Cell → Prop) (r : StepResult) : Prop :=
  r.state.cstate.committed = true → P (some r.state.cstate.c4) ∧ A r.state.cstate.c4 r.state.cstate.c5

/-- `RunsKeep code P stack G` with the committed action lists described by `A` (`KeepsActs`). -/
def RunsKeepActs (code : Cell) (P : Option Cell → Prop) (A : Cell → Prop) (stack : Stack) (G : Nat → Prop) :
    Prop :=
  ∀ data : Option Cell, P data → ∀ (c7 : Value) (gl gm gc : Int) (gv : Nat), G gv →
    ∀ (libs : Array Cell) (mdd : Nat) (mll : Option Nat) (lc : Array (Array UInt8)) (fuel : Nat),
      KeepsActs P (fun _ c5 => A c5) (VmState.runWith execInstr fuel
        (start code (data.getD Cell.empty) stack c7 gl gm gc gv libs mdd mll lc))

/-- The runs of any global version, of some. -/
theorem RunsKeep.anyVersion {code : Cell} {P : Option Cell → Prop} {stack : Stack} {G : Nat → Prop}
    (h : RunsKeep code P stack (0 ≤ ·)) : RunsKeep code P stack G :=
  fun data hP c7 gl gm gc gv _ => h data hP c7 gl gm gc gv (Nat.zero_le gv)

@[inherit_doc RunsKeep.anyVersion] theorem RunsKeepActs.anyVersion {code : Cell} {P : Option Cell → Prop} {A : Cell → Prop}
    {stack : Stack} {G : Nat → Prop} (h : RunsKeepActs code P A stack (0 ≤ ·)) : RunsKeepActs code P A stack G :=
  fun data hP c7 gl gm gc gv _ => h data hP c7 gl gm gc gv (Nat.zero_le gv)

/-- The stack of a tick-tock transaction (`ComputeStack`). -/
def tickTockStack (bal addr tock : Int) : Stack :=
  #[.int (.num bal), .int (.num addr), .int (.num tock), .int (.num (-2))]

/-- **The obligation of `Reachable.code_fixed` from the runs of each kind of transaction.** -/
theorem ran_preserves_of {C : Cell} {P : Option Cell → Prop} (hC : C.special = false)
    (hext : ∀ bal val msg body, RunsKeep C P (computePhaseStack bal val msg body true) (4 ≤ ·))
    (hextOld : ∀ bal val msg body, RunsKeep C P (computePhaseStack bal val msg body true) (· < 4))
    (hint : ∀ bal val msg body, RunsKeep C P (computePhaseStack bal val msg body false) (4 ≤ ·))
    (hintOld : ∀ bal val msg body, RunsKeep C P (computePhaseStack bal val msg body false) (· < 4))
    (htt : ∀ bal addr tock, RunsKeep C P (tickTockStack bal addr tock) (4 ≤ ·))
    (httOld : ∀ bal addr tock, RunsKeep C P (tickTockStack bal addr tock) (· < 4)) :
    ∀ data c4 c5, P data → Ran C data c4 c5 → P (some c4) ∧ ∀ c, ¬ActionIn c5 (.setCode c) := by
  intro data c4 c5 hP hr
  obtain ⟨st, ⟨gv, libs, stack, c7, gl, gm, gc, mdd, mll, hstack, rfl⟩, hcomm, -, rfl, rfl, -⟩ := hr
  rw [convertCodeCell_ordinary C gv libs hC] at hcomm ⊢
  have hst : ({ computePhaseInit C (data.getD Cell.empty) stack #[c7] gl gm gc gv with
      libraries := libs, maxDataDepth := mdd, maxLibraryLoads := mll } : VmState) =
      start C (data.getD Cell.empty) stack c7 gl gm gc gv libs mdd mll #[] := rfl
  rw [hst, vmFinal_eq] at hcomm ⊢
  generalize hS : start C (data.getD Cell.empty) stack c7 gl gm gc gv libs mdd mll #[] = S at hcomm ⊢
  have hk : Keeps P (VmState.runWith execInstr (S.gas.stepBound + 16) S) := by
    subst hS
    rcases hstack with ⟨bal, val, msg, body, ext, rfl⟩ | ⟨bal, addr, tock, rfl⟩
    · cases ext
      · by_cases hgv : 4 ≤ gv
        · exact hint bal val msg body data hP c7 gl gm gc gv hgv libs mdd mll #[] _
        · exact hintOld bal val msg body data hP c7 gl gm gc gv (by omega) libs mdd mll #[] _
      · by_cases hgv : 4 ≤ gv
        · exact hext bal val msg body data hP c7 gl gm gc gv hgv libs mdd mll #[] _
        · exact hextOld bal val msg body data hP c7 gl gm gc gv (by omega) libs mdd mll #[] _
    · by_cases hgv : 4 ≤ gv
      · exact htt bal addr tock data hP c7 gl gm gc gv hgv libs mdd mll #[] _
      · exact httOld bal addr tock data hP c7 gl gm gc gv (by omega) libs mdd mll #[] _
  obtain ⟨h4, h5⟩ := hk hcomm
  exact ⟨h4, h5.noSetCode⟩

/-! ## The ends of the paths -/

/-- The commit at a normal exit (`VmState.tryCommit`): `c4` and `c5` committed, or nothing. -/
theorem tryCommit_cases (st : VmState) :
    st.tryCommit = (true, { st with cstate := { c4 := st.regs.c4, c5 := st.regs.c5, committed := true } }) ∨
      st.tryCommit = (false, st) := by
  unfold VmState.tryCommit
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A run that halts (`VmState.haltResult`) keeps `P` if the state it halts in does (its committed
state) and, on a normal exit (`-1`, `-2`), its `c4` and `c5` satisfy `P` and `SafeActs` (what the
commit takes). -/
theorem keeps_haltResult {P : Option Cell → Prop} (ec : Int) (st : VmState)
    (h1 : st.cstate.committed = true → P (some st.cstate.c4) ∧ SafeActs st.cstate.c5)
    (h2 : ec = -1 ∨ ec = -2 → P (some st.regs.c4) ∧ SafeActs st.regs.c5) :
    Keeps P (VmState.haltResult ec st) := by
  unfold Keeps VmState.haltResult
  by_cases hec : ec = -1 ∨ ec = -2
  · rw [if_pos hec]
    rcases tryCommit_cases st with h | h
    · rw [h]
      intro _
      exact h2 hec
    · rw [h]
      exact h1
  · rw [if_neg hec]
    exact h1

theorem keeps_halt {P : Option Cell → Prop} (ec : Int) (st : VmState)
    (h1 : st.cstate.committed = true → P (some st.cstate.c4) ∧ SafeActs st.cstate.c5) :
    Keeps P (StepResult.halt ec st) := h1

theorem keeps_continue {P : Option Cell → Prop} (st : VmState)
    (h1 : st.cstate.committed = true → P (some st.cstate.c4) ∧ SafeActs st.cstate.c5) :
    Keeps P (StepResult.continue st) := h1

/-- `keeps_haltResult` for `KeepsActs`. -/
theorem keepsActs_haltResult {P : Option Cell → Prop} {A : Cell → Cell → Prop} (ec : Int) (st : VmState)
    (h1 : st.cstate.committed = true → P (some st.cstate.c4) ∧ A st.cstate.c4 st.cstate.c5)
    (h2 : ec = -1 ∨ ec = -2 → P (some st.regs.c4) ∧ A st.regs.c4 st.regs.c5) :
    KeepsActs P A (VmState.haltResult ec st) := by
  unfold KeepsActs VmState.haltResult
  by_cases hec : ec = -1 ∨ ec = -2
  · rw [if_pos hec]
    rcases tryCommit_cases st with h | h
    · rw [h]
      intro _
      exact h2 hec
    · rw [h]
      exact h1
  · rw [if_neg hec]
    exact h1

theorem keepsActs_halt {P : Option Cell → Prop} {A : Cell → Cell → Prop} (ec : Int) (st : VmState)
    (h1 : st.cstate.committed = true → P (some st.cstate.c4) ∧ A st.cstate.c4 st.cstate.c5) :
    KeepsActs P A (StepResult.halt ec st) := h1

theorem keepsActs_continue {P : Option Cell → Prop} {A : Cell → Cell → Prop} (st : VmState)
    (h1 : st.cstate.committed = true → P (some st.cstate.c4) ∧ A st.cstate.c4 st.cstate.c5) :
    KeepsActs P A (StepResult.continue st) := h1

/-! ## Reading bits that `natToBits` wrote

Data given by `P` as a term (`Data.encode d`: `Cell.mkOrdinary (natToBits a 32 ++ ...) #[]`) is
read by the run as `bitsToNat` of `extract`s of that concatenation: with these lemmas and the sizes
of `natToBits` (literals) the reads reduce to the fields (`a % 2^32`, or `a` when the context bounds
it). -/

theorem extract_natToBits_empty (n k i j : Nat) (h : j ≤ i) : (natToBits n k).extract i j = #[] :=
  Array.extract_eq_empty_of_le (by omega)

theorem extract_natToBits_past (n k i j : Nat) (h : k ≤ i) : (natToBits n k).extract i j = #[] :=
  Array.extract_eq_empty_of_le (by simp [natToBits_size]; omega)

theorem extract_natToBits_all (n k j : Nat) (h : k ≤ j) : (natToBits n k).extract 0 j = natToBits n k :=
  Array.extract_eq_self_of_le (by simp [natToBits_size]; omega)

/-- The bits of a two's complement field read whole (a key of a dictionary built as
`store_int(wc, 8).store_uint(hash, 256)`, wallet v4's plugins). -/
theorem extract_twosBits_all (x : Int) (k j : Nat) (h : k ≤ j) :
    (twosBits x k).extract 0 j = twosBits x k :=
  Array.extract_eq_self_of_le (by simp [twosBits_size]; omega)

theorem readBits_mkOrdinary (b : BitString) (r : Array Cell) (p q n : Nat) :
    Slice.readBits { cell := Cell.mkOrdinary b r, bitPos := p, refPos := q } n = b.extract p (p + n) := rfl

theorem readBits_ofCell_mkOrdinary (b : BitString) (r : Array Cell) (n : Nat) :
    Slice.readBits (Slice.ofCell (Cell.mkOrdinary b r)) n = b.extract 0 n := by
  simp [Slice.readBits, Slice.ofCell, Cell.mkOrdinary]

/-! A builder made of a slice of a cell written out (`STSLICER` of the rest of the data) holds the
bits and references the slice leaves (`Slice.toCellRemaining`). The steps (`check_step`,
`check_step_simp`) write them as the cell's own (`toCellRemaining_*` below, none proved by `rfl`, so
`simp` rewrites with them by a proof): two forms of such a builder, as the branches of an `if` before
and after a step, are otherwise unified by unfolding `toCellRemaining`, and with it the bits of the
cell (`natToBits` of its fields written out as an array; wallet v5r1's `STDICT` after `STSLICER` of
its data did not end within 5·10⁹ heartbeats). -/

/-- The bits a slice of a cell written out leaves (`STSLICER` of the rest of the data, as wallet v5
writes `data_tail`): those after its position. -/
theorem toCellRemaining_bits_mkOrdinary (b : BitString) (r : Array Cell) (p q : Nat) :
    (Slice.toCellRemaining { cell := Cell.mkOrdinary b r, bitPos := p, refPos := q }).bits =
      b.extract p b.size :=
  -- `id rfl`, not `rfl`: no `@[defeq]`, so `simp` rewrites with it by a proof (`check_step`)
  id rfl

/-- The references such a slice leaves when it has read none: all of them. -/
theorem toCellRemaining_refs_mkOrdinary (b : BitString) (r : Array Cell) (p : Nat) :
    (Slice.toCellRemaining { cell := Cell.mkOrdinary b r, bitPos := p, refPos := 0 }).refs = r := by
  simp [Slice.toCellRemaining, Cell.mkOrdinary]

/-- The bits and the references of a whole cell written out, as a slice (`STSLICER` of
`first_bits` of the data, as wallet v4 writes the fields before its plugins). -/
theorem toCellRemaining_bits_ofCell_mkOrdinary (b : BitString) (r : Array Cell) :
    (Slice.ofCell (Cell.mkOrdinary b r)).toCellRemaining.bits = b := by
  simp [Slice.toCellRemaining, Slice.ofCell, Cell.mkOrdinary]

theorem toCellRemaining_refs_ofCell_mkOrdinary (b : BitString) (r : Array Cell) :
    (Slice.ofCell (Cell.mkOrdinary b r)).toCellRemaining.refs = r := by
  simp [Slice.toCellRemaining, Slice.ofCell, Cell.mkOrdinary]

/-- `CTOS` of a cell written as `Cell.mkOrdinary` (ordinary by definition). -/
@[vm_spec] theorem ctos_mkOrdinary (st : VmState) (s : Stack) (b : BitString) (r : Array Cell)
    (hs : st.stack = s.push (.cell (Cell.mkOrdinary b r))) :
    ExceptT.run (execInstr .ctos) st =
      if ({ st with stack := s }.registerCellLoad (Cell.mkOrdinary b r)).gasExhaustedNow then
        (.error .outOfGas, { st with stack := s }.registerCellLoad (Cell.mkOrdinary b r))
      else
        (.ok (), { { st with stack := s }.registerCellLoad (Cell.mkOrdinary b r) with
          stack := s.push (.slice (Slice.ofCell (Cell.mkOrdinary b r))) }) :=
  Spec.ctos st s _ hs rfl

end TvmLean.Check

namespace TvmLean

/-! ## The action list: `SENDRAWMSG` and `RAWRESERVE` actions -/

/-! ### An action list a contract walks before it sets it

A contract that takes its action list from a message and checks each node before it sets it
(wallet v5's `verify_c5_actions`: `x{0ec3c86d} SDBEGINS`, 8 bits and 2 references after the tag, down
to an empty slice) keeps, in its loop, `SafeActs node → SafeActs c`: the list `c` is safe if what is
left of it from the node `node` on is. At the start `node` is `c` (`SafeActs.walk_start`); a node
whose slice begins with the tag moves it to the node's first reference (`SafeActs.walk_sdbegins`, the
fact as the run states it); at the end of the list `c` is safe (`SafeActs.of_walk_end`,
`safe_walk_close`). -/

/-- At the start of the walk the node is the list. -/
theorem SafeActs.walk_start (c : Cell) : SafeActs c → SafeActs c := id

/-- A node whose slice begins with the tag of `action_send_msg` (`x{0ec3c86d} SDBEGINS`, as the run
states it): the walk goes on at its first reference. -/
theorem SafeActs.walk_sdbegins {c node : Cell} (h : SafeActs node → SafeActs c)
    (htag : min 32 #[false, false, false, false, true, true, true, false, true, true, false, false, false,
        false, true, true, true, true, false, false, true, false, false, false, false, true, true, false, true,
        true, false, true].size ≤ node.bits.size ∧
      (Slice.ofCell node).readBits (min 32 #[false, false, false, false, true, true, true, false, true, true, false, false, false,
        false, true, true, true, true, false, false, true, false, false, false, false, true, true, false, true,
        true, false, true].size) =
        #[false, false, false, false, true, true, true, false, true, true, false, false, false,
        false, true, true, true, true, false, false, true, false, false, false, false, true, true, false, true,
        true, false, true]) :
    SafeActs node.refs[0]! → SafeActs c := fun h' => h (SafeActs.sendTag (by
      have h2 := htag.2
      simp only [Slice.readBits, Slice.ofCell, List.size_toArray, List.length_cons, List.length_nil,
        Nat.zero_add, Nat.reduceAdd, Nat.min_self] at h2
      rw [h2]
      decide) h')

/-- `SafeActs.walk_sdbegins` with the fact of the tag as the step of `SDBEGINS` states it (the spec
`sdBeginsConst`, TvmLean/Proofs/Exec/Spec/CellCut.lean): the bits read from the node equal to those
the constant slice of the code reads (`pref.readBits 32`, the slice a literal). -/
theorem SafeActs.walk_sdbegins_const {c node : Cell} (h : SafeActs node → SafeActs c)
    (htag : min 32 #[false, false, false, false, true, true, true, false, true, true, false, false, false,
        false, true, true, true, true, false, false, true, false, false, false, false, true, true, false, true,
        true, false, true].size ≤ Array.size node.bits ∧
      (Slice.ofCell node).readBits (min 32 #[false, false, false, false, true, true, true, false, true, true, false, false, false,
        false, true, true, true, true, false, false, true, false, false, false, false, true, true, false, true,
        true, false, true].size) =
        Slice.readBits (⟨⟨#[false, false, false, false, true, true, true, false, true, true, false, false, false,
          false, true, true, true, true, false, false, true, false, false, false, false, true, true, false,
          true, true, false, true], #[], false, 0⟩, 0, 0⟩ : Slice) 32) :
    SafeActs node.refs[0]! → SafeActs c :=
  SafeActs.walk_sdbegins h ⟨htag.1, by rw [htag.2]; decide⟩

/-- `SafeActs node → SafeActs c` from the hypotheses of a walk: one of them, or a node checked
(`SafeActs.walk_sdbegins`, `SafeActs.walk_sdbegins_const`) after one of them, the run having gone
through iterations of the walk. -/
syntax "safe_walk_close" (num)? : tactic
macro_rules
  | `(tactic| safe_walk_close) => `(tactic| safe_walk_close 6)
  | `(tactic| safe_walk_close $n:num) => do
    -- at most `n` nodes: each lemma leaves a goal of its own form, so without a bound an action list that
    -- is no walk is walked for ever
    if n.getNat == 0 then `(tactic| assumption) else
    let m := Lean.quote (n.getNat - 1)
    `(tactic| first
      | assumption
      | (apply SafeActs.walk_sdbegins_const <;> first | assumption | safe_walk_close $m)
      | (apply SafeActs.walk_sdbegins <;> first | assumption | safe_walk_close $m))

/-- `SafeActs c5`: the empty list, a hypothesis, or `SENDRAWMSG`/`RAWRESERVE` actions added to one.
First at reducible transparency, the actions as `OutAction.sendMsg`/`OutAction.reserve` terms (else
`exact SafeActs.empty` on `OutAction.reserve 0 0 Cell.empty` unfolds both cells, for long), then at
the default one; last a list the code walked to its end (`SafeActs.of_walk_end`: the end of the
list at a node, from the hypotheses, and `SafeActs node → SafeActs c5` by `safe_walk_close`). -/
syntax "safe_acts_close" : tactic
macro_rules
  | `(tactic| safe_acts_close) => `(tactic| first
      | with_reducible exact SafeActs.empty
      | with_reducible assumption
      | (with_reducible refine SafeActs.send _ _ ?_; safe_acts_close)
      | (with_reducible refine SafeActs.reserve _ _ ?_; safe_acts_close)
      | exact SafeActs.empty
      | assumption
      | (refine SafeActs.send _ _ ?_; safe_acts_close)
      | (refine SafeActs.reserve _ _ ?_; safe_acts_close)
      | (apply SafeActs.of_walk_end <;> first | assumption | safe_walk_close))

/-- `vm_c5_close` (the invariant of `c5` at a loop head of `vm_loop_c5`) for `SafeActs`. -/
macro_rules
  | `(tactic| vm_c5_close) => `(tactic| safe_acts_close)

/-- `Acts K c5` (TvmLean/Proofs/Tx/Acts.lean): the empty list, a hypothesis (of `Acts` or `SafeActs`),
or an action added to one, first at reducible transparency (the actions as the specifications write
them, `OutAction.*`), then at the default one; the condition `K` of the code of each `SETCODE` is
left as a goal. -/
syntax "acts_close" : tactic
macro_rules
  | `(tactic| acts_close) => `(tactic| first
      | with_reducible exact Acts.empty
      | with_reducible assumption
      | with_reducible exact SafeActs.acts (by with_reducible assumption)
      | (with_reducible refine Acts.send _ _ ?_; acts_close)
      | (with_reducible refine Acts.reserve _ _ ?_; acts_close)
      | (with_reducible refine Acts.reserveExtra _ _ _ ?_; acts_close)
      | (with_reducible refine Acts.setCode _ ?_ ?_; acts_close)
      | (with_reducible refine Acts.setLibCode _ _ ?_; acts_close)
      | (with_reducible refine Acts.changeLib _ _ ?_; acts_close)
      | exact Acts.empty
      | (refine Acts.send _ _ ?_; acts_close)
      | (refine Acts.reserve _ _ ?_; acts_close)
      | (refine Acts.reserveExtra _ _ _ ?_; acts_close)
      | (refine Acts.setCode _ ?_ ?_; acts_close)
      | (refine Acts.setLibCode _ _ ?_; acts_close)
      | (refine Acts.changeLib _ _ ?_; acts_close))

/-- The action list of a path that commits (`commitPath`): `SafeActs` by `safe_acts_close`, `Acts K`
by `acts_close` (which leaves the conditions `K` of the codes). -/
syntax "check_acts_close" : tactic
macro_rules
  | `(tactic| check_acts_close) => `(tactic| first | safe_acts_close | acts_close)

end TvmLean

namespace TvmLean.Check

open Lean Meta Elab Tactic

register_option check.debug : Bool := {
  defValue := false
  descr := "log what `check_paths` and `check_finish` (TvmLean/Proofs/Check/Tactic.lean) make of each \
    end of a path"
}

register_option check.progress : Bool := {
  defValue := false
  descr := "print each step of `check_paths` (TvmLean/Proofs/Check/Tactic.lean) to the standard error \
    (`/dev/stderr`) as it goes: the paths open, the code position, the time"
}

/-- The time the parts of the steps took (`timed`): the count and the nanoseconds of each. -/
initialize partTimes : IO.Ref (Std.HashMap String (Nat × Nat)) ← IO.mkRef {}

/-- `m`, its time added to that of the part `part` (`partTimes`), which `check_paths` reports at its end
with `check.progress`. -/
def timed {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] {α : Type} (part : String) (x : m α) : m α := do
  let t0 ← (IO.monoNanosNow : BaseIO Nat)
  let r ← x
  let dt := (← (IO.monoNanosNow : BaseIO Nat)) - t0
  (partTimes.modify fun t => t.alter part fun v => some (((v.getD (0, 0)).1 + 1, (v.getD (0, 0)).2 + dt)) : BaseIO Unit)
  return r

/-! ## Taking the invariant apart -/

/-- The hypothesis `h` with its type's head definition unfolded if it is one of `names`. -/
def unfoldHead? (ty : Expr) (names : Array Name) : MetaM (Option Expr) := do
  let ty ← whnfR (← instantiateMVars ty)
  let .const n _ := ty.getAppFn | return none
  unless names.contains n do return none
  let some ty' ← unfoldDefinition? ty | return none
  return some ty'.headBeta

/-- One step of taking the hypotheses apart: a hypothesis `∃`/`∧` split, an equation of a variable
substituted, `some a = some b` made `a = b`, a definition of `names` unfolded. -/
def destructStep (g : MVarId) (names : Array Name) (skip : Array FVarId) : MetaM (Option MVarId) :=
  g.withContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail || skip.contains d.fvarId then continue
    let ty ← instantiateMVars d.type
    unless ← isProp ty do continue
    if let some ty' ← unfoldHead? ty names then
      return some (← g.replaceLocalDeclDefEq d.fvarId ty')
    let ty ← whnfR ty
    if ty.isAppOfArity ``Exists 2 || ty.isAppOfArity ``And 2 then
      -- the parts named for the report: the witness by its binder (`∃ d, ...`: `d`), facts `h`
      let names := match ty.getArg! 1 with
        | .lam n _ _ _ => if ty.isAppOfArity ``Exists 2 then [n.eraseMacroScopes, `h] else [`h, `h]
        | _ => [`h, `h]
      let gs ← g.cases d.fvarId #[{ varNames := names }]
      let some sg := gs[0]? | return none
      return some sg.mvarId
    if let some (_, a, b) := ty.eq? then
      let mut canSubst := false
      if a.isFVar then canSubst := !(← exprDependsOn b a.fvarId!)
      if !canSubst && b.isFVar then canSubst := !(← exprDependsOn a b.fvarId!)
      if canSubst then
        try return some (← subst g d.fvarId) catch _ => pure ()
      let a' ← whnfR a
      let b' ← whnfR b
      if a'.isAppOfArity ``Option.some 2 && b'.isAppOfArity ``Option.some 2 then
        let pf ← mkAppM ``Option.some.inj #[d.toExpr]
        let (_, g') ← (← g.assert d.userName (← inferType pf) pf).intro1P
        return some (← g'.clear d.fvarId)
    if ty.isConstOf ``True then
      return some (← g.clear d.fvarId)
  return none

/-- Whether `c` is a definition of the module being checked: one of the invariant's file. -/
def isUserDef (env : Environment) (c : Name) : Bool :=
  (env.getModuleIdxFor? c).isNone && (env.find? c matches some (.defnInfo _))

/-- The hypotheses of a loop invariant of the user taken apart (`destructStep`, the definitions of
`names` and the predicates of the invariant's file unfolded): an entry `x = Value.int (.num n)` substituted, so that the run reads it; a
disjunction among the hypotheses not in `old` split into its cases (a goal each). -/
def destructUser (g : MVarId) (names : Array Name) (old : Array FVarId) :
    (fuel : Nat := 16) → MetaM (List MVarId)
  | 0 => pure [g]
  | fuel + 1 => do
    let mut g := g
    let mut names := names
    for _ in [0:500] do
      match ← destructStep g names #[] with
      | some g' => g := g'
      | none =>
        -- a predicate of the invariant's file on what the loop may change (`Queries (some c)`)
        let more ← g.withContext do
          let mut more := #[]
          for d in ← getLCtx do
            if d.isImplementationDetail || old.contains d.fvarId then continue
            let .const c _ := (← instantiateMVars d.type).getAppFn | continue
            if isUserDef (← getEnv) c && !names.contains c && (← isProp d.type) then more := more.push c
          return more
        if more.isEmpty then break
        names := names ++ more
    let orH ← g.withContext do
      let mut r : Option FVarId := none
      for d in ← getLCtx do
        if d.isImplementationDetail || old.contains d.fvarId then continue
        if (← whnfR (← instantiateMVars d.type)).isAppOfArity ``Or 2 then
          r := some d.fvarId
          break
      pure r
    let some h := orH | return [g]
    let subs ← g.cases h
    let mut out := []
    for sg in subs do
      out := out ++ (← destructUser sg.mvarId names old fuel)
    return out

/-! ## The position in the code -/

/-- A cell of the code written `C.refs[i]!.refs[j]!...`: the constant `C` and the path `[i, j, ...]`
(at most `depth` references deep). -/
def cellPath? (e : Expr) : (depth : Nat := 64) → MetaM (Option (Name × List Nat))
  | 0 => pure none
  | depth + 1 => do
    if let .const n _ := e then return some (n, [])
    if e.isAppOfArity ``getElem! 8 then
      let xs := e.getArg! 6
      let i ← whnfR (e.getArg! 7)
      let some k := i.rawNatLit? <|> i.nat? | return none
      if xs.isAppOfArity ``Cell.refs 1 then
        let some (n, p) ← cellPath? xs.appArg! depth | return none
        return some (n, p ++ [k])
    return none

/-- The tag of a goal that notes the code position `(root, path, bit, refs)` of the step. -/
def posTag (root : String) (path : List Nat) (bit refs : Nat) : Name :=
  Name.mkStr (Name.mkStr .anonymous "vmpos") s!"{root}|{",".intercalate (path.map toString)}|{bit}|{refs}"

/-- The instruction at the slice `sl` of the code, described. -/
def instrAt (sl : Slice) : String :=
  if sl.bitsRemaining == 0 then
    if sl.refsRemaining == 0 then "the implicit RET at the end of the cell" else "the implicit JMPREF"
  else
    match decodeCp0WithBits sl with
    | .ok (i, _, _) => toString i
    | .error _ => "(no instruction decodes there)"

/-- `check_mark_pos`: notes in the goal's tag the code position the run in the goal is about to
run (the current continuation's slice), for the report of a path that is not proved. -/
elab "check_mark_pos" : tactic => withMainContext do
  let g ← getMainGoal
  let some st := Exec.runState? (← instantiateMVars (← g.getType)) | return
  let cc ← whnfCore (← whnfR (← mkAppM ``VmState.cc #[st]))
  unless cc.isAppOfArity ``Continuation.ordinary 4 do return
  let code ← whnfR (cc.getArg! 0)
  unless code.isAppOfArity ``Slice.mk 3 do return
  let bit ← whnfR (code.getArg! 1)
  let refs ← whnfR (code.getArg! 2)
  let some b := bit.rawNatLit? <|> bit.nat? | return
  let some r := refs.rawNatLit? <|> refs.nat? | return
  match ← cellPath? (code.getArg! 0) with
  | some (root, path) => g.setTag (posTag (toString root) path b r)
  | none =>
    -- the code of a `PUSHCONT`, a cell the decoder made: the tag keeps the instruction, as the cell
    -- has no place in the code to decode it from again
    let mut instr := ""
    if Exec.isClosed code then
      try instr := instrAt (← codeValue code) catch _ => pure ()
    g.setTag (posTag ("_" ++ instr.replace "|" "/") [] b r)

/-- The code positions described (`describePos`), by their tags. -/
initialize describedPos : IO.Ref (Std.HashMap Name String) ← IO.mkRef {}

/-- The code position noted in a tag (`posTag`), described: the cell, the bit and the instruction
there. -/
def describePos (tag : Name) : MetaM String := do
  if let some s := (← describedPos.get)[tag]? then return s
  let s ← describe
  describedPos.modify (·.insert tag s)
  return s
where describe : MetaM String := do
  let comps := tag.components.filterMap fun c =>
    match c with
    | .str _ s => if s.contains '|' then some s else none
    | _ => none
  let some s := comps.getLast? | return "(unknown)"
  let parts := s.splitOn "|"
  let [rootS, pathS, bitS, refsS] := parts | return s
  let path := (pathS.splitOn ",").filterMap String.toNat?
  let some bit := bitS.toNat? | return s
  let some refs := refsS.toNat? | return s
  if rootS.startsWith "_" then
    return s!"a continuation of the code (PUSHCONT), bit {bit}: {rootS.drop 1}"
  let root := rootS.toName
  let cellDesc := rootS ++ String.join (path.map fun k => s!".refs[{k}]!")
  let mut instr := ""
  try
    let mut e := mkConst root
    for k in path do
      e ← mkAppOptM ``getElem! #[none, none, none, none, none, none, ← mkAppM ``Cell.refs #[e], mkNatLit k]
    instr := instrAt (← codeValue (mkApp3 (mkConst ``Slice.mk) e (mkNatLit bit) (mkNatLit refs)))
  catch _ => pure ()
  return s!"cell {cellDesc}, bit {bit}: {instr}"

/-! ## The run -/

/-- `check_loop_close`: the run is back at the head of a loop of `vm_loop_c5`: by its hypothesis
`ih` (the latest that applies, for a loop inside a loop). -/
elab "check_loop_close" : tactic => withMainContext do
  let g ← getMainGoal
  -- the end of a path is no loop head (and `apply` would try to unfold its result into a run)
  let t ← instantiateMVars (← g.getType)
  unless (t.find? fun x => x.isAppOfArity ``VmState.runWith 3 || x.isAppOfArity ``VmState.runCont 3).isSome do
    throwError "check_loop_close: not a run"
  let ihs := (← getLCtx).foldl (init := #[]) fun acc d =>
    if d.userName == `ih && !d.isImplementationDetail then acc.push d.fvarId else acc
  for ih in ihs.reverse do
    let s ← saveState
    try
      let gs ← g.apply (mkFVar ih)
      let mut rest := #[]
      for g' in gs do
        if ← g'.isAssigned then continue
        let ty ← whnfR (← instantiateMVars (← g'.getType))
        if ty.isAppOf ``LE.le then
          let r ← Tactic.run g' (evalTactic (← `(tactic| omega)))
          unless r.isEmpty do throwError "check_loop_close: the fuel"
        else if ty.isAppOf ``Exists then
          Exec.solveInvC5 g'
        else rest := rest.push g'
      replaceMainGoal rest.toList
      return
    catch _ => s.restore
  throwError "check_loop_close: no loop head to close"

/-- The simp lemmas of every step of `check_run` besides those of `vm_step`: those of `wallet_run`
(the dispatch, the bounds of slices, a step whatever `max_library_loads` is, `ACCEPT` for any gas
maximum), the fresh instances of `if`, the reading of bits written by `natToBits`; the loads of
cells the run does not know named (`havocLoads`, TvmLean/Proofs/Check/Unknown.lean), stacks and
ranges written out, calls with and without arguments (`callArgsUnfold`), the continuations of the
`*BRK` loops and of `TRY` with the registers they define (`VmState.c1Envelope`,
`Continuation.defineC0`, ...); an `if` whose condition simp decides reduced before its branches are
simplified (`↓ reduceIte`): `VM.extract_push` of a slice of a stack leaves an `if` whose branches
hold slices of the stack below, which would be simplified, both, at every depth; and those of the
`simp` set `check_run_simp` (TvmLean/Proofs/Check/Attr.lean). -/
syntax "check_step" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic
macro_rules
  | `(tactic| check_step [$args,*]) => `(tactic| vm_step [Spec.dictJump, Slice.haveBits,
      Slice.advanceBits, ↓ VmState.stepWith_finish, VmState.stepFinish_continue,
      VmState.stepFinish_halt, VmState.stepFinish_ite, VmState.stepFinish_dite,
      GasLimits.changeLimit_infty_min, TvmLean.Exec.iteFreshInst, TvmLean.Exec.diteFreshInst,
      Array.extract_append, Array.size_append, natToBits_size, Array.append_empty, Array.empty_append,
      extract_natToBits_empty, extract_natToBits_past, extract_natToBits_all, readBits_mkOrdinary,
      twosBits_size, extract_twosBits_all,
      toCellRemaining_bits_mkOrdinary, toCellRemaining_refs_mkOrdinary,
      toCellRemaining_bits_ofCell_mkOrdinary, toCellRemaining_refs_ofCell_mkOrdinary,
      readBits_ofCell_mkOrdinary, bitsToNat_natToBits, Nat.mod_eq_of_lt, Exec.toNat_natCast_add_one_eq,
      Option.getD_some, Option.getD_none, VmState.retCont, havocLoads, havocCellLoads,
      havocLoadsM, havocLoadListM, Havoc.run_loadsM, havocStop,
      ↓ VM.forIn_registerCellLoad, Array.append_push, Array.take_eq_extract,
      stackChainExtract, arrayLitExtract, arrayLitGetElem, Std.Range.forIn_eq_forIn_range', Std.Range.size, listRangeLit,
      List.forIn_cons, List.forIn_nil, VmState.callTo, VmState.callToWithFrame,
      cdata_callFrame_identity, callArgsUnfold, VmState.consumeStackGas, VmState.c1Envelope,
      Continuation.defineC0, Continuation.defineC1, Continuation.defineC2, Continuation.forceCdata,
      ↓ excnoToIntStop, nearestWalk_none, minMaxWalk_none,
      deleteWalk_none, Spec.dictLookupWithCells_none, ↓ reduceIte, ↓ reduceDIte, Nat.reduceAnd,
      check_run_simp, $args,*])

/-- `vm_step_simp` with the lemmas of `check_step` (a run whose step is written out, after a split). -/
syntax "check_step_simp" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic
macro_rules
  | `(tactic| check_step_simp [$args,*]) => `(tactic| vm_step_simp [Spec.dictJump, Slice.haveBits,
      Slice.advanceBits, ↓ VmState.stepWith_finish, VmState.stepFinish_continue,
      VmState.stepFinish_halt, VmState.stepFinish_ite, VmState.stepFinish_dite,
      GasLimits.changeLimit_infty_min, TvmLean.Exec.iteFreshInst, TvmLean.Exec.diteFreshInst,
      Array.extract_append, Array.size_append, natToBits_size, Array.append_empty, Array.empty_append,
      extract_natToBits_empty, extract_natToBits_past, extract_natToBits_all, readBits_mkOrdinary,
      twosBits_size, extract_twosBits_all,
      toCellRemaining_bits_mkOrdinary, toCellRemaining_refs_mkOrdinary,
      toCellRemaining_bits_ofCell_mkOrdinary, toCellRemaining_refs_ofCell_mkOrdinary,
      readBits_ofCell_mkOrdinary, bitsToNat_natToBits, Nat.mod_eq_of_lt, Exec.toNat_natCast_add_one_eq,
      Option.getD_some, Option.getD_none, VmState.retCont, havocLoads, havocCellLoads,
      havocLoadsM, havocLoadListM, Havoc.run_loadsM, havocStop,
      ↓ VM.forIn_registerCellLoad, Array.append_push, Array.take_eq_extract,
      stackChainExtract, arrayLitExtract, arrayLitGetElem, Std.Range.forIn_eq_forIn_range', Std.Range.size, listRangeLit,
      List.forIn_cons, List.forIn_nil, VmState.callTo, VmState.callToWithFrame,
      cdata_callFrame_identity, callArgsUnfold, VmState.consumeStackGas, VmState.c1Envelope,
      Continuation.defineC0, Continuation.defineC1, Continuation.defineC2, Continuation.forceCdata,
      ↓ excnoToIntStop, nearestWalk_none, minMaxWalk_none,
      deleteWalk_none, Spec.dictLookupWithCells_none, ↓ reduceIte, ↓ reduceDIte, Nat.reduceAnd,
      check_run_simp, $args,*])

/-- The goal `g` (target `t`) with the `if` `e` of its target (`ite c a b` or `dite c a b`) replaced
by its branch, given `h : c` (`pos`) or `h : ¬c`: the occurrences of `e` abstracted (`kabstract`),
the branch put in their place, the equation of the branch (`if_pos`, `dif_neg`, ...) carried by
`congrArg` — no `simp` over the whole goal, whose run state may be large. -/
def rewriteIte (g : MVarId) (t e : Expr) (h : Expr) (pos : Bool) : MetaM MVarId := g.withContext do
  let isDite := e.isAppOfArity ``dite 5
  let α := e.getArg! 0
  let c := e.getArg! 1
  let inst := e.getArg! 2
  let a := e.getArg! 3
  let b := e.getArg! 4
  let (lemma, branch) :=
    if isDite then
      if pos then (``dif_pos, (mkApp a h).headBeta) else (``dif_neg, (mkApp b h).headBeta)
    else if pos then (``if_pos, a) else (``if_neg, b)
  let eq ← mkAppOptM lemma #[c, inst, h, α, a, b]
  -- reducible: an `if` with another condition is not unfolded to its `Decidable` instance, whose
  -- evaluation on symbolic bits may take seconds each
  let abst ← withReducible (kabstract t e)
  unless abst.hasLooseBVars do throwError "check_split: the `if` is not in the goal"
  let motive := Expr.lam `x α abst .default
  let t' := abst.instantiate1 branch
  let g' ← mkFreshExprSyntheticOpaqueMVar t' (← g.getTag)
  let pf ← mkAppM ``congrArg #[motive, eq]
  g.assign (mkApp4 (mkConst ``Eq.mpr [levelZero]) t t' pf g')
  return g'.mvarId!

/-- `check_split`: `vm_split` (TvmLean/Proofs/Exec/Tactic.lean) for an `if` of the goal by `rewriteIte`
instead of `split` and `simp`, whose time grows with the whole goal: the condition decided by the
hypotheses as they stand (`decideByHyps`, TvmLean/Proofs/Check/Conds.lean), else by linear
arithmetic from the context (`assertByOmega?`, with the bounds of the load gas), or the goal split
on it (`byCasesDec` with the `if`'s own instance), each branch with its hypothesis `h`; a check of
the gas split at once, its condition not kept. A `match`, or a condition made of `True` and
`False`, by `vm_split`. -/
elab "check_split" : tactic => do
  -- a condition the path has decided already
  let decided ← withMainContext do
    let g ← getMainGoal
    let t ← instantiateMVars (← g.getType)
    let some e ← findSplit? t | throwError "check_split: no `if` or `match` to split"
    unless e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 do return false
    let c := e.getArg! 1
    unless c.hasFVar do return false
    let some (b, h) ← decideByHyps c | return false
    replaceMainGoal [← rewriteIte g t e h b]
    return true
  if decided then return
  evalTactic (← `(tactic| vm_load_bounds))
  withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some e ← findSplit? t | throwError "check_split: no `if` or `match` to split"
  let isIf := e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5
  let c := if isIf then e.getArg! 1 else mkConst ``True
  let viaVmSplit := !isIf || c.isConstOf ``True || c.isConstOf ``False ||
    (!c.hasFVar && !c.hasMVar && (c.find? fun x => x.isAppOf ``True || x.isAppOf ``False).isSome)
  -- with `check.debug` and `check.progress`: what every split is on (path statistics)
  if check.debug.get (← getOptions) && check.progress.get (← getOptions) then
    let what ← g.withContext (ppExpr (if isIf then c else e))
    let h ← IO.FS.Handle.mk "/dev/stderr" .append
    h.putStrLn s!"[check]   split-on {if isIf then "if" else "match"}: {(toString what).replace "\n" " " |>.take 500}"
    h.flush
  if viaVmSplit then
    evalTactic (← `(tactic| vm_split))
    -- with `check.debug`, what a split into many paths was on
    if check.debug.get (← getOptions) then
      let n := (← getGoals).length
      if n > 4 && check.progress.get (← getOptions) then
        let h ← IO.FS.Handle.mk "/dev/stderr" .append
        h.putStrLn s!"[check]   check_split: {n} paths from {(toString (← g.withContext (ppExpr e))).take 600}"
        h.flush
    return
  -- a check of the gas (its terms wrap around as `long long`, `int64Wrap`): split without `omega`
  -- (whose work on the wrapped terms is large), the condition not kept. No end of a path depends on
  -- the gas, and a branch out of gas ends its path at once, whether the context rules it out or not
  if (c.find? fun x => x.isAppOf ``GasLimits.gasRemaining || x.isAppOf ``cellLoadGas ||
      x.isAppOf ``int64Wrap).isSome then
    let (sPos, sNeg) ← g.byCasesDec c (e.getArg! 2) `h
    let gPos ← sPos.mvarId.withContext (rewriteIte sPos.mvarId t e (mkFVar sPos.fvarId) true)
    let gNeg ← sNeg.mvarId.withContext (rewriteIte sNeg.mvarId t e (mkFVar sNeg.fvarId) false)
    replaceMainGoal [← gPos.tryClear sPos.fvarId, ← gNeg.tryClear sNeg.fvarId]
    return
  -- the numbers of exceptions the run does not know are in `0..15` (`excnoBounds`)
  let g ← excnoBounds g c
  -- decided by a hypothesis, or by linear arithmetic from the hypotheses linked with it and the bounds of the
  -- numbers read from bits in it (`omega` with the whole context, twice for each split, takes most of a split)
  let decided? ← g.withContext do
    if let some d ← decideByHyps c then return some d
    unless (c.find? fun x => isArith x 1).isSome do return none
    let more := (← Exec.readBitsBounds c).map (·.1)
    if let some h ← omegaLinked? (mkNot c) more then return some (false, h)
    if let some h ← omegaLinked? c more then return some (true, h)
    return none
  if let some (b, h) := decided? then
    replaceMainGoal [← g.withContext (rewriteIte g t e h b)]
    return
  let (sPos, sNeg) ← g.byCasesDec c (e.getArg! 2) `h
  let gPos ← sPos.mvarId.withContext (rewriteIte sPos.mvarId t e (mkFVar sPos.fvarId) true)
  let gNeg ← sNeg.mvarId.withContext (rewriteIte sNeg.mvarId t e (mkFVar sNeg.fvarId) false)
  -- the condition as a hypothesis with its projections and matches of states written out reduced
  -- (`(VmState.mk …).globalVersion`): small for the `omega` of later steps
  let hId := mkIdent `h
  let small (g : MVarId) : TacticM MVarId := do
    let r ← Tactic.run g (evalTactic (← `(tactic| try dsimp only at $hId:ident)))
    return r.headD g
  replaceMainGoal [← small gPos, ← small gNeg]

/-- `check_extra_step [hints]`: steps that modules imported after this one add (`macro_rules`, e.g.
TvmLean/Proofs/Check/Framed.lean: instructions on cells the run does not know), tried first by
`check_one_step`; none here (it fails). -/
syntax "check_extra_step" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic

/-- `check_fast_step [hints]`: the step of the run by the specification of its instruction and one theorem
for the rest of it (its elaborator: TvmLean/Proofs/Check/FastStep.lean; it fails without that module,
and `check_step` takes the step). -/
syntax (name := checkFastStep) "check_fast_step" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic

/-- `check_rule_close [hints]`: closes the rules on the transaction at the end of a path (`commitPath`,
`RunsRule`), or leaves the parts it does not show, their tags the names of the rules (its elaborator:
TvmLean/Proofs/Check/Rules.lean). -/
syntax (name := checkRuleClose) "check_rule_close" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic

/-- `check_data_close [hints]`: one more way to close a part of the data that `closeData` left, tried in a run with
rules only (`commitPath`; its elaborator, a theorem among the hints with its hypotheses from the path:
TvmLean/Proofs/Check/Rules.lean). -/
syntax (name := checkDataClose) "check_data_close" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic

/-- A loop invariant of the user: the number `k` of top stack entries it is about and the property
`P` of them (`check_loop_user`, TvmLean/Proofs/Check/Loops.lean). -/
syntax checkLoopInv := " (" &"loop" num " := " term ")"

/-- `check_loop_any [hints] (loop k := P)*`: the loop rule with the first loop invariant of the user
that holds at the loop head, else that of `check_loop` (its elaborator: TvmLean/Proofs/Check/Loops.lean). -/
syntax (name := checkLoopAny) "check_loop_any" " [" Lean.Parser.Tactic.simpArg,* "]" (checkLoopInv)* :
  tactic

/-- `check_loop_given [hints] (loop k := P)*`: the loop rule with the first loop invariant of the user that
holds at the loop head; fails if none does (TvmLean/Proofs/Check/Loops.lean). -/
syntax (name := checkLoopGiven) "check_loop_given" " [" Lean.Parser.Tactic.simpArg,* "]" (checkLoopInv)* :
  tactic

/-- `check_loop_close_user [hints]`: a path back at the head of a loop with an invariant of the user
closed by the loop's hypothesis (its elaborator: TvmLean/Proofs/Check/Loops.lean). -/
syntax (name := checkLoopCloseUser) "check_loop_close_user" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic

/-- Fails unless the run in the goal is at a loop head (`VmState.atLoopHead`, where
`vm_not_at_loop_head` fails). The loop rule applies to any state (its invariant says of the state only
what an iteration may change), so without this a step that failed for any reason would go on from
the rule's arbitrary top stack entry, and the path be reported far from the step that failed. -/
macro "check_at_loop_head" : tactic => `(tactic| (vm_has_run; fail_if_success vm_not_at_loop_head))

/-- `check_one_step [hints] (loop k := P)*`: one step of the exploration of the paths of a run: the
steps other modules add (`check_extra_step`), the loads of cells the run does not know replaced by
their outcomes (`check_havoc`, `check_step_finish`, TvmLean/Proofs/Check/Unknown.lean), the first
`if` of the goal decided or split (`vm_split`, a branch with contradicting conditions closed, what
the map of a dictionary says of a walk split on added: `check_dict_facts`), a step of the run
(`check_step`, the code position noted), a fuel that is a variable split, the loop rule at a loop
head (`check_loop_any` with the loop invariants of the user, else `check_loop`: `SafeActs` of `c5`;
then a step into the loop), a path back at a loop head closed by its hypothesis
(`check_loop_close`, `check_loop_close_user`). Fails on the end of a path. -/
syntax "check_one_step" " [" Lean.Parser.Tactic.simpArg,* "]" (checkLoopInv)* : tactic
macro_rules
  | `(tactic| check_one_step [$args,*] $loops:checkLoopInv*) => `(tactic| set_option maxRecDepth 100000 in first
      | check_extra_step [$args,*]
      | check_havoc
      | check_step_finish
      | (check_split <;> (try vm_prune_cheap) <;> (try check_dict_facts))
      | check_fast_step [$args,*]
      | (vm_not_at_loop_head; check_mark_pos; check_step [$args,*])
      | (vm_not_at_loop_head; vm_fuel <;> try simp only [VmState.runWith_zero, ↓ excnoToIntStop, Excno.toInt])
      | (vm_has_run; check_step_simp [$args,*])
      | check_loop_close
      | check_loop_close_user [$args,*]
      | (check_at_loop_head; check_mark_pos; (first | check_loop_any [$args,*] $loops* | check_loop) <;>
          first
            | (simp only [VmState.runWith_zero, ↓ excnoToIntStop, Excno.toInt]; done)
            | simp only [VmState.runWith_zero, ↓ excnoToIntStop, Excno.toInt]
            | check_step [$args,*]))

/-- `check_run [hints]`: every path of the run in the goal, to its end (`check_one_step` as long as
it applies). -/
syntax "check_run" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic
macro_rules
  | `(tactic| check_run [$args,*]) => `(tactic| repeat' check_one_step [$args,*])

/-! ## The ends of the paths -/

/-- The parts of `Keeps P r` (or `KeepsActs P A r`, `MapsTo κ Q r`): `P` (or `Q`) and `r`. -/
def keepsParts? (t : Expr) : MetaM (Option (Expr × Expr)) := do
  -- (after the cases of a value the goal may be a function applied to the case's equations)
  let t := (← instantiateMVars t).consumeMData.headBeta
  if t.isAppOfArity ``KeepsActs 3 then return some (t.getArg! 0, t.getArg! 2)
  if t.isAppOfArity ``MapsTo 3 then return some (t.getArg! 1, t.getArg! 2)
  unless t.isAppOfArity ``Keeps 2 do return none
  return some (t.getArg! 0, t.getArg! 1)

/-- Projections of a structure written out, reduced (`st.regs.c4` as the term of the field), with
no other reduction of the field (at most `depth` projections deep). -/
def projTerm (e : Expr) : (depth : Nat := 64) → MetaM Expr
  | 0 => pure e
  | depth + 1 => do
    let e := e.headBeta
    let .const f _ := e.getAppFn | return e
    let some info ← getProjectionFnInfo? f | return e
    let args := e.getAppArgs
    unless args.size == info.numParams + 1 do return e
    let s ← whnfCore (← projTerm args[info.numParams]! depth)
    if s.isAppOf info.ctorName && s.getAppNumArgs > info.numParams + info.i then
      return ← projTerm (s.getArg! (info.numParams + info.i)) depth
    return mkAppN e.getAppFn (args.set! info.numParams s)

/-- `e` with the projections of constructor applications reduced (`(Data.mk a b).b` as `b`): the
parts of a witness that `checkExists` made, as plain unknowns. -/
def reduceCtorProjs (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun x => do
    if let .proj _ i s := x then
      if let .const c _ := s.getAppFn then
        if let some (.ctorInfo cv) := (← getEnv).find? c then
          if s.getAppNumArgs > cv.numParams + i then return .done (s.getArg! (cv.numParams + i))
      return .continue
    let .const f _ := x.getAppFn | return .continue
    let some info ← getProjectionFnInfo? f | return .continue
    let args := x.getAppArgs
    unless args.size == info.numParams + 1 do return .continue
    let s := args[info.numParams]!
    if s.isAppOf info.ctorName && s.getAppNumArgs > info.numParams + info.i then
      return .done (s.getArg! (info.numParams + info.i))
    return .continue)
/-- `e` with every projection of a structure written as its constructor reduced to the field
(`projTerm`): the body of an `∃` with a constructor on new unknowns as its witness
(`checkExists`), whose fields then unify one by one (unreduced, `d.f =?= ⟨?a, ?b⟩.f` unifies the
arguments of the projections, `d =?= ⟨?a, ?b⟩`, and so every field with `d`'s). -/
def reduceProjCtors (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun s => return .done (← projTerm s))

/-- Finds the witnesses of `∃ x, ...` by unification: a witness of a structure type is its
constructor on new unknowns, the equations among the parts (`∧`) solved by unification
(reducible) first; of a disjunction the first case whose equations of data (not numbers) all unify.
Returns the parts left. -/
def checkExists (g : MVarId) : (depth : Nat := 256) → MetaM (List MVarId)
  | 0 => pure [g]
  | depth + 1 => g.withContext do
    let ty ← whnfR (← instantiateMVars (← g.getType))
    if ty.isAppOfArity ``Exists 2 then
      let α := ty.getArg! 0
      let p := ty.getArg! 1
      -- an unknown first (a cell, a value the equations give whole, a structure the data still
      -- holds: `d.f =?= ?d.f` assigns `?d := d`); a structure's constructor on unknowns when the
      -- equations of data are not all solved that way
      let s ← saveState
      let w ← mkFreshExprMVar α
      let g' ← mkFreshExprSyntheticOpaqueMVar (mkApp p w).headBeta (← g.getTag)
      let r ← checkExists g'.mvarId! depth
      let ctor ← mkWitness α
      if ctor.isMVar || (!(← instantiateMVars w).isMVar && (← allDataEqsSolved r)) then
        g.assign (← mkAppOptM ``Exists.intro #[α, p, w, g'])
        return r
      s.restore
      let w ← mkWitness α
      let g' ← mkFreshExprSyntheticOpaqueMVar (← reduceProjCtors (mkApp p w).headBeta) (← g.getTag)
      -- the type of `g'` is that of `p w` with its projections reduced (definitionally equal)
      g.assign (mkAppN (mkConst ``Exists.intro [← getLevel α]) #[α, p, w, g'])
      return ← checkExists g'.mvarId! depth
    if ty.isAppOfArity ``And 2 then
      let ga ← mkFreshExprSyntheticOpaqueMVar (ty.getArg! 0) (← g.getTag)
      let gb ← mkFreshExprSyntheticOpaqueMVar (ty.getArg! 1) (← g.getTag)
      g.assign (← mkAppM ``And.intro #[ga, gb])
      let ra ← checkExists ga.mvarId! depth
      let rb ← checkExists gb.mvarId! depth
      return ra ++ rb
    if ty.isAppOfArity ``Or 2 then
      let s ← saveState
      let ga ← mkFreshExprSyntheticOpaqueMVar (ty.getArg! 0) (← g.getTag)
      let ra ← checkExists ga.mvarId! depth
      if ← allDataEqsSolved ra then
        g.assign (← mkAppOptM ``Or.inl #[ty.getArg! 0, ty.getArg! 1, ga])
        return ra
      s.restore
      let gb ← mkFreshExprSyntheticOpaqueMVar (ty.getArg! 1) (← g.getTag)
      let rb ← checkExists gb.mvarId! depth
      g.assign (← mkAppOptM ``Or.inr #[ty.getArg! 0, ty.getArg! 1, gb])
      return rb
    if let some (_, a, b) := ty.eq? then
      let s ← saveState
      -- the parts of a witness as plain unknowns (`reduceCtorProjs`), which unification assigns at
      -- once (through `(Data.mk ?x ...).f + 7` it may unfold for long)
      if ← withReducible (isDefEq (← reduceCtorProjs a) (← reduceCtorProjs b)) then
        g.assign (← mkEqRefl a)
        return []
      s.restore
      -- the bits or references of a cell found on the way (a cell inside the data)
      if let some (x, h) ← cellPart? a then
        let g' ← mkFreshExprSyntheticOpaqueMVar (← mkEq x b) (← g.getTag)
        g.assign (← mkEqTrans h g')
        return ← checkExists g'.mvarId! depth
      -- two concatenations: part by part, an unknown rest what is left (`appendMatch`)
      -- (or a field alone that may be there or not)
      if b.isAppOfArity ``HAppend.hAppend 6 || b.isAppOfArity ``Layout.Field.enc 1 || b.isAppOfArity ``Layout.Field.refs 1 then
        if let some pf ← observing? (do
            let some pf ← appendMatch (← reduceCtorProjs a) (← reduceCtorProjs b) | failure
            pure pf) then
          g.assign (← mkExpectedTypeHint pf ty)
          return []
        s.restore
    return [g]
where
  /-- No part left is an equation of data (of a type other than `Nat`, `Int`, `Bool`): the case
  of a disjunction whose data matches. -/
  allDataEqsSolved (gs : List MVarId) : MetaM Bool := do
    for g in gs do
      let ty ← instantiateMVars (← g.getType)
      if let some (α, _, _) := ty.eq? then
        let α ← whnfR α
        unless α.isConstOf ``Nat || α.isConstOf ``Int || α.isConstOf ``Bool do return false
    return true
  mkWitness (α : Expr) : MetaM Expr := do
    let α ← whnfR α
    let .const n us := α.getAppFn | return ← mkFreshExprMVar α
    let env ← getEnv
    unless isStructure env n do return ← mkFreshExprMVar α
    if n == ``Nat || n == ``Int then return ← mkFreshExprMVar α
    let some ci := getStructureCtor? env n | return ← mkFreshExprMVar α
    let ctor := mkAppN (mkConst ci.name us) α.getAppArgs
    let ctorTy ← inferType ctor
    let (args, _, _) ← forallMetaTelescopeReducing ctorTy
    return mkAppN ctor args
  getStructureCtor? (env : Environment) (n : Name) : Option ConstructorVal :=
    match env.find? n with
    | some (.inductInfo iv) =>
      match iv.ctors with
      | [c] => match env.find? c with
        | some (.ctorInfo cv) => some cv
        | _ => none
      | _ => none
    | _ => none

/-- What `ran_rule` (TvmLean/Proofs/Check/Rules.lean) tells the run of its environment: no condition of a path,
not printed. -/
def envFacts : Array Name := #[`TvmLean.Tx.Env.Params, `TvmLean.Tx.IntHeader, `TvmLean.Tx.ExtHeader]

/-- The hypotheses of the path, printed. -/
def pathCondition (g : MVarId) : MetaM (Array String) := g.withContext do
  let lctx ← getLCtx
  -- the gas: a hypothesis about the gas limits (`gl`, `gm`, `gc`, the gas of a loop head), the gas
  -- of a load, the gas left, is counted, not printed
  let gasVars ← lctx.foldlM (init := #[]) fun acc d => do
    if [`gl, `gm, `gc].contains d.userName.eraseMacroScopes then return acc.push d.fvarId
    if (← instantiateMVars d.type).isConstOf ``GasLimits then return acc.push d.fvarId
    return acc
  let mut out := #[]
  let mut gas := 0
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ← isProp ty do continue
    if d.userName == `ih then continue
    if envFacts.any (ty.isAppOf ·) then continue
    if (ty.find? fun x => x.isFVar && gasVars.contains x.fvarId! ||
        x.isAppOf ``cellLoadGas || x.isAppOf ``GasLimits.gasRemaining).isSome then
      gas := gas + 1
      continue
    -- the bound of the jump counter of a loop head, the exit code (in the report anyway)
    if (ty.find? fun x => x.isConstOf ``freeNestedContJump).isSome then continue
    if !ty.hasFVar && (ty.find? fun x => x.isConstOf ``Or).isSome then continue
    let s := toString (← ppExpr ty)
    let s := if s.length > 400 then (s.take 400) ++ " …" else s
    out := out.push (s!"{d.userName.eraseMacroScopes} : {s}".replace "\n" "\n        ")
  if gas > 0 then out := out.push s!"(and {gas} facts about the gas)"
  return out

/-- Where the run in the goal `t` stands, for a path whose run does not reach its end: the current
continuation (its code: the cell, the bit and the instruction there, when the code is closed) and the
instruction left unreduced in the goal (`execInstr i`), if any. -/
def stuckAt (t : Expr) : MetaM (Option String) := do
  let some st := Exec.runState? t | return none
  let cc ← whnfCore (← whnfR (← mkAppM ``VmState.cc #[st]))
  let mut out := ""
  if cc.isAppOfArity ``Continuation.ordinary 4 then
    let code ← whnfR (cc.getArg! 0)
    if Exec.isClosed code then
      try
        let sl ← codeValue code
        let instr := instrAt sl
        let cellS ← match ← cellPath? (code.getArg! 0) with
          | some (root, path) => pure s!"cell {root}{String.join (path.map fun k => s!".refs[{k}]!")}"
          | none => pure "a continuation of the code (PUSHCONT)"
        out := s!"{cellS}, bit {sl.bitPos}: {instr}"
      catch _ => out := "an ordinary continuation"
    else out := "an ordinary continuation on code that is not known"
  else if let .const n _ := cc.getAppFn then
    out := s!"the continuation {n}"
  if let some i := t.find? (·.isAppOfArity ``execInstr 1) then
    out := out ++ s!"; the step left: {← ppExpr i}"
  return some out

/-- The report of a path that is not proved. -/
def report (g : MVarId) (what : String) (ec : Option Expr) (left : List MVarId) : MetaM MessageData := do
  let pos ← match ← g.withContext (do stuckAt (← instantiateMVars (← g.getType))) with
    | some s => pure s!"{s} (the run is there)"
    | none => describePos (← g.getTag)
  let cond ← pathCondition g
  let ecS ← match ec with
    | some e => pure (toString (← ppExpr e))
    | none => pure "-"
  let mut goals : Array String := #[]
  let known := (← g.getDecl).lctx
  for g' in left do
    let s := toString (← g'.withContext (ppExpr (← instantiateMVars (← g'.getType))))
    -- the hypotheses of the part itself (those of a rule: `external → …`)
    let given ← g'.withContext do
      let mut out : Array String := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail || known.contains d.fvarId then continue
        let ty ← instantiateMVars d.type
        if ← isProp ty then out := out.push ((toString (← ppExpr ty)).take 400)
      return out
    let s := if given.isEmpty then s else s!"{s}\n(given {", ".intercalate given.toList})"
    goals := goals.push ((if s.length > 2000 then (s.take 2000) ++ " …" else s).replace "\n" "\n        ")
  let condS := "\n".intercalate (cond.toList.map ("      " ++ ·))
  let goalS := "\n".intercalate (goals.toList.map ("      ⊢ " ++ ·))
  return m!"  path: {what}\n    last step at: {pos}\n    exit code: {ecS}\n    path condition:\n{condS}\n    goal left:\n{goalS}"

/-- Runs the tactic `tac` on the goal `g`: the goals it leaves, or, if it fails, whether it ran out of
the `hb` thousand heartbeats it may use (`hb` not 0). It fails too when it logs an error: `done` with
goals left logs them and aborts, which `Tactic.run` takes for success. On failure nothing of the
attempt is kept, its messages neither. -/
def tryTacE (g : MVarId) (tac : TSyntax `tactic) (hb : Nat := 0) : TacticM (Except Bool (List MVarId)) := do
  let s ← saveState
  let n0 := (← Core.getMessageLog).toList.length
  -- a run out of heartbeats is a failure of `tac` too
  tryCatchRuntimeEx
    (do
      let run := Term.withoutErrToSorry (Tactic.run g (evalTactic tac))
      let gs ← if hb == 0 then run else
        withCurrHeartbeats <| withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := hb * 1000 }) run
      let msgs := (← Core.getMessageLog).toList
      if (msgs.drop n0).any (·.severity == .error) then
        s.restore
        return .error false
      return .ok gs)
    (fun ex => do
      s.restore
      return .error ex.isMaxHeartbeat)

/-- For each step that looks at the hypotheses only: the context it last found nothing in. -/
initialize onceKeys : IO.Ref (Std.HashMap Name UInt64) ← IO.mkRef {}

/-- `x`, a step that depends on the hypotheses only, unless it failed in this context already, or in one of which
hypotheses have been cleared since (a context is told by its last hypothesis: a new one has a new name). -/
def onceFor (tag : Name) (x : TacticM Unit) : TacticM Unit := withMainContext do
  let lctx ← getLCtx
  let key := mixHash (hash lctx.numIndices) (hash (lctx.lastDecl.map (·.fvarId.name)))
  if (← onceKeys.get).get? tag == some key then throwError "{tag}: nothing new in the context"
  try x
  catch ex =>
    onceKeys.modify (·.insert tag key)
    throw ex

/-- `tryTacE` without the reason of a failure. -/
def tryTac (g : MVarId) (tac : TSyntax `tactic) (hb : Nat := 0) : TacticM (Option (List MVarId)) := do
  return (← tryTacE g tac hb).toOption

/-- Closes `g` by the tactic `tac` (as `tryTac`, within `hb` thousand heartbeats) with its proof
checked by the kernel at once, as an auxiliary theorem (`mkAuxTheorem`, not in parallel): a proof the
kernel refuses (one nested too deep) is a failure of `tac`, not an error of the whole theorem later.
Whether it closed `g`. -/
def closeChecked (g : MVarId) (tac : TSyntax `tactic) (hb : Nat) : TacticM Bool := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let m ← mkFreshExprSyntheticOpaqueMVar ty (← g.getTag)
  let s ← saveState
  match ← tryTac m.mvarId! tac hb with
  | some [] => pure ()
  | _ =>
    s.restore
    return false
  try
    let pf ← instantiateMVars m
    if pf.hasExprMVar then throwError "closeChecked: a part left"
    let c ← withOptions (Elab.async.set · false) (mkAuxTheorem ty pf (zetaDelta := true))
    g.assign c
    return true
  catch _ =>
    s.restore
    return false

/-- A dictionary emptied (a delete of its last key). -/
@[check_close] theorem wf_none (n : Nat) : Dict.WF none n = True := eq_true (Dict.WF.empty n)

/-- A property `gP` of data the run built (`P (some c4)`, its head definition unfolded): normalized
by `simp only` with the hints and the lemmas of builders and bits, its witnesses found by
unification (`checkExists`), the rest by `rfl`, `assumption`, `omega` (first with the hypotheses that
share a term with the goal only, `check_omega_rel`), `decide`, `simp only` with the hints, an
implication by `intros` and `rfl`, `assumption` or `omega`, each within a budget of heartbeats and
its proof checked by the kernel at once (`closeChecked`). The parts left (none: shown). A part that is a
predicate of the invariant's file is unfolded and shown by `again` (`closeData`). -/
def closeDataWith (again : Option (MVarId → TacticM (List MVarId))) (gP : MVarId) (args : Array Syntax) :
    TacticM (List MVarId) := do
  let sargs : Syntax.TSepArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase,
    `Lean.Parser.Tactic.simpLemma] "," := ⟨args⟩
  let simpTac ← `(tactic| simp only [Builder.finalize, Builder.storeBits, Builder.empty,
    Array.empty_append, Array.append_empty, Array.append_assoc, Array.push_empty, Option.some.injEq,
    Int.toNat_natCast_add_one, Int.toNat_natCast, bitsToNat_natToBits, natToBits_size,
    Array.size_append, Array.extract_append, extract_natToBits_empty, extract_natToBits_past,
    extract_natToBits_all, twosBits_size, extract_twosBits_all, readBits_mkOrdinary,
    readBits_ofCell_mkOrdinary,
    toCellRemaining_bits_mkOrdinary, toCellRemaining_refs_mkOrdinary,
    toCellRemaining_bits_ofCell_mkOrdinary, toCellRemaining_refs_ofCell_mkOrdinary, Nat.reducePow,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, Nat.mod_eq_of_lt, List.size_toArray,
    List.length_cons, List.length_nil, Nat.reduceLeDiff, Nat.reduceLT, check_close, $sargs,*])
  let gs ← match ← tryTac gP simpTac 200000 with
    | some gs => pure gs
    | none => pure [gP]
  let mut left : List MVarId := []
  for g' in gs do
    for g'' in ← checkExists g' do
      -- a number read from `n` bits is below `2 ^ n` (a field of the data taken from the message)
      -- `assumption` at the default transparency last: against an inequality of the path (`n ≤ …`
      -- of a field read from the message) it unfolds the reads (`bitsToNat`) until the heartbeats
      -- of the attempt run out, seconds each time, where `omega` closes the goal at once
      let closers : Array (TSyntax `tactic) := #[← `(tactic| with_reducible rfl),
        ← `(tactic| with_reducible assumption),
        ← `(tactic| exact VM.bitsToNat_readBits_lt _ _),
        ← `(tactic| check_omega_rel), ← `(tactic| (dsimp only; check_omega_rel)),
        ← `(tactic| omega), ← `(tactic| (dsimp only; omega)), ← `(tactic| decide),
        ← `(tactic| (simp only [check_close, $sargs,*] <;> first | with_reducible assumption | check_omega_rel | omega)),
        ← `(tactic| (dsimp only; simp only [check_close, $sargs,*]; omega)),
        -- an implication (`d0.active = true → d.active = true` of a field set or kept)
        ← `(tactic| (intros; first | with_reducible rfl | with_reducible assumption | omega)),
        -- one whose condition is false of the data set (`some root = none → flag = -1`)
        ← `(tactic| (intro h; cases h; done)),
        ← `(tactic| assumption), ← `(tactic| (intros; assumption))]
      let mut closed := false
      for c in closers do
        if closed then break
        if ← closeChecked g'' c 50000 then closed := true
      -- a predicate of the invariant's file (`Queries queries`): what its definition says
      if let (false, some again) := (closed, again) then
        let ty ← instantiateMVars (← g''.getType)
        if let .const c _ := ty.getAppFn then
          if isUserDef (← getEnv) c then
            if let some ty' ← unfoldDefinition? ty then
              let s ← saveState
              let gs' ← again (← g''.replaceTargetDefEq ty'.headBeta)
              if gs'.isEmpty then closed := true
              else
                s.restore
      unless closed do
        -- reported with the projections of the witnesses reduced
        match ← tryTac g'' (← `(tactic| dsimp only)) 50000 with
        | some gs' => left := left ++ gs'
        | none => left := left ++ [g'']
  return left

/-- A property `gP` of data the run built (`closeDataWith`), the predicates of the invariant's file in it unfolded
up to `depth` times. -/
def closeData (gP : MVarId) (args : Array Syntax) : (depth : Nat := 4) → TacticM (List MVarId)
  | 0 => closeDataWith none gP args
  | depth + 1 => closeDataWith (some fun g => closeData g args depth) gP args

/-- Shows `gP`, made of `∃` and `∧`, by the hypotheses as they stand: the data of a path that did not
touch it satisfies the invariant because it did before. The witnesses are what unifies (at reducible
transparency); nothing is unfolded or simplified. Whether it did (nothing kept if not). -/
def closeByHyps (gP : MVarId) : MetaM Bool := do
  let s ← saveState
  let rec split (g : MVarId) : (depth : Nat) → MetaM (Array MVarId)
    | 0 => return #[g]
    | depth + 1 => g.withContext do
      let ty ← whnfR (← instantiateMVars (← g.getType))
      if ty.isAppOfArity ``Exists 2 then
        let α := ty.getArg! 0
        let w ← mkFreshExprMVar α
        let g' ← mkFreshExprSyntheticOpaqueMVar (mkApp (ty.getArg! 1) w).headBeta (← g.getTag)
        g.assign (mkAppN (mkConst ``Exists.intro [← getLevel α]) #[α, ty.getArg! 1, w, g'])
        return ← split g'.mvarId! depth
      if ty.isAppOfArity ``And 2 then
        let a ← mkFreshExprSyntheticOpaqueMVar (ty.getArg! 0) (← g.getTag)
        let b ← mkFreshExprSyntheticOpaqueMVar (ty.getArg! 1) (← g.getTag)
        g.assign (mkApp4 (mkConst ``And.intro) (ty.getArg! 0) (ty.getArg! 1) a b)
        return (← split a.mvarId! depth) ++ (← split b.mvarId! depth)
      return #[g]
  for g in ← split gP 256 do
    let ok ← g.withContext do
      let ty ← instantiateMVars (← g.getType)
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        if ← withReducible (isDefEq ty d.type) then
          g.assign d.toExpr
          return true
      return false
    unless ok do
      s.restore
      return false
  unless (← instantiateMVars (mkMVar gP)).hasExprMVar do return true
  s.restore
  return false

/-- With the option `check.progress`: the line `s` to the process's standard error itself
(`/dev/stderr`), which the elaborator does not capture as it does `IO.getStderr` for the messages of
a command: seen as the run goes. -/
def progressLine (s : String) : CoreM Unit := do
  if check.progress.get (← getOptions) then
    let h ← IO.FS.Handle.mk "/dev/stderr" .append
    h.putStrLn s!"[check] {s}"
    h.flush

/-- The goal `X → P (some c4) ∧ SafeActs c5` of a path that commits (`X` its exit or `COMMIT`): `c5`
by `safe_acts_close`; `P` unfolded and shown by `closeData`. The report if a part is left. -/
def commitPath (g : MVarId) (args : Array Syntax) (what : String)
    (ec : Option Expr) : TacticM (Option MessageData) := do
  let t0 ← IO.monoMsNow
  -- with `check.debug`: the parts of the end shown so far, and when
  let mark (what : String) : TacticM Unit := do
    if check.debug.get (← getOptions) then progressLine s!"  commit: {what} ({(← IO.monoMsNow) - t0} ms)"
  let (_, g) ← g.intro1
  -- the registers after a jump counted (`VmState.countJump`, the end of the run) are those before
  let g ← match ← tryTac g (← `(tactic| simp only [countJump_regs, countJump_cstate])) 20000 with
    | some [g'] => pure g'
    | _ => pure g
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let_expr And a b := tgt | return some (← report g what ec [g])
  let .app P a1 := a | return some (← report g what ec [g])
  let x := a1.appArg!
  let x' ← projTerm x
  -- beside the action list, the rules on the transaction (`RunsRule`): `A c5 ∧ R e data c4 c5`
  let (b, rule?) := if b.isAppOfArity ``And 2 then (b.getArg! 0, some (b.getArg! 1)) else (b, none)
  -- the predicate of the action list: `SafeActs`, or that of `KeepsActs` (`Acts K`)
  let .app A y := b | return some (← report g what ec [g])
  let y' ← projTerm y
  let tag ← g.getTag
  let pa := mkApp P (← mkAppM ``Option.some #[x'])
  let pb := mkApp A y'
  let gA ← mkFreshExprSyntheticOpaqueMVar pa tag
  let gB ← mkFreshExprSyntheticOpaqueMVar pb tag
  let gR? ← rule?.mapM fun r => do mkFreshExprSyntheticOpaqueMVar (← reduceProjCtors r) tag
  g.assign (← mkAppM ``And.intro #[gA, ← match gR? with
    | some gR => mkAppM ``And.intro #[gB, gR]
    | none => pure gB])
  mark "the parts stated"
  -- the action list; what it leaves (the condition `K` on the code of a `SETCODE` of `Acts K`) is
  -- closed as the data is
  let ks ← match ← tryTac gB.mvarId! (← `(tactic| check_acts_close)) 200000 with
    | some ks => pure ks
    | none => return some (← report g (what ++ (if A.isConstOf ``SafeActs then
        ": the action list is not shown to be made of SENDRAWMSG and RAWRESERVE actions"
        else ": the action list is not shown to be made of the actions allowed")) ec [gB.mvarId!])
  mark "the action list"
  -- the data
  let mut gP := gA.mvarId!
  let pTy ← instantiateMVars (← gP.getType)
  if let .const n _ := pTy.getAppFn then
    unless n == ``Exists || n == ``And || n == ``Eq do
      if let some pTy' ← unfoldDefinition? pTy then
        gP ← gP.replaceTargetDefEq pTy'.headBeta
  -- with the conditions the action list left, each unfolded as the data is: one goal, their
  -- conjunction
  unless ks.isEmpty do
    let mut parts : Array Expr := #[← instantiateMVars (← gP.getType)]
    for k in ks do
      let kTy := (← instantiateMVars (← k.getType)).headBeta
      let kTy ← match kTy.getAppFn with
        | .const n _ =>
          if n == ``Exists || n == ``And || n == ``Eq then pure kTy
          else pure ((← unfoldDefinition? kTy).map (·.headBeta) |>.getD kTy)
        | _ => pure kTy
      parts := parts.push kTy
    let conj ← parts.pop.foldrM (fun x acc => mkAppM ``And #[x, acc]) parts.back!
    let gC ← mkFreshExprSyntheticOpaqueMVar conj tag
    let gls := gP :: ks
    let mut rest := gC
    for i in [0:gls.length] do
      if i + 1 == gls.length then gls[i]!.assign rest
      else
        gls[i]!.assign (← mkAppM ``And.left #[rest])
        rest ← mkAppM ``And.right #[rest]
    gP := gC.mvarId!
  let sargs : Syntax.TSepArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase,
    `Lean.Parser.Tactic.simpLemma] "," := ⟨args⟩
  let mut left : List MVarId := []
  unless ← closeByHyps gP do left ← closeData gP args
  if gR?.isSome && !left.isEmpty then
    let hintTac ← `(tactic| check_data_close [$sargs,*])
    left ← left.filterM fun h => return (← tryTac h hintTac 200000) != some []
  unless left.isEmpty do
    return some (← report g (what ++ ": the data left is not shown to satisfy it") ec left)
  -- the rules, by `check_rule_close`: what it leaves is reported, each rule by the name in its goal's tag
  let some gR := gR? | return none
  mark "the data"
  let unshown ← match ← tryTac gR.mvarId! (← `(tactic| check_rule_close [$sargs,*])) with
    | some gs => pure gs
    | none => pure [gR.mvarId!]
  if unshown.isEmpty then return none
  let names ← unshown.mapM fun h => do return (← h.getTag).eraseMacroScopes.componentsRev.headD `rule |>.toString
  return some (← report g (what ++ s!": the rule {", ".intercalate names.eraseDups} is not shown") ec unshown)

/-! The three kinds of reports (`tools/contract-check` counts them): a path that a budget stopped, a
path whose next step no rule takes, a path run to its end where the invariant is not shown. The first
two say nothing about the invariant; the third one too is no proof that it fails (the closers may be
too weak), but the place to look. -/

/-- The report of a path a budget stopped begins with this. -/
def stoppedByBudget : String := "stopped by a budget: "

/-- The report of a path whose next step no rule takes begins with this. -/
def stoppedNoRule : String := "stopped, no rule takes the next step "

/-- The report of a path that ran to its end begins with this. -/
def notShown : String := "the invariant is not shown at the end of this path: "

/-- The end of a path, `Keeps P r`: closed, or the report of what is left. `stop`: the budget that
stopped the path before its end, if one did. -/
def closeLeaf (g : MVarId) (args : Array Syntax) (stop : Option String := none) :
    TacticM (Option MessageData) := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  if (t.find? fun x => x.isAppOfArity ``VmState.runWith 3 || x.isAppOfArity ``VmState.runCont 3).isSome then
    -- a path a budget stopped: where, and its condition (its goal, a run in the middle, says no more)
    if let some b := stop then return some (← report g (stoppedByBudget ++ b) none [])
    return some (← report g (stoppedNoRule ++ "(an instruction without a specification, a recursion, \
      a loop it cannot close, an unknown it cannot split on)") none [g])
  let some (_, r) ← keepsParts? t | return some (← report g "not the end of a run" none [g])
  let acts := t.isAppOfArity ``KeepsActs 3
  let (lemma, ec?) :=
    if r.isAppOfArity ``VmState.haltResult 2 then
      (if acts then ``keepsActs_haltResult else ``keeps_haltResult, some (r.getArg! 0))
    else if r.isAppOfArity ``StepResult.halt 2 then
      (if acts then ``keepsActs_halt else ``keeps_halt, some (r.getArg! 0))
    else if r.isAppOfArity ``StepResult.continue 1 then
      (if acts then ``keepsActs_continue else ``keeps_continue, none)
    else (Name.anonymous, none)
  if lemma.isAnonymous then return some (← report g "the end of the run is not a halt" none [g])
  let gs ← g.apply (← mkConstWithFreshMVarLevels lemma)
  let gs ← gs.filterM fun g' => return !(← g'.isAssigned)
  -- the state committed before the end (`COMMIT`), then a normal exit
  let some h1 := gs[0]? | return none
  match ← tryTac h1 (← `(tactic| (intro hcm; exact absurd hcm Bool.false_ne_true))) with
  | some [] => pure ()
  | _ => if let some m ← commitPath h1 args (notShown ++ "a state committed by COMMIT") ec? then return some m
  let some h2 := gs[1]? | return none
  match ← tryTac h2 (← `(tactic| (intro hex; exfalso; revert hex; decide))) 20000 with
  | some [] => return none
  | _ => commitPath h2 args (notShown ++ "a normal exit (the data and actions are committed)") ec?

/-- A line for `tools/contract-check` added to the file that the environment variable
`CONTRACT_CHECK_STATUS` names (nothing without it): the theorem, the time (ms of the monotonic clock)
and `s`, separated by tabs. The last line says where a run stands that is stopped from outside, and
the lines of the steps how long each took. -/
def statusLine (s : String) : TacticM Unit := do
  let some f ← IO.getEnv "CONTRACT_CHECK_STATUS" | return
  let thm := (← Term.getDeclName?).getD .anonymous
  try
    let h ← IO.FS.Handle.mk f .append
    h.putStrLn s!"{thm}\t{← IO.monoMsNow}\t{s}"
  catch _ => pure ()

/-- Whether the time `tools/contract-check` gives the runs is over: the environment variable
`CONTRACT_CHECK_DEADLINE`, in ms of the monotonic clock (none without it). -/
def deadlineOver : BaseIO Bool := do
  let some d := (← IO.getEnv "CONTRACT_CHECK_DEADLINE").bind (·.toNat?) | return false
  return d < (← IO.monoMsNow)

/-- The end of a path (`closeLeaf`), with what its closers left unassigned (nothing, if they did
their work) reported. -/
def finishLeaf (g : MVarId) (args : Array Syntax) (stop : Option String := none) :
    TacticM (Option MessageData) := do
  let t0 ← IO.monoMsNow
  let r ← closeLeaf g args stop
  progressLine s!"the end of a path at {← describePos (← g.getTag)}: \
    {if r.isSome then "not closed" else "closed"} in {(← IO.monoMsNow) - t0} ms"
  -- the report of a path not closed as the run goes: the verdict comes at the end of the run only
  if let some m := r then
    if check.progress.get (← getOptions) then progressLine ((← m.toString).take 20000)
  if check.debug.get (← getOptions) then
    logInfo m!"check: the end of a path at {← describePos (← g.getTag)}: \
      {if r.isSome then "not closed" else "closed"}"
  if r.isSome then return r
  let pf ← instantiateMVars (mkMVar g)
  let left ← (← getMVarsNoDelayed pf).filterM fun m => return !(← m.isAssigned)
  if left.isEmpty then return none
  return some (← report g "a part left unproved" none left.toList)

/-- The failure of `check_paths`/`check_finish` with the reports of the paths not proved. -/
def throwReports (fails : Array MessageData) : TacticM Unit := do
  let mut msg := m!"ran_preserves: {fails.size} path(s) not proved"
  for m in fails do msg := msg ++ m!"\n" ++ m
  throwError msg

/-- `check_finish [hints]`: closes the end of every path (`closeLeaf`); fails with the report of
every path it does not close. -/
syntax (name := checkFinish) "check_finish" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic

@[tactic checkFinish] def evalCheckFinish : Tactic := fun stx => do
  match stx with
  | `(tactic| check_finish [$args,*]) =>
    let goals ← getUnsolvedGoals
    let mut fails : Array MessageData := #[]
    for g in goals do
      if ← g.isAssigned then continue
      if let some m ← finishLeaf g args.elemsAndSeps then fails := fails.push m
    if fails.isEmpty then setGoals [] else throwReports fails
  | _ => throwUnsupportedSyntax

/-! ## The paths, cut into auxiliary theorems -/

register_option check.cut : Nat := {
  defValue := 40
  descr := "the number of steps (`check_one_step`) after which `check_paths` \
    (TvmLean/Proofs/Check/Tactic.lean) cuts a path: the rest of the run from there is proved as an \
    auxiliary theorem over the hypotheses it uses (0: no cut)"
}

register_option check.reuse : Bool := {
  defValue := true
  descr := "whether `check_paths` (TvmLean/Proofs/Check/Tactic.lean) states a cut over the steps, the \
    libraries loaded and the actions written as variables, cuts where an earlier path was cut, and \
    closes a cut by the theorem of an earlier cut with the same statement"
}

register_option check.joinVisited : Bool := {
  defValue := true
  descr := "whether `check_paths` also cuts where an earlier path ran from (`check.reuse`)"
}

register_option check.cutClean : Bool := {
  defValue := true
  descr := "whether the cut every `check.cut` steps waits for a goal that is a run and nothing else"
}

register_option check.cutFuel : Bool := {
  defValue := true
  descr := "whether a cut states its run over its fuel as a variable (`check.reuse`)"
}

register_option check.autoLoop : Bool := {
  defValue := true
  descr := "whether `check_paths` finds the invariant of a loop by running its iterations (`exploreLoop`, \
    TvmLean/Proofs/Check/Tactic.lean); else a loop may change its top stack entry only"
}

register_option check.stepHeartbeats : Nat := {
  -- 5 times the longest step measured on the examples (202 000: a step of the jetton wallet)
  defValue := 1000000
  descr := "the heartbeats (in thousands) one step of `check_paths` (TvmLean/Proofs/Check/Tactic.lean) \
    may take; a step that takes more ends its path, which is reported where it stands (0: no bound; \
    `--step-heartbeats` of `tools/contract-check`)"
}

register_option check.maxSteps : Nat := {
  defValue := 0
  descr := "the steps `check_paths` (TvmLean/Proofs/Check/Tactic.lean) takes at most, over all paths; \
    a path not ended then is reported where it stands (0: no bound)"
}

register_option check.debugTrace : Nat := {
  defValue := 0
  descr := "with `check.debug`: an alternative of a failed step that ran out of heartbeats runs again \
    within this many thousand heartbeats with the trace classes `check.debugTraceClasses` on, and the \
    last traces it made are reported: where the step spends its time (0: not)"
}

register_option check.debugTraceClasses : String := {
  defValue := "Meta.Tactic.simp.rewrite,Meta.Tactic.simp.discharge,Meta.Tactic.simp.congr,Meta.isDefEq"
  descr := "the trace classes of `check.debugTrace`, separated by commas"
}

/-- Whether the goal is about a run that has not ended (`VmState.runWith`, `VmState.runCont`). -/
def isRunGoal (g : MVarId) : MetaM Bool := do
  let t ← instantiateMVars (← g.getType)
  return (t.find? fun x => x.isAppOfArity ``VmState.runWith 3 || x.isAppOfArity ``VmState.runCont 3).isSome

/-- The run in the goal `g` with its gas and its set of loaded cells made variables (`generalize`),
and the hypotheses about the gas cleared (those of `pathCondition`'s count): a statement that implies
the goal. The gas of a run is a term that grows with every step, its loads nested in the loaded cells
before them (`cellLoadGas (cellsLoadedAfter ...) c`); no path's end depends on it (a run commits or
not whatever its gas, and every gas check is a case anyway), so a cut makes it a variable again. -/
def generalizeGas (g : MVarId) (more : Bool := true) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some st := Exec.runState? ty | return g
  unless TvmLean.Exec.isVmStateMk st do return g
  let fields := getStructureFields (← getEnv) ``VmState
  let some iGas := fields.idxOf? `gas | return g
  let some iLc := fields.idxOf? `loadedCells | return g
  let mut g := g
  -- the counters no step reads (as the holes of a loop: `loopHolesX`), the steps run and the
  -- libraries loaded, made variables in their field only (`#[]` of the libraries loaded is also the
  -- libraries refused and missed, which the run reads): paths that meet at a code position then
  -- reach one statement there
  for n in (if more then [`steps, `loadedLibraries] else []) do
    let some i := fields.idxOf? n | continue
    let g0 := g
    let g? ← g0.withContext do
      let ty ← instantiateMVars (← g0.getType)
      let some st := Exec.runState? ty | return none
      unless TvmLean.Exec.isVmStateMk st do return none
      let e := st.getArg! i
      if e.isFVar || e.hasLooseBVars then return none
      let stB := mkAppN st.getAppFn (st.getAppArgs.set! i (mkBVar 0))
      let body := ty.replace fun x => if x == st then some stB else none
      unless body.hasLooseBVars do return none
      let m ← mkFreshExprSyntheticOpaqueMVar (mkForall n .default (← inferType e) body) (← g0.getTag)
      g0.assign (mkApp m e)
      let (_, g') ← m.mvarId!.intro1P
      return some g'
    if let some g' := g? then g := g'
  for (i, n) in [(iGas, `gas), (iLc, `loaded)] do
    let ty ← instantiateMVars (← g.getType)
    let some st := Exec.runState? ty | return g
    unless TvmLean.Exec.isVmStateMk st do return g
    let e := st.getArg! i
    if e.isFVar then continue
    let (_, g') ← g.generalize #[{ expr := e, xName? := n }]
    g := g'
  -- the hypotheses about the gas before: of the gas limits, a gas variable, a load
  g.withContext do
    let lctx ← getLCtx
    let gasVars ← lctx.foldlM (init := #[]) fun acc d => do
      if [`gl, `gm, `gc].contains d.userName.eraseMacroScopes then return acc.push d.fvarId
      if (← instantiateMVars d.type).isConstOf ``GasLimits then return acc.push d.fvarId
      return acc
    let tgt ← instantiateMVars (← g.getType)
    let mut clear := #[]
    for d in lctx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      unless ← isProp t do continue
      if (t.find? fun x => x.isFVar && gasVars.contains x.fvarId! &&
          !(tgt.containsFVar x.fvarId!) || x.isAppOf ``cellLoadGas).isSome then
        clear := clear.push d.fvarId
    g.tryClearMany clear

/-- `c5` of the run in the goal `g` made a variable with `SafeActs` of it a hypothesis, once
`safe_acts_close` shows it of the actions written: the rest of the run reads the actions only to add
to them and the end of a path asks `SafeActs` of the list, so paths that sent different messages
reach one statement there (`cutGoal`). `g` as it is if `c5` is a variable or not shown safe. -/
def generalizeC5 (g : MVarId) : TacticM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  -- (`Keeps`, which asks `SafeActs`; not `KeepsActs`, which asks its own predicate)
  unless ty.isAppOfArity ``Keeps 2 do return g
  let some st := Exec.runState? ty | return g
  unless TvmLean.Exec.isVmStateMk st do return g
  let fields := getStructureFields (← getEnv) ``VmState
  let some iRegs := fields.idxOf? `regs | return g
  let regs := st.getArg! iRegs
  unless regs.isAppOfArity ``Regs.mk 7 do return g
  let c5 := regs.getArg! 5
  if c5.isFVar || c5.hasLooseBVars then return g
  let hm ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``SafeActs #[c5])
  match ← tryTac hm.mvarId! (← `(tactic| safe_acts_close)) 200000 with
  | some [] => pure ()
  | _ => return g
  -- (in its register only: the same cell elsewhere, as `c4` or on the stack, stays)
  let stB := mkAppN st.getAppFn
    (st.getAppArgs.set! iRegs (mkAppN regs.getAppFn (regs.getAppArgs.set! 5 (mkBVar 0))))
  let body := ty.replace fun x => if x == st then some stB else none
  unless body.hasLooseBVars do return g
  let newTy := mkForall `c5 .default (mkConst ``Cell)
    (mkForall `hc5 .default (mkApp (mkConst ``SafeActs) (mkBVar 0)) (body.liftLooseBVars 0 1))
  let m ← mkFreshExprSyntheticOpaqueMVar newTy (← g.getTag)
  g.assign (mkApp2 m c5 (← instantiateMVars hm))
  let (_, g') ← m.mvarId!.introNP 2
  return g'

/-- The fuel of the run in the goal `g` (`Keeps P (VmState.runWith execInstr f st)`) made a
variable: a path that reaches a code position a step before or after its fuel was split
(`vm_fuel`, `n` or `n + 1`) then reaches one statement there (`cutGoal`). The fuel of a loop's
induction (`check_loop`: its hypotheses name the variables of the fuel) only once the state holds no
loop (no loop continuation: the induction cannot close the rest of the path), its hypotheses then
cleared (the theorem of the cut is not stated over them). `g` as it is otherwise. -/
def generalizeFuel (g : MVarId) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  -- (or `KeepsActs P A (...)`)
  let iRun := if ty.isAppOfArity ``KeepsActs 3 then 2 else 1
  unless ty.isAppOfArity ``Keeps 2 || ty.isAppOfArity ``KeepsActs 3 do return g
  let r := ty.getArg! iRun
  unless r.isAppOfArity ``VmState.runWith 3 do return g
  let f := r.getArg! 1
  if f.hasLooseBVars || f.hasExprMVar then return g
  let body := mkAppN ty.getAppFn
    (ty.getAppArgs.set! iRun (mkAppN r.getAppFn #[r.getArg! 0, mkBVar 0, r.getArg! 2]))
  let fvs := (collectFVars {} f).fvarIds
  let mut inHyps := false
  for fv in fvs do
    if body.containsFVar fv then return g
    for d in ← getLCtx do
      if d.isImplementationDetail || d.fvarId == fv then continue
      if (← instantiateMVars d.type).containsFVar fv then inHyps := true
      if let some v := d.value? then
        if (← instantiateMVars v).containsFVar fv then return g
  -- (a variable no hypothesis names: as it is)
  if f.isFVar && !inHyps then return g
  if inHyps then
    let loop := (r.getArg! 2).find? fun x =>
      x.isAppOf ``Continuation.whileCond || x.isAppOf ``Continuation.whileBody ||
      x.isAppOf ``Continuation.untilBody || x.isAppOf ``Continuation.repeatBody ||
      x.isAppOf ``Continuation.againBody
    if loop.isSome then return g
  let m ← mkFreshExprSyntheticOpaqueMVar (mkForall `fuel .default (← inferType f) body) (← g.getTag)
  g.assign (mkApp m f)
  let (_, g') ← m.mvarId!.intro1P
  unless inHyps do return g'
  g'.withContext do
    let mut clear := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if fvs.contains d.fvarId || fvs.any t.containsFVar then clear := clear.push d.fvarId
    g'.tryClearMany clear

/-! ### Loops: what the iterations change, found by running them

At the head of a loop no invariant of the user is given for, `exploreLoop` runs the iterations with a
guess: every stack entry (and the data) the same at every iteration. A path back at the head with
another entry makes the guess weaker there (any value of the shapes seen, with the facts of the entry the
paths keep: a dictionary well-formed), and the loop is run again, until every path back fits. The
rule, the way back and the guess are in TvmLean/Proofs/Check/AutoLoop.lean (`check_loop_auto`,
`check_loop_back`), which generated modules import. -/

/-- The shapes of stack entries a loop invariant tells apart; `start`: the slice of a whole cell (`Slice.ofCell`). -/
inductive ValueShape where
  | null | int | nan | cell | slice | start | builder | any
  deriving BEq, Inhabited, Repr

/-- What a loop invariant says of a stack entry. -/
inductive EntryGuess where
  /-- The entry of the loop head. -/
  | same
  /-- A value of one of the shapes, a cell (or the cell a slice is of) with the facts (predicates on the cell);
  `fresh`: with the facts known of the cell at the loop head too, not looked up yet. -/
  | any (shapes : Array ValueShape) (facts : Array Expr) (fresh : Bool)
  deriving Inhabited

/-- What a loop invariant says of the state: the stack entries written out, the top first, and whether
the iterations may set the data (to one that satisfies the invariant of the data). -/
structure LoopGuess where
  entries : Array EntryGuess := #[]
  data : Bool := false
  deriving Inhabited

/-- The loops being run: the guess of each, the variables at its head; the loop to run again. -/
structure LoopRuns where
  next : Nat := 0
  guesses : Std.HashMap Nat LoopGuess := {}
  /-- The number of the loop at a code position: one for all the paths that reach it, so that what is proved of the
  loop on one of them is stated alike on the others. -/
  ids : Std.HashMap UInt64 Nat := {}
  headVars : Std.HashMap Nat FVarIdSet := {}
  /-- The loop whose guess was made weaker by a path back at its head. -/
  again : Option Nat := none
  deriving Inhabited

/-- The loops being run (the tactics of TvmLean/Proofs/Check/AutoLoop.lean read and set it). -/
initialize loopGuesses : IO.Ref LoopRuns ← IO.mkRef {}

/-- Thrown by the exploration of a path back at the head of a loop whose guess was made weaker. -/
initialize loopAgain : InternalExceptionId ← registerInternalExceptionId `checkLoopAgain

/-- `check_loop_auto id`: the loop rule at a loop head with the guess of the loop `id` (`loopGuesses`). -/
syntax (name := checkLoopAuto) "check_loop_auto" num : tactic

/-- `check_loop_back`: a path back at the head of a loop of `check_loop_auto`: by the loop's hypothesis; if
an entry does not fit the guess, the guess made weaker and `LoopRuns.again` set. -/
syntax (name := checkLoopBack) "check_loop_back" : tactic

/-- `check_loop_left id`: the run is out of the loop `id`: the loop is in no register of its state. -/
syntax (name := checkLoopLeft) "check_loop_left" num : tactic

/-- What `explore` remembers of its cuts (`cutGoal`): the code positions it cut at (`runPosKey?`),
where the other paths are cut too, the code positions a path ran from (where another path that
reaches them is cut: a join point), and the theorems it made, by their statement with its variables
abstracted (`cutKey`), which a later cut with the same statement applies instead of running again
(`reuseCut`); the number of such reuses. -/
structure CutMemo where
  positions : IO.Ref (Std.HashSet UInt64)
  visited : IO.Ref (Std.HashSet UInt64)
  thms : IO.Ref (Std.HashMap UInt64 (Array (Expr × Expr)))
  hits : IO.Ref Nat
  /-- The statements of the cuts not proved (`cutKey`): another path that reaches one is reported at
  once, not run again. -/
  failed : IO.Ref (Std.HashMap UInt64 (Array Expr))
  /-- The code positions where a step ran out of its budget, how often. -/
  timeouts : IO.Ref (Std.HashMap UInt64 Nat)
  /-- The rule of a loop invariant of the user (`check_loop_given`), if the invariant's file has one. -/
  givenLoop : Option (TSyntax `tactic) := none
  /-- The first step into a loop after the loop rule. -/
  enterLoop : Option (TSyntax `tactic) := none
  /-- A path back at the head of a loop of `check_loop` or `check_loop_given`. -/
  closeLoop : Option (TSyntax `tactic) := none
  /-- What the iterations of the loops change, by the code position of their heads (`exploreLoop`). -/
  guesses : IO.Ref (Std.HashMap UInt64 LoopGuess)
  /-- The loop whose iterations are run only to see what they change (`exploreLoop`): the paths out of it
  are not run. -/
  scout : Option Nat := none

def CutMemo.new (givenLoop enterLoop closeLoop : Option (TSyntax `tactic) := none) : IO CutMemo :=
  return { positions := ← IO.mkRef {}, visited := ← IO.mkRef {}, thms := ← IO.mkRef {},
           hits := ← IO.mkRef 0, failed := ← IO.mkRef {}, timeouts := ← IO.mkRef {},
           givenLoop, enterLoop, closeLoop, guesses := ← IO.mkRef {} }

/-- What a memo held, to go back to when a loop is run again. -/
def CutMemo.snapshot (m : CutMemo) : IO (IO Unit) := do
  let p ← m.positions.get
  let v ← m.visited.get
  let t ← m.thms.get
  let h ← m.hits.get
  let f ← m.failed.get
  let o ← m.timeouts.get
  return do
    m.positions.set p; m.visited.set v; m.thms.set t; m.hits.set h; m.failed.set f; m.timeouts.set o

/-- The code position of the run in the goal `g`: a hash of its current continuation and of `c0`
(where it returns), if its state is written out. -/
def runPosKey? (g : MVarId) : MetaM (Option UInt64) := do
  let ty ← instantiateMVars (← g.getType)
  let some st := Exec.runState? ty | return none
  unless TvmLean.Exec.isVmStateMk st do return none
  let fields := getStructureFields (← getEnv) ``VmState
  let some iCc := fields.idxOf? `cc | return none
  let some iRegs := fields.idxOf? `regs | return none
  let regs := st.getArg! iRegs
  let c0 := if regs.isAppOfArity ``Regs.mk 7 then regs.getArg! 0 else regs
  return some (mixHash (st.getArg! iCc).hash c0.hash)

/-- The statement `ty` with its variables abstracted (in the order they occur), and its hash. -/
def cutKey (ty : Expr) : MetaM (Expr × UInt64) := do
  let ty ← instantiateMVars ty
  let fvs := (collectFVars {} ty).fvarIds
  let body := ty.abstract (fvs.map mkFVar)
  return (body, body.hash)

/-- The hypotheses `props` of a theorem found in the context: one without unknowns is a hypothesis here, or follows
from them (`dischargeProp?`); one with unknowns (variables the theorem's statement does not mention) is a hypothesis
here that unifies with it (at reducible transparency), the one with the fewest such first, another tried if the
rest is not found with it, `tries` in all. Whether all are found; they are assigned then. -/
def reuseHyps (tries : IO.Ref Nat) (props : List MVarId) : (fuel : Nat) → MetaM Bool
  | 0 => return props.isEmpty
  | fuel + 1 => do
    if props.isEmpty then return true
    let hyps := (← getLCtx).foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d
    let mut open_ : List MVarId := []
    for m in props do
      let ty ← instantiateMVars (← m.getType)
      if ty.hasExprMVar then
        open_ := open_ ++ [m]
        continue
      let known ← hyps.findM? fun d => withReducible (isDefEq ty d.type)
      let pf? ← match known with
        | some d => pure (some d.toExpr)
        | none =>
          if let some (_, a, b) := ty.eq? then
            if ← withReducible (isDefEq a b) then pure (some (← mkEqRefl a)) else dischargeProp? ty
          else dischargeProp? ty
      let some pf := pf? | return false
      m.assign pf
    if open_.isEmpty then return true
    -- the hypotheses each may be
    let mut best : Option (MVarId × Array LocalDecl) := none
    for m in open_ do
      let ty ← instantiateMVars (← m.getType)
      let cands ← hyps.filterM fun d => do
        let s ← saveState
        let ok ← withReducible (isDefEq ty d.type)
        s.restore
        return ok
      if best.all (cands.size < ·.2.size) then best := some (m, cands)
      if cands.size ≤ 1 then break
    let some (m, cands) := best | return false
    let rest := open_.filter (· != m)
    for d in cands do
      let n ← tries.get
      if n == 0 then return false
      tries.set (n - 1)
      let s ← saveState
      if ← withReducible (isDefEq (← instantiateMVars (← m.getType)) d.type) then
        m.assign d.toExpr
        if ← reuseHyps tries rest fuel then return true
      s.restore
    return false

/-- Closes `g` by the theorem `c` of an earlier cut: its conclusion unified with the goal (at reducible
transparency), the hypotheses it was proved over found in the context (`reuseHyps`). Whether it did (nothing kept
if not). -/
def reuseCut (g : MVarId) (c : Expr) : MetaM Bool := g.withContext do
  let s ← saveState
  try
    -- (its binders only: not into `Keeps`, which unfolds to a `∀`)
    let (ms, _, concl) ← forallMetaTelescope (← inferType c)
    let tgt ← instantiateMVars (← g.getType)
    unless ← withReducible (isDefEq concl tgt) do
      if check.debug.get (← getOptions) && check.progress.get (← getOptions) then
        -- the first place the two differ
        let rec firstDiff (a b : Expr) (fuel : Nat) : MetaM String := do
          match fuel with
          | 0 => return "…"
          | k + 1 =>
            let a ← instantiateMVars a
            if a.isMVar then return "(an unknown)"
            if a.getAppFn != b.getAppFn || a.getAppNumArgs != b.getAppNumArgs then
              return s!"{(← ppExpr a).pretty.take 600}  ≠  {(← ppExpr b).pretty.take 600}"
            for (x, y) in a.getAppArgs.zip b.getAppArgs do
              unless ← withReducible (isDefEq x y) do return ← firstDiff x y k
            return s!"(the heads agree) {(← ppExpr a).pretty.take 300}"
        progressLine s!"  reuseCut: differs at {← firstDiff concl tgt 64}"
      throwError "cut: statement"
    -- the hypotheses, which also fix the variables the statement does not mention (those of the
    -- hypotheses only)
    let mut props : List MVarId := []
    for m in ms do
      if ← m.mvarId!.isAssigned then continue
      if ← isProp (← instantiateMVars (← inferType m)) then props := props ++ [m.mvarId!]
    let tries ← IO.mkRef 400
    unless ← reuseHyps tries props (props.length + 1) do throwError "cut: a hypothesis"
    -- the variables left the theorem's proof only names (the statement and the hypotheses it is
    -- proved over do not): any of their type, a variable here or its default
    for m in ms do
      if ← m.mvarId!.isAssigned then continue
      let mty ← instantiateMVars (← inferType m)
      if mty.hasExprMVar then throwError "cut: a variable of an open type {← ppExpr mty}"
      let mut found := false
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        if ← withReducible (isDefEq mty d.type) then
          m.mvarId!.assign d.toExpr
          found := true
          break
      unless found do
        let some v ← observing? (mkAppOptM ``Inhabited.default #[mty, none])
          | throwError "cut: a variable {← ppExpr mty}"
        m.mvarId!.assign v
    let pf ← instantiateMVars (mkAppN c ms)
    if pf.hasExprMVar then throwError "cut: left"
    g.assign pf
    return true
  catch ex =>
    if check.debug.get (← getOptions) && check.progress.get (← getOptions) then
      progressLine s!"  reuseCut: {((← ex.toMessageData.toString).take 1500)}"
    s.restore
    return false

/-- What stands for the theorem of a cut while a loop is run only to see what its iterations change
(`CutMemo.scout`): the statement `mkAuxTheorem ty pf` would have, admitted. The paths out of the loop are admitted
in `pf`, and nothing of that run is kept: no declaration is made. The term for `ty`, and the function in it (for
`CutMemo.thms`). -/
def scoutTheorem (ty pf : Expr) : MetaM (Expr × Expr) := do
  let r ← Closure.mkValueTypeClosure ty pf true
  let c ← mkSorry (r.type.instantiateLevelParamsArray r.levelParams r.levelArgs) (synthetic := true)
  return (mkAppN c r.exprArgs, c)

/-- Cuts the path at the goal `g`: its run with the gas, the loaded cells, the steps run, the
libraries loaded (`generalizeGas`), the actions written (`generalizeC5`) and the fuel
(`generalizeFuel`) made variables, over the hypotheses it uses, is proved as an auxiliary theorem
(`mkAuxTheorem`, checked by the kernel on its own) by `sub`, and closes `g`. The reports of `sub`
(then `g` is left open: the whole check fails). A path that reaches the statement of an earlier cut
is closed by its theorem instead (`memo`, `reuseCut`): the paths that meet there share the rest of
the run. -/
def cutGoal (memo : CutMemo) (g : MVarId) (sub : List MVarId → TacticM (Array MessageData)) :
    TacticM (Array MessageData) := do
  let tag ← g.getTag
  let opts ← getOptions
  let reuse := check.reuse.get opts
  let g ← generalizeGas g reuse
  let g ← if reuse then generalizeC5 g else pure g
  let g ← if reuse && check.cutFuel.get opts then generalizeFuel g else pure g
  g.withContext do
  let ty ← instantiateMVars (← g.getType)
  -- the theorem of an earlier cut with the same statement, if one applies here
  let (key, h) ← cutKey ty
  -- with `check.debug`: the statement of a cut at a join point, to compare with the others there
  if check.debug.get (← getOptions) && check.progress.get (← getOptions) then
    let hs ← (← getLCtx).foldlM (init := "") fun acc d => do
      if d.isImplementationDetail then return acc
      return acc ++ s!"\n    {d.userName} : {← ppExpr d.type}"
    progressLine s!"cut-statement {h} at {← describePos tag}:{hs}\n  ⊢ {← ppExpr ty}\nend-cut-statement"
  for (k, c) in (← memo.thms.get).getD h #[] do
    if reuse && k == key then
      if ← reuseCut g c then
        memo.hits.modify (· + 1)
        progressLine s!"a cut at {← describePos tag}: the theorem of an earlier cut applies"
        return #[]
  if ((← memo.failed.get).getD h #[]).contains key then
    return #[m!"  path: meets an earlier path that is not proved (its report is among these)\n    \
      last step at: {← describePos tag}"]
  let m ← mkFreshExprSyntheticOpaqueMVar ty tag
  let mctx0 ← getMCtx
  let fails ← sub [m.mvarId!]
  unless fails.isEmpty do
    memo.failed.modify fun t => t.insert h ((t.getD h #[]).push key)
    return fails
  let pos ← describePos tag
  progressLine s!"a cut at {pos}: every path proved, its proof term next"
  statusLine s!"theorem\t{pos}"
  let t0 ← IO.monoMsNow
  let pf ← instantiateMVars m
  let t1 ← IO.monoMsNow
  if pf.hasExprMVar then
    let left ← (← getMVarsNoDelayed pf).filterM fun m => return !(← m.isAssigned)
    return #[← report g "a part left unproved" none left.toList]
  if check.progress.get (← getOptions) then
    progressLine s!"a cut at {pos}: its proof term instantiated in {t1 - t0} ms, \
      {← pf.numObjs} objects, depth {pf.approxDepth}"
  -- `zetaDelta`: the let-variables of the context (if any) expanded in the theorem, rather than
  -- sorted out by `Meta.check` of the whole proof (`Closure.preprocess`), which unfolds by `whnf`
  -- what the kernel compares at once and on a long path does not end
  let (c, thm) ←
    if memo.scout.isSome then scoutTheorem ty pf
    else do
      let c ← mkAuxTheorem ty pf (zetaDelta := true)
      pure (c, c.getAppFn)
  -- the assignments made on the paths below are in the theorem: dropped, so that a long run does
  -- not keep every step of every path it has proved
  setMCtx mctx0
  g.assign c
  memo.thms.modify fun t => t.insert h ((t.getD h #[]).push (key, thm))
  progressLine s!"a cut at {pos}: its theorem made (checked by the kernel) in {(← IO.monoMsNow) - t1} ms"
  return #[]

/-- With `check.debugTrace` (not 0): the alternative `tac` (`name`) of the step at `g` again within
`check.debugTrace` thousand heartbeats with the trace classes `check.debugTraceClasses` and
`diagnostics` on; the definitions it unfolded most, its traces by class and its last traces
reported (`logInfo`, or on the checker's output with `check.progress`): where the step spends its
time. Nothing of the attempt kept. -/
def debugTraceAlt (g : MVarId) (name : String) (tac : TSyntax `tactic) : TacticM Unit := do
  let thb := check.debugTrace.get (← getOptions)
  if thb == 0 then return
  let classes := (check.debugTraceClasses.get (← getOptions)).splitOn ","
  let tr0 ← getTraceState
  modifyTraceState fun t => { t with traces := PersistentArray.empty }
  let s2 ← saveState
  modifyThe Meta.State fun st => { st with diag := {} }
  let outcome ← tryCatchRuntimeEx
    (do
      withOptions (fun o => (classes.foldl (fun o c => o.setBool (`trace ++ c.trim.toName) true) o).setBool
          `diagnostics true) do
        let _ ← withCurrHeartbeats <| withTheReader Core.Context
          (fun ctx => { ctx with maxHeartbeats := thb * 1000 }) <|
          Term.withoutErrToSorry (Tactic.run g (evalTactic tac))
      pure "ends")
    (fun ex => do pure s!"fails: {(← ex.toMessageData.toString).take 300}")
  let trs := (← getTraceState).traces.toArray
  -- what `simp` says of the theorems it used and tried (`diagnostics`)
  let mut said := ""
  for msg in (← Core.getMessageLog).toList do
    let m ← msg.data.toString
    if (m.splitOn "tried").length > 1 then said := m.take 6000
  -- the definitions unfolded most (`diagnostics`, for this run only) and the traces by class
  let unfolds := ((← getThe Meta.State).diag.unfoldCounter.toList.toArray.qsort
    (fun a b => a.2 > b.2)).extract 0 25
  let mut byCls : Std.HashMap Name Nat := {}
  for t in trs do
    if let .trace data _ _ := t.msg then byCls := byCls.insert data.cls (byCls.getD data.cls 0 + 1)
  s2.restore
  modifyTraceState fun _ => tr0
  let mut out := s!"check: at {← describePos (← g.getTag)}, {name} traced \
    ({thb}000 heartbeats): {outcome}; unfolded most: {unfolds.toList}; traces by class: \
    {byCls.toList}; {said}; {trs.size} traces, the last:"
  let last := trs.extract (trs.size - min trs.size 30) trs.size
  for i in [0:last.size] do
    let t ← last[i]!.msg.toString
    out := out ++ s!"\n--- trace {trs.size - last.size + i}:\n" ++
      t.take (if i + 1 == last.size then 12000 else 1200)
  if check.progress.get (← getOptions) then progressLine out else logInfo m!"{out}"

/-- With the option `check.debug`: why the step at `g` fails, each of the tactics `alts` (the
alternatives of `check_one_step`) run on its own, its error and the errors it logged reported
(`logInfo`, or on the checker's output with `check.progress`); nothing of the attempts kept. Each
within the heartbeats of a step (`hb` thousands, `check.stepHeartbeats`; 0: no bound), as the step
was tried: else a step that failed for its bound runs again without one, for as long as it takes. -/
def debugStep (g : MVarId) (alts : Array (String × TSyntax `tactic)) (hb : Nat := 0) :
    TacticM Unit := do
  unless check.debug.get (← getOptions) do return
  for (name, tac) in alts do
    let s ← saveState
    let n0 := (← Core.getMessageLog).toList.length
    let r ← tryCatchRuntimeEx
      (do
        let run := Term.withoutErrToSorry (Tactic.run g (evalTactic tac))
        let gs ← if hb == 0 then run else
          withCurrHeartbeats <| withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := hb * 1000 }) run
        let msgs := ((← Core.getMessageLog).toList.drop n0).filter (·.severity == .error)
        let mut m := m!"{gs.length} goal(s) left"
        for msg in msgs do m := m ++ m!"\n  logged: " ++ msg.data
        pure m)
      (fun ex => pure m!"fails: {ex.toMessageData}")
    s.restore
    let m := m!"check: at {← describePos (← g.getTag)}, {name}: {r}"
    -- with `check.progress`, on the checker's output at once (a check that does not end shows it)
    if check.progress.get (← getOptions) then progressLine ((← m.toString).take 4000) else logInfo m
    -- out of heartbeats: again with traces on (`check.debugTrace`), the last traces reported
    if ((← r.toString).splitOn "heartbeats").length > 1 then debugTraceAlt g name tac

/-- A path back at the head of a loop being run, closed by the loop's hypothesis: what is left of it, or `none`
if the goal is not one. Throws `loopAgain` if the loop's guess was made weaker. -/
def loopBack (memo : CutMemo) (g : MVarId) : TacticM (Option (List MVarId)) := do
  loopGuesses.modify ({ · with again := none })
  let s ← saveState
  match ← tryTac g (← `(tactic| check_loop_back)) with
  | some gs => return some gs
  | none =>
    s.restore
    if (← loopGuesses.get).again.isSome then throw (.internal loopAgain)
  let some close := memo.closeLoop | return none
  tryTac g close

/-- At the head of a loop: the loop rule with the invariant of the user, if one holds here; else with an
invariant found by running the iterations (the section above): first only to see what they change
(`CutMemo.scout`: the paths out of the loop not run, nothing kept: no theorem is made, and the messages of the
declarations a step makes go with them), then for the proof. `sub` explores goals.
The reports of the paths not proved, or `none` if the rule does not apply. -/
def exploreLoop (memo : CutMemo) (sub : CutMemo → List MVarId → TacticM (Array MessageData)) (g : MVarId) :
    TacticM (Option (Array MessageData)) := do
  let some enter := memo.enterLoop | return none
  if let some given := memo.givenLoop then
    if let some gs ← tryTac g (← `(tactic| ($given:tactic <;> $enter:tactic))) then return some (← sub memo gs)
  -- an invariant found by running the loop
  let posKey? ← runPosKey? g
  let runs ← loopGuesses.get
  let id := (posKey?.bind fun k => runs.ids.get? k).getD runs.next
  let known ← memo.guesses.get
  let guess0 := (posKey?.bind fun k => known.get? k).getD {}
  loopGuesses.modify fun r => { r with
    next := max r.next (id + 1), guesses := r.guesses.insert id guess0
    ids := match posKey? with | some k => r.ids.insert k id | none => r.ids }
  let idS := Syntax.mkNumLit (toString id)
  let back ← memo.snapshot
  let s ← saveState
  -- (the kernel checks a declaration beside the elaborator: what it says of it comes by these tasks, which
  -- `restore` keeps)
  let tasks := (← getThe Core.State).snapshotTasks
  let undo : TacticM Unit := do
    s.restore
    modifyThe Core.State ({ · with snapshotTasks := tasks })
  let pos ← describePos (← g.getTag)
  let mut seen := (← loopGuesses.get).guesses[id]!.entries.size != 0
  for i in [0:40] do
    let some gs ← tryTac g (← `(tactic| (check_loop_auto $idS <;> $enter:tactic))) | do
      undo
      -- (at a head inside the loop itself, a path back that did not close: the guess it is being run with stays)
      loopGuesses.set runs
      -- why, on the checker's output
      if check.progress.get (← getOptions) then
        let why ← tryCatchRuntimeEx
          (do discard <| Term.withoutErrToSorry (Tactic.run g (evalTactic (← `(tactic| check_loop_auto $idS))))
              pure m!"the first step into the loop fails")
          (fun ex => pure ex.toMessageData)
        undo
        progressLine s!"the loop at {pos}: no invariant found: {(← why.toString).take 300}"
      return none
    let t0 ← IO.monoMsNow
    let r ← tryCatch
      (do
        if seen then
          undo
          return ← share idS enter
        -- to see what the iterations change
        discard <| sub { memo with scout := some id } gs
        return none)
      (fun ex => do
        match ex with
        | .internal k _ =>
          if k == loopAgain && (← loopGuesses.get).again == some id then return none
          undo; back
          throw ex
        | _ => undo; back; throw ex)
    let again := (← loopGuesses.get).again == some id
    if let some fs := r then
      if let some k := posKey? then
        let guess := (← loopGuesses.get).guesses[id]!
        memo.guesses.modify (·.insert k guess)
      return some fs
    undo
    back
    loopGuesses.modify ({ · with again := none })
    -- (a guess that failed in the proof, from any entries that have it, is tried there again: a run from the entries
    -- the loop was reached with would find nothing)
    seen := seen || !again
    progressLine s!"the loop at {pos}: run {i + 1} ({(← IO.monoMsNow) - t0} ms): \
      {if again then "an iteration changes more than guessed" else "its invariant found"}"
  return none
where
  /-- The proof, once the invariant is found: each goal the loop rule leaves (the head with any entries that have
  the invariant, the loop's hypothesis) is cut before its first step: what it says does not depend on the entries
  the loop was reached with, so the paths that reach the loop with others share its theorem. -/
  share (idS : Syntax.NumLit) (enter : TSyntax `tactic) : TacticM (Option (Array MessageData)) := do
    let some gs ← tryTac g (← `(tactic| check_loop_auto $idS)) | return none
    let mut fs := #[]
    for g' in gs do
      let run (gs : List MVarId) : TacticM (Array MessageData) := do
        let mut fs := #[]
        for g in gs do
          match ← tryTac g enter with
          | some gs => fs := fs ++ (← sub memo gs)
          | none => fs := fs.push (← report g "the first step into the loop fails" none [g])
        return fs
      let clean ← g'.withContext do
        match ← keepsParts? (← instantiateMVars (← g'.getType)) with
        | some (_, r) => pure (r.isAppOfArity ``VmState.runWith 3 && !(r.getArg! 1).isRawNatLit &&
            (r.getArg! 1).nat?.isNone)
        | none => pure false
      fs := fs ++ (← if clean && check.reuse.get (← getOptions) then cutGoal memo g' run else run [g'])
    return some fs

/-- The code position of the last step at the goal `g`; where no step has noted one, where its run stands, as in a
report. -/
def whereAt (g : MVarId) : MetaM String := do
  let pos ← describePos (← g.getTag)
  if pos == "(unknown)" then
    if let some s ← g.withContext (do stuckAt (← instantiateMVars (← g.getType))) then return s!"(unknown) {s}"
  return pos

/-- Every path from the goals `goals` (`check_one_step` as `step`), each end closed (`finishLeaf`);
a path is cut (`cutGoal`) every `cut` steps and at join points (`memo`), at most `depth` cuts deep;
at most `budget` steps in all. `root`: the code position of the cut whose goal `goals` is (no join
point there: its steps before the instruction runs, as the split of the fuel, stay there). The
reports of the paths not proved. -/
def explore (memo : CutMemo) (step : TSyntax `tactic) (args : Array Syntax) (cut : Nat) (budget : IO.Ref Nat)
    (alts : Array (String × TSyntax `tactic) := #[]) (root : Option UInt64 := none) :
    (depth : Nat) → List MVarId → TacticM (Array MessageData)
  | depth, goals => do
    -- the goals to explore, the last first, each with its steps since the last cut
    let mut work : Array (MVarId × Nat) := goals.toArray.reverse.map (·, 0)
    let mut fails : Array MessageData := #[]
    let progress := check.progress.get (← getOptions)
    let stepHb := check.stepHeartbeats.get (← getOptions)
    let reuse := check.reuse.get (← getOptions)
    let joinVisited := check.joinVisited.get (← getOptions)
    let cutClean := check.cutClean.get (← getOptions)
    let status := (← IO.getEnv "CONTRACT_CHECK_STATUS").isSome
    let t0 ← IO.monoMsNow
    for i in [0:100000000] do
      let some (g, n) := work.back? | break
      work := work.pop
      if ← g.isAssigned then continue
      if progress then
        -- (a goal no step has noted the code position of: where its run stands, as in a report)
        let pos ← whereAt g
        progressLine s!"{(← IO.monoMsNow) - t0} ms, step {i}, depth {depth}, {work.size + 1} open: {pos}"
      -- (a loop run to see what its iterations change: a path out of it is not run)
      if let some id := memo.scout then
        if ← isRunGoal g then
          if (← tryTac g (← `(tactic| check_loop_left $(Syntax.mkNumLit (toString id))))).isSome then
            g.admit
            continue
        else
          g.admit
          continue
      -- a cut every `cut` steps, and at a join point: where an earlier path was cut (after a step),
      -- or where an earlier path ran from (after `cut / 4` steps, so that the path that goes on
      -- from there is not cut at each of its steps), not at `root`: the paths that meet there may
      -- share the theorem of the rest
      let posKey? ← if cut != 0 then runPosKey? g else pure none
      let positions ← memo.positions.get
      -- (at a goal that is a run and nothing else: not in the middle of a step's cases)
      let clean ← do
        match ← keepsParts? (← g.getType) with
        | some (_, r) => pure (r.isAppOfArity ``VmState.runWith 3)
        | none => pure false
      -- the head of a loop: a path back closed by the loop's hypothesis; else a join point (the paths that reach
      -- the loop share its theorem)
      let atHead ← if memo.enterLoop.isNone then pure false
        else pure (← tryTac g (← `(tactic| check_at_loop_head))).isSome
      if atHead then
        if let some gs ← loopBack memo g then
          work := work ++ (gs.reverse.map (·, n + 1)).toArray
          continue
      let mut atJoin := false
      if let some k := posKey? then
        if reuse && clean && root != some k then
          let seen := (← memo.visited.get).contains k
          memo.visited.modify (·.insert k)
          atJoin := atHead || (n ≥ 1 && positions.contains k) || (joinVisited && n ≥ max 2 (cut / 4) && seen)
      -- (the cut every `cut` steps also waits for such a goal, up to `cut` steps more: a statement
      -- in the middle of a step, as its gas check, holds the gas and the steps the step reads)
      if cut != 0 && ((n ≥ cut && (clean || !cutClean || n ≥ 2 * cut)) || atJoin) then
        match depth with
        | d + 1 =>
          if ← isRunGoal g then
            if let some k := posKey? then memo.positions.modify (·.insert k)
            fails := fails ++ (← cutGoal memo g (explore memo step args cut budget alts posKey? d))
            continue
        | 0 => pure ()
      -- the head of a loop: its rule, with the invariant found by running it (`exploreLoop`)
      if atHead then
        if let depth + 1 := depth then
          discard <| tryTac g (← `(tactic| check_mark_pos))
          if let some fs ← exploreLoop memo (fun memo => explore memo step args cut budget alts none depth) g then
            fails := fails ++ fs
            continue
      -- out of steps (`check.maxSteps`) or time: the path is reported where it stands
      let b ← budget.get
      let stop ← if b == 0 then pure (some s!"the {check.maxSteps.get (← getOptions)} steps of the run used up")
        else if ← deadlineOver then pure (some "the time of the check is over")
        else match posKey? with
          -- a third path at a code position whose step ran out of its budget twice is not run there
          | some k => pure (if ((← memo.timeouts.get).getD k 0) ≥ 2 then
              some "the step here ran out of its budget on two earlier paths; not tried again" else none)
          | none => pure none
      if stop.isSome then
        if let some m ← finishLeaf g args stop then fails := fails.push m
        continue
      budget.set (b - 1)
      let pos ← if status then whereAt g else pure ""
      if status then statusLine s!"step\t{work.size + 1}\t{pos}"
      let t1 ← IO.monoMsNow
      let hb1 ← IO.getNumHeartbeats
      -- with `check.debug`, the progress line of each alternative of the step before it is tried:
      -- a step that does not end shows which
      let mut late := false
      let r ← if check.debug.get (← getOptions) && progress then do
          let mut r := none
          for (name, tac) in alts do
            progressLine s!"  trying {name}"
            let t1 ← IO.monoMsNow
            let before ← saveState
            let r' ← tryTacE g tac stepHb
            if let .error true := r' then late := true
            let r' := r'.toOption
            let dt := (← IO.monoMsNow) - t1
            let size (g : MVarId) : MetaM Nat := do (← instantiateMVars (← g.getType)).numObjs
            let sizes ← match r' with
              | some gs => pure s!" ({← size g} -> {← gs.mapM fun g => size g} objects)"
              | none => pure ""
            progressLine s!"  {name}: {if r'.isSome then "applies" else "fails"} in {dt} ms{sizes}"
            -- an alternative that failed after 15 s or more (a later one may apply, as the
            -- loop rule anywhere): where it spent its time (`check.debugTrace`)
            if r'.isNone && dt ≥ 15000 then debugTraceAlt g name tac
            -- the goal of an alternative that took 5 s or more, in full
            if dt ≥ 5000 then
              let after ← saveState
              before.restore
              progressLine s!"  {name} took {dt} ms at:\n{← ppGoal g}\n  end of the goal"
              after.restore
            -- the same for one that applied but took a second or more
            if r'.isSome && dt ≥ 1000 && check.debugTrace.get (← getOptions) != 0 then
              let after ← saveState
              before.restore
              debugTraceAlt g name tac
              after.restore
            if let some gs := r' then
              r := some gs
              break
          pure r
        else do
          let r ← tryTacE g step stepHb
          if let .error true := r then late := true
          pure r.toOption
      if status then
        statusLine s!"done\t{(← IO.monoMsNow) - t1}\t{((← IO.getNumHeartbeats) - hb1) / 1000}\t\
          {if r.isSome then "ok" else if late then "budget" else "end"}\t{pos}"
      match r with
      | some gs => work := work ++ (gs.reverse.map (·, n + 1)).toArray
      | none =>
        if late then if let some k := posKey? then
          memo.timeouts.modify fun t => t.insert k (t.getD k 0 + 1)
        if ← isRunGoal g then debugStep g alts stepHb
        if progress && (← isRunGoal g) then
          -- the goal of a path whose run stops before its end, in full
          progressLine s!"the run stops here:\n{← ppGoal g}"
        let stop := if late then some s!"the step took more than {stepHb} thousand heartbeats" else none
        if let some m ← finishLeaf g args stop then fails := fails.push m
    return fails

/-- `check_paths [hints]`: every path of the run in the goal to its end and every end closed
(`explore`: `check_one_step`, `finishLeaf`), the paths cut every `check.cut` steps into auxiliary
theorems; fails with the report of every path not proved. -/
syntax (name := checkPaths) "check_paths" " [" Lean.Parser.Tactic.simpArg,* "]" (checkLoopInv)* : tactic

@[tactic checkPaths] def evalCheckPaths : Tactic := fun stx => do
  match stx with
  | `(tactic| check_paths [$args,*] $loops:checkLoopInv*) =>
    let step ← `(tactic| check_one_step [$args,*] $loops*)
    let maxSteps := check.maxSteps.get (← getOptions)
    let budget ← IO.mkRef (if maxSteps == 0 then 1000000000 else maxSteps)
    -- the alternatives of `check_one_step`, each on its own (`check.debug`)
    let alts := #[("check_extra_step", ← `(tactic| check_extra_step [$args,*])),
      ("check_havoc", ← `(tactic| check_havoc)),
      ("check_step_finish", ← `(tactic| check_step_finish)),
      ("check_split", ← `(tactic| (check_split <;> (try vm_prune_cheap) <;> (try check_dict_facts)))),
      ("check_fast_step", ← `(tactic| check_fast_step [$args,*])),
      ("check_step", ← `(tactic| (vm_not_at_loop_head; check_mark_pos; check_step [$args,*]))),
      ("vm_fuel", ← `(tactic| (vm_not_at_loop_head; vm_fuel <;>
        try simp only [VmState.runWith_zero, ↓ excnoToIntStop, Excno.toInt]))),
      ("check_step_simp", ← `(tactic| (vm_has_run; check_step_simp [$args,*]))),
      ("check_loop_close", ← `(tactic| check_loop_close)),
      ("check_loop_close_user", ← `(tactic| check_loop_close_user [$args,*])),
      ("check_loop", ← `(tactic| (check_at_loop_head; check_mark_pos; (first | check_loop_any [$args,*] $loops* | check_loop) <;>
          first
            | (simp only [VmState.runWith_zero, ↓ excnoToIntStop, Excno.toInt]; done)
            | simp only [VmState.runWith_zero, ↓ excnoToIntStop, Excno.toInt]
            | check_step [$args,*])))]
    -- no info trees: they would keep the metavariable context before and after every step of
    -- every path (the memory of a long run)
    let enter ← `(tactic| first
      | (simp only [VmState.runWith_zero, ↓ excnoToIntStop, Excno.toInt]; done)
      | simp only [VmState.runWith_zero, ↓ excnoToIntStop, Excno.toInt]
      | check_step [$args,*])
    let given ← if loops.isEmpty then pure none
      else some <$> `(tactic| check_loop_given [$args,*] $loops*)
    let close ← `(tactic| first | check_loop_close | check_loop_close_user [$args,*])
    let memo ← CutMemo.new given (if check.autoLoop.get (← getOptions) then some enter else none) (some close)
    let fails ← withEnableInfoTree false <|
      explore memo step args.elemsAndSeps (check.cut.get (← getOptions)) budget alts none 10000
        (← getUnsolvedGoals)
    if check.progress.get (← getOptions) then
      progressLine s!"cuts: {(← memo.thms.get).fold (fun n _ v => n + v.size) 0} theorems made, \
        {← memo.hits.get} reused, {(← memo.positions.get).size} positions, \
        {(← memo.visited.get).size} visited"
      let parts := (← partTimes.get).toArray.qsort fun a b => a.2.2 > b.2.2
      progressLine s!"parts of the steps (times nest): {", ".intercalate (parts.toList.map fun (p, n, t) =>
        s!"{p} {t / 1000000} ms / {n}")}"
    if fails.isEmpty then setGoals [] else throwReports fails
  | _ => throwUnsupportedSyntax

/-- `check_destruct h [hints]`: unfolds the hypothesis `h` (the invariant of the data) and the
definitions among the hints, takes the hypotheses apart (`destructStep`). -/
elab "check_destruct " h:ident " [" args:Lean.Parser.Tactic.simpArg,* "]" : tactic => withMainContext do
  let mut names : Array Name := #[]
  for a in args.getElems do
    if let some id := a.raw.find? (·.isIdent) then
      try
        let n ← realizeGlobalConstNoOverload id
        if let some (.defnInfo _) := (← getEnv).find? n then names := names.push n
      catch _ => pure ()
  let g ← getMainGoal
  let some d := (← getLCtx).findFromUserName? h.getId | throwError "check_destruct: no {h}"
  let mut g := g
  if let some ty' ← (do
      let ty ← instantiateMVars d.type
      let .const n _ := ty.getAppFn | pure none
      unless n == ``Exists || n == ``And || n == ``Eq do
        if let some ty' ← unfoldDefinition? ty then return some ty'.headBeta
      pure none) then
    g ← g.replaceLocalDeclDefEq d.fvarId ty'
  -- the disjunctions of the invariant (its cases), not those of the context before
  let old := (← getLCtx).getFVarIds.filter (· != d.fvarId)
  replaceMainGoal (← destructUser g names old)

/-- `check_init [hints]`: what modules imported after this one do to the start of a run, the invariant
taken apart and the start state written out (`macro_rules`, e.g. TvmLean/Proofs/Check/Layout.lean: the
layout of the data); nothing here. -/
syntax "check_init" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic
macro_rules
  | `(tactic| check_init [$_args,*]) => `(tactic| skip)

/-- `ran_case [hints]`: one statement `RunsKeep C P stack G` (`TvmLean/Proofs/Check/Tactic.lean`):
the invariant taken apart, the start state written out, the run to the end of every path, every
end closed or reported. -/
syntax (name := ranCase) "ran_case" " [" Lean.Parser.Tactic.simpArg,* "]" (checkLoopInv)* : tactic

open Lean Elab Tactic in
@[tactic ranCase] def evalRanCase : Tactic := fun stx => do
  match stx with
  | `(tactic| ran_case [$args,*] $loops:checkLoopInv*) =>
    -- the binders of the statement (the message or tick-tock, the invariant's parameters) and of
    -- `RunsKeep`, by names a report can show
    let mut g ← getMainGoal
    for _ in [0:64] do
      unless (← instantiateMVars (← g.getType)).isForall do break
      let (_, g') ← g.intro1P
      g := g'
    replaceMainGoal [g]
    -- the loop invariants bound (`loopInv0`, ...) while the parameters of the invariant are still
    -- variables: taking the invariant apart may replace them (`d.publicKey` for `key`)
    let mut loops' : Array (TSyntax `TvmLean.Check.checkLoopInv) := #[]
    for (l, i) in loops.zipIdx do
      let nm := mkIdent (Name.mkSimple s!"loopInv{i}")
      let P : Term := ⟨l.raw[4]⟩
      evalTactic (← `(tactic| let $nm:ident := $P))
      let k : TSyntax `num := ⟨l.raw[2]⟩
      loops' := loops'.push (← `(checkLoopInv| (loop $k := $nm)))
    let loops := loops'
    evalTactic (← `(tactic| first | unfold TvmLean.Check.RunsKeep | unfold TvmLean.Check.RunsKeepActs))
    let (_, gr) ← (← getMainGoal).introN 13
      [`data, `hP, `c7, `gl, `gm, `gc, `gv, `hgv, `libs, `mdd, `mll, `lc, `fuel]
    replaceMainGoal [gr]
    let hP := mkIdent `hP
    let hgv := mkIdent `hgv
    evalTactic (← `(tactic| try dsimp only at $hgv:ident))
    evalTactic (← `(tactic| check_destruct $hP [$args,*]))
    evalTactic (← `(tactic| all_goals try simp only [Nat.reducePow] at *))
    evalTactic (← `(tactic| all_goals simp only [TvmLean.Check.start, computePhaseInit, VmState.initial,
      computePhaseStack, TvmLean.Check.tickTockStack, Regs.initial, Option.getD_some, reduceIte, $args,*]))
    evalTactic (← `(tactic| all_goals check_init [$args,*]))
    evalTactic (← `(tactic| check_paths [$hgv:ident, $args,*] $loops*))
  | _ => throwUnsupportedSyntax

/-- `ran_preserves [hints]`: the obligation of `Reachable.code_fixed` for a closed code literal and
an invariant of the data (`TvmLean.Check.ran_preserves_of`), each kind of transaction by `ran_case`;
fails with the reports of all the kinds that fail. -/
syntax (name := ranPreserves) "ran_preserves" " [" Lean.Parser.Tactic.simpArg,* "]" (checkLoopInv)* :
  tactic

open Lean Elab Tactic in
@[tactic ranPreserves] def evalRanPreserves : Tactic := fun stx => do
  match stx with
  | `(tactic| ran_preserves [$args,*] $loops:checkLoopInv*) =>
    evalTactic (← `(tactic| refine TvmLean.Check.ran_preserves_of (by rfl) ?_ ?_ ?_ ?_ ?_ ?_))
    let kinds := #["an external message, global version from 4", "an external message, global version below 4",
      "an internal message, global version from 4", "an internal message, global version below 4",
      "tick-tock, global version from 4", "tick-tock, global version below 4"]
    let goals ← getGoals
    let mut fails : Array MessageData := #[]
    for (g, i) in goals.zipIdx do
      setGoals [g]
      try
        Term.withoutErrToSorry (evalTactic (← `(tactic| ran_case [$args,*] $loops*)))
        unless (← getUnsolvedGoals).isEmpty do throwError "goals left"
      catch ex =>
        fails := fails.push (m!"{kinds[i]?.getD ""}:\n" ++ ex.toMessageData)
    setGoals []
    unless fails.isEmpty do
      let mut msg := m!"ran_preserves: the invariant is not shown for {fails.size} kind(s) of transaction"
      for m in fails do msg := msg ++ m!"\n" ++ m
      throwError msg
  | _ => throwUnsupportedSyntax

end TvmLean.Check
