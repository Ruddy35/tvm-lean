import TvmLean.Proofs.Exec.FineStep
import TvmLean.Proofs.Exec.FramedDictMut

/-!
# Framed steps after a `COMMIT` too, and what a framed instruction gave

`runWith_framed` (TvmLean/Proofs/Exec/Framed.lean) goes past an instruction whose result the run cannot know (a lookup in
an unknown dictionary) while nothing is committed. `runWith_framed_any` says the same whatever is committed: a run that
ends there keeps the committed state `cs` (`runWith_fine`, TvmLean/Proofs/Exec/FineStep.lean), as a wallet that commits its
sequence number and then works on its dictionary of plugins. And it keeps what the new stack is: `Gives i s s'`, the
instruction `i` run on the stack `s` gives `s'`; without the stack under what `i` takes, `Found i args out`. So "any value
of the dictionary" becomes "the value of the dictionary `d` at the key `k`", for whoever wants to know (the behaviour
map, TvmLean/Proofs/Check/Map.lean).
-/

namespace TvmLean.Framed

open TvmLean

/-- The instruction `i` run on the stack `s` gives the stack `s'`: from some state with that stack (its libraries and its
global version are not said). -/
def Gives (i : Instr) (s s' : Stack) : Prop :=
  ∃ st : VmState, st.stack = s ∧ (ExceptT.run (execInstr i) st).1 = .ok () ∧ (ExceptT.run (execInstr i) st).2.stack = s'

/-- The instruction `i` takes the entries `args` from the stack (the last the top one) and gives the entries `out` in
their place (`Gives`, whatever is under them): what came out of a dictionary, say. -/
def Found (i : Instr) (args out : List Value) : Prop :=
  ∃ s : Stack, Gives i (args.foldl Array.push s) (out.foldl Array.push s)

/-- The outcome of a framed instruction is fine: an exception ends the run, else the run goes on from the state before with
a stack `Ok` that the instruction gives. -/
theorem Fine.of_framed {P : StepResult → Prop} {fuel : Nat} {i : Instr} {Ok : Stack → Prop} {st : VmState}
    (h : ExecFramed i Ok st) (hc2 : st.regs.c2 = .excQuit) (hm : st.librariesMissed = #[])
    (hok : ∀ s' g lc ll ck n, n < fuel → Ok s' → Gives i st.stack s' →
      P (VmState.runWith execInstr n (onward { st with stack := s' } g lc ll ck))) :
    Fine P st.cstate fuel st.librariesRefused st.maxLibraryLoads (ExceptT.run (execInstr i) st) := by
  obtain ⟨hf, ho, he, hn⟩ := h
  have hg : (ExceptT.run (execInstr i) st).1 = .ok () → Gives i st.stack (ExceptT.run (execInstr i) st).2.stack :=
    fun h => ⟨st, rfl, h, rfl⟩
  generalize hx : ExceptT.run (execInstr i) st = x at hf ho he hn hg ⊢
  obtain ⟨r, s⟩ := x
  simp only at hf ho he hn hg
  refine ⟨by rw [hf], by rw [hf], fun h => (hn h).trans hm, ?_⟩
  cases r with
  | error e => exact ⟨he e rfl, by show s.regs.c2 = _; rw [hf]; exact hc2⟩
  | ok u =>
    intro g lc ll ck n hlt
    have e : onward s g lc ll ck = onward { st with stack := s.stack } g lc ll ck := by
      unfold onward
      rw [hf]
    rw [e]
    exact hok s.stack g lc ll ck n hlt (ho rfl) (hg rfl)

/-- The state a framed instruction is left in, run from `st` (the code after it `rest`), with the stack `s'`. -/
def afterAny (st : VmState) (rest : Slice) (s' : Stack) (g : GasLimits) (lc : Array (Array UInt8)) (ll : Array BitString)
    (ck : Nat) : VmState :=
  { st with stack := s', cc := .plain rest, gas := g, loadedCells := lc, loadedLibraries := ll, chainJumps := 0,
            handlingExc := false, steps := st.steps + 1, chksgnCounter := ck, librariesRefused := #[], librariesMissed := #[] }

/-- **A run from a state about to run a framed instruction**, whatever is committed: if `P` holds of every result that keeps
the committed state and of every run from the state after the instruction (any stack `Ok` that the instruction gives, gas,
loaded cells and libraries, count of signatures), it holds of the run. -/
theorem runWith_framed_any {i : Instr} {Ok : Stack → Prop} {cs : CommittedState} {st : VmState} {code rest : Slice}
    (h : AtFine cs i st code rest) (hF : ∀ st0 : VmState, st0.stack = st.stack → ExecFramed i Ok st0)
    (hc2 : st.regs.c2 = .excQuit) (hr : st.librariesRefused = #[]) (hm : st.librariesMissed = #[])
    {P : StepResult → Prop} (hP : ∀ r : StepResult, r.state.cstate = cs → P r) {fuel : Nat}
    (hok : ∀ s' g lc ll ck n, n < fuel → Ok s' → Gives i st.stack s' →
      P (VmState.runWith execInstr n (afterAny st rest s' g lc ll ck))) :
    P (VmState.runWith execInstr fuel st) := by
  refine runWith_fine h hr hm (Ends.all hP h.com) (fun g R => ?_)
  have hcs : (before st rest g R).cstate = cs := h.com
  rw [← hcs]
  exact Fine.of_framed (hF _ rfl) hc2 rfl fun s' g lc ll ck n hn h1 h2 => hok s' g lc ll ck n hn h1 h2

/-- `Gives` without the stack under the entries taken and given. -/
theorem Gives.found {i : Instr} {s : Stack} {args out : List Value}
    (h : Gives i (args.foldl Array.push s) (out.foldl Array.push s)) : Found i args out := ⟨s, h⟩

end TvmLean.Framed
