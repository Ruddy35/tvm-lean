import TvmLean.Proofs.Exec.FramedDict

/-!
# `DICTGET` with a slice key on any dictionary, framed

The lookup by a slice key (`267 PUSHINT DICTGET`: a `map<address, V>` of Tolk) in a dictionary a run does
not know, as TvmLean/Proofs/Exec/FramedDict.lean does the integer keys: the value found and `-1`, or `0`; an
exception of code 2 or more (range_chk, cell_und for a key shorter than its length or a cell of the
dictionary, dict_err).

* `dictGetSlice_framed`, `runWith_dictGetSlice`, tactic `vm_dict_get_slice_any`.
-/

namespace TvmLean.Framed

open TvmLean

/-- `DICTGET` (not `REF`) with the slice key `k` on the stack `s k root n`. -/
theorem run_dictGetSlice (st : VmState) (s : Stack) (k : Slice) (root : Cell) (n : Int) (unsigned : Bool)
    (hs : st.stack = ((s.push (.slice k)).push (.cell root)).push (.int (.num n))) :
    ExceptT.run (execInstr (.dictGet false unsigned false)) st =
      if 0 ≤ n ∧ n ≤ 1023 then
        if k.haveBits n.toNat = true then
          ExceptT.run (DictTail.getTail (some root) (k.readBits n.toNat) false) { st with stack := s }
        else (.error .cellUnd, { st with stack := s })
      else (.error .rangeChk, { st with stack := (s.push (.slice k)).push (.cell root) }) := by
  rw [DictTail.getHandler_eq]
  by_cases hn : 0 ≤ n ∧ n ≤ 1023
  · have hn1 : ¬ n < 0 := by omega
    have hn' : ¬ n.toNat > 1023 := by omega
    rw [if_pos hn]
    by_cases hk : k.haveBits n.toNat = true
    · vm_simp [DictTail.dictGet, hs, hk, hn1, hn', VM.popMaybeCell]
    · vm_simp [DictTail.dictGet, hs, hk, hn1, hn', VM.popMaybeCell]
  · rw [if_neg hn]
    by_cases h1 : n < 0
    · vm_simp [DictTail.dictGet, hs, h1]
    · have h2 : n.toNat > 1023 := by omega
      vm_simp [DictTail.dictGet, hs, h1, h2]

/-- **`DICTGET` with a slice key on any root cell is framed.** -/
theorem dictGetSlice_framed (st : VmState) (s : Stack) (k : Slice) (root : Cell) (n : Int) (unsigned : Bool)
    (hs : st.stack = ((s.push (.slice k)).push (.cell root)).push (.int (.num n))) :
    ExecFramed (.dictGet false unsigned false) (DictOk s) st := by
  have e := run_dictGetSlice st s k root n unsigned hs
  have hframe : ∀ s0, Frame st { st with stack := s0 } := fun _ => rfl
  split at e
  · split at e
    · obtain ⟨g1, g2, g3, g4⟩ := Steps.getTail root (k.readBits n.toNat) { st with stack := s }
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e]
      · exact (hframe s).trans g1
      · exact fun h => g2 () h
      · exact g3
      · exact g4
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e]
      · exact hframe _
      · intro h; cases h
      · intro e' h; cases h; decide
      · exact fun _ => rfl
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e]
    · exact hframe _
    · intro h; cases h
    · intro e' h; cases h; decide
    · exact fun _ => rfl

/-- **A run from `DICTGET` with a slice key on any dictionary** (as `runWith_dictGetInt`). -/
theorem runWith_dictGetSlice {st : VmState} {code rest : Slice} {s : Stack} {key : Slice} {root : Cell} {n : Int}
    {unsigned : Bool} (hcc : st.cc = .plain code) (hcp : st.cp = 0) (hbits : code.bitsRemaining ≠ 0)
    (hver : cp0RequiredVersion code.opcode24 ≤ st.globalVersion)
    (hdec : ∃ k, decodeCp0WithBits code = .ok (.dictGet false unsigned false, k, rest))
    (hchain : st.chainJumps < freeNestedContJump) (hc2 : st.regs.c2 = .excQuit)
    (hcom : st.cstate.committed = false) (hr : st.librariesRefused = #[]) (hm : st.librariesMissed = #[])
    (hs : st.stack = ((s.push (.slice key)).push (.cell root)).push (.int (.num n)))
    (P : StepResult → Prop) (hP : ∀ r : StepResult, r.state.cstate.committed = false → P r) (fuel : Nat)
    (hfound : ∀ (v : Slice) g lc ll k, k < fuel →
      P (VmState.runWith execInstr k (after st rest ((s.push (.slice v)).push (.int (.num (-1)))) g lc ll)))
    (hnone : ∀ g lc ll k, k < fuel →
      P (VmState.runWith execInstr k (after st rest (s.push (.int (.num 0))) g lc ll))) :
    P (VmState.runWith execInstr fuel st) :=
  runWith_framed (Ok := DictOk s)
    ⟨hcc, hcp, hbits, hver, hdec, hchain, hc2, hcom,
      fun st0 h1 _ => dictGetSlice_framed st0 s key root n unsigned (h1.trans hs)⟩ hr hm P hP fuel
    (fun s' g lc ll k hk h => by
      rcases h with ⟨v, rfl⟩ | rfl
      · exact hfound v g lc ll k hk
      · exact hnone g lc ll k hk)

end TvmLean.Framed

namespace TvmLean

open Lean Meta Elab Tactic in
/-- `vm_dict_get_slice_any`: as `vm_dict_get_any`, for `DICTGET` with a slice key. -/
elab "vm_dict_get_slice_any" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some r := t.find? (·.isAppOfArity ``VmState.runWith 3) | throwError "vm_dict_get_slice_any: no run in the goal"
  let fuel := r.getArg! 1
  let S := r.getArg! 2
  let (_, iE, _, hbitsNe, hverLe, hdecEx) ← Exec.framedFacts S
  let iE ← whnfR iE
  unless iE.isAppOfArity ``Instr.dictGet 3 do throwError "vm_dict_get_slice_any: the instruction is {iE}, not DICTGET"
  unless (iE.getArg! 0).isConstOf ``Bool.false && (iE.getArg! 2).isConstOf ``Bool.false do
    throwError "vm_dict_get_slice_any: not DICTGET with a slice key"
  let stk ← whnfR (← mkAppM ``VmState.stack #[S])
  unless stk.isAppOfArity ``Array.push 3 do throwError "vm_dict_get_slice_any: the stack is not written out"
  let s1 ← whnfR (stk.getArg! 1)
  unless s1.isAppOfArity ``Array.push 3 do throwError "vm_dict_get_slice_any: the stack is not written out"
  let s2 ← whnfR (s1.getArg! 1)
  unless s2.isAppOfArity ``Array.push 3 do throwError "vm_dict_get_slice_any: the stack is not written out"
  let vn ← whnfR (stk.getArg! 2)
  let vroot ← whnfR (s1.getArg! 2)
  let vkey ← whnfR (s2.getArg! 2)
  unless vroot.isAppOfArity ``Value.cell 1 && vkey.isAppOfArity ``Value.slice 1 && vn.isAppOfArity ``Value.int 1 do
    throwError "vm_dict_get_slice_any: the stack"
  let n ← whnfR vn.appArg!
  unless n.isAppOfArity ``IntVal.num 1 do throwError "vm_dict_get_slice_any: the key length"
  let motive ← withLocalDeclD `r (mkConst ``StepResult) fun rv => do
    mkLambdaFVars #[rv] ((← kabstract t r).instantiate1 rv)
  let refl (e : Expr) : MetaM Expr := mkEqRefl e
  let hcc ← refl (← mkAppM ``VmState.cc #[S])
  let hcp ← refl (← mkAppM ``VmState.cp #[S])
  let hchain ← Exec.decideProof (← mkAppM ``LT.lt #[← whnfCore (← whnfR (← mkAppM ``VmState.chainJumps #[S])),
    mkConst ``freeNestedContJump])
  let hc2 ← refl (← mkAppM ``Regs.c2 #[← mkAppM ``VmState.regs #[S]])
  let hcom ← refl (← mkAppM ``CommittedState.committed #[← mkAppM ``VmState.cstate #[S]])
  let hr ← refl (← mkAppM ``VmState.librariesRefused #[S])
  let hm ← refl (← mkAppM ``VmState.librariesMissed #[S])
  let hs ← refl (← mkAppM ``VmState.stack #[S])
  let f ← mkAppOptM ``Framed.runWith_dictGetSlice #[S, none, none, s2.getArg! 1, vkey.appArg!, vroot.appArg!,
    n.appArg!, iE.getArg! 1, hcc, hcp, hbitsNe, hverLe, hdecEx, hchain, hc2, hcom, hr, hm, hs, motive]
  let (f1, goals1) ← Exec.applyRest f 1 #[fuel]
  let (pf, goals2) ← Exec.applyRest f1 2 #[]
  let goals := goals1 ++ goals2
  unless ← isDefEq (← inferType pf) t do throwError "vm_dict_get_slice_any: the goal is not a property of the run"
  g.assign pf
  replaceMainGoal goals.toList

end TvmLean
