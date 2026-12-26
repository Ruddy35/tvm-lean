import TvmLean.Proofs.Exec.FramedDictSet
import TvmLean.Proofs.Exec.FramedStdAddr
import TvmLean.Proofs.Fast.Run

/-!
# The fees of the configuration, framed

`GETSTORAGEFEE`, `GETGASFEE{,SIMPLE}`, `GETFORWARDFEE{,SIMPLE}` and `GETORIGINALFWDFEE` read the prices of the
configuration (`UNPACKEDCONFIGTUPLE`, `c7[14]`) and compute a fee. A run that does not know the configuration has a path for
each form of each price and each side of each formula: hundreds for the four fees of a governed jetton wallet, and nothing an
invariant says depends on them. Here each is framed (`ExecFramed`): it takes its arguments and leaves an integer, any, or
ends in an exception.
-/

namespace TvmLean.Framed

open TvmLean

theorem ErrReal.takeBits (s : Slice) (n : Nat) : ErrReal (s.takeBitsAsNatCellUnd n) := by
  intro e h
  unfold Slice.takeBitsAsNatCellUnd at h
  split at h
  · cases h
  · cases h; decide

theorem Steps.getUnpackedConfigTuple : Steps VM.getUnpackedConfigTuple (fun _ s s' => s' = s) := by
  unfold VM.getUnpackedConfigTuple
  refine Steps.keep_bind Steps.get (fun st => ?_)
  have keep (v : Array Value) : Steps (Pure.pure v : VM (Array Value)) (fun _ s s' => s' = s) :=
    Steps.mono (Steps.pure _) (fun _ _ _ h => h.2)
  split
  · exact Steps.throw _ (by decide) _
  · dsimp only
    refine Steps.ite_R (fun _ => Steps.throw_bind (by decide)) (fun _ => ?_)
    split
    · exact Steps.throw _ (by decide) _
    · exact Steps.ite_R (fun _ => Steps.throw _ (by decide) _) (fun _ => keep _)
    · exact Steps.throw _ (by decide) _
  · exact Steps.throw _ (by decide) _

macro_rules
  | `(tactic| steps_keep) => `(tactic| exact Steps.getUnpackedConfigTuple)

theorem parseMsgPrices_real (s : Slice) : ErrReal (parseMsgPrices s) := by
  unfold parseMsgPrices
  repeat' (first
    | exact ErrReal.takeBits _ _ | exact ErrReal.pure _ | exact ErrReal.throw (by decide)
    | (refine ErrReal.bind ?_ (fun _ => ?_)) | (refine ErrReal.ite ?_ ?_) | split | (dsimp only))

theorem Steps.getMsgPrices (mc : Bool) : Steps (VM.getMsgPrices mc) (fun _ s s' => s' = s) := by
  unfold VM.getMsgPrices
  refine Steps.keep_bind Steps.getUnpackedConfigTuple (fun _ => ?_)
  dsimp only
  split
  · split
    · exact Steps.mono (Steps.pure _) (fun _ _ _ h' => h'.2)
    · rename_i e he
      exact Steps.throw _ (parseMsgPrices_real _ e he) _
  all_goals exact Steps.throw _ (by decide) _

set_option maxHeartbeats 1000000 in
theorem Steps.getGasPrices (mc : Bool) : Steps (VM.getGasPrices mc) (fun _ s s' => s' = s) := by
  unfold VM.getGasPrices
  refine Steps.keep_bind Steps.getUnpackedConfigTuple (fun _ => ?_)
  dsimp only
  split
  · split
    · exact Steps.mono (Steps.pure _) (fun _ _ _ h' => h'.2)
    · rename_i e he
      refine Steps.throw _ ?_ _
      revert he
      refine (?_ : ErrReal _) e
      repeat' (first
        | exact ErrReal.takeBits _ _ | exact ErrReal.pure _ | exact ErrReal.throw (by decide)
        | (refine ErrReal.bind ?_ (fun _ => ?_)) | (refine ErrReal.ite ?_ ?_) | split | (dsimp only))
  all_goals exact Steps.throw _ (by decide) _

macro_rules
  | `(tactic| steps_keep) => `(tactic| first | exact Steps.getMsgPrices _ | exact Steps.getGasPrices _)

theorem Steps.popFinite' : Steps VM.popIntFinite (fun _ s s' => ∃ v, s = s'.push v) := by
  unfold VM.popIntFinite
  refine Steps.mono (Steps.bind (Q := fun _ _ s s' => s' = s) Steps.popInt' (fun v => ?_)) ?_
  · cases v
    · exact Steps.throw _ (by decide) _
    · exact Steps.mono (Steps.pure _) (fun _ _ _ h => h.2)
  · rintro _ s s'' ⟨_, s1, ⟨v, h1⟩, h2⟩
    exact ⟨v, by rw [h1, h2]⟩

theorem Steps.popBool' : Steps VM.popBool (fun _ s s' => ∃ v, s = s'.push v) := by
  unfold VM.popBool
  refine Steps.mono (Steps.bind (Q := fun _ _ s s' => s' = s) Steps.popInt' (fun v => ?_)) ?_
  · split
    · exact Steps.mono (Steps.pure _) (fun _ _ _ h => h.2)
    · rename_i e he
      refine Steps.throw _ ?_ _
      cases v with
      | nan => cases he; decide
      | num n => cases he
  · rintro _ s s'' ⟨_, s1, ⟨v, h1⟩, h2⟩
    exact ⟨v, by rw [h1, h2]⟩

macro_rules
  | `(tactic| steps_pop) => `(tactic| first | exact Steps.popFinite' | exact Steps.popBool')

/-- What a fee instruction leaves on the stack `s` under its arguments: an integer. -/
def FeeOk (s s' : Stack) : Prop := ∃ x : Int, s' = s.push (.int (.num x))

abbrev FeeOk2 (s s' : Stack) : Prop := ∃ (s0 : Stack) (a b : Value), s = (s0.push a).push b ∧ FeeOk s0 s'
abbrev FeeOk3 (s s' : Stack) : Prop := ∃ (s0 : Stack) (a b c : Value), s = ((s0.push a).push b).push c ∧ FeeOk s0 s'
abbrev FeeOk4 (s s' : Stack) : Prop :=
  ∃ (s0 : Stack) (a b c d : Value), s = (((s0.push a).push b).push c).push d ∧ FeeOk s0 s'

theorem Steps.takeBits (s : Slice) (n : Nat) :
    Steps (liftM (s.takeBitsAsNatCellUnd n) : VM (Nat × Slice)) (fun _ s s' => s' = s) := by
  unfold Slice.takeBitsAsNatCellUnd
  split
  · exact Steps.mono (Steps.pure _) (fun _ _ _ h => h.2)
  · exact Steps.throw _ (by decide) _

theorem Steps.pureKeep {α : Type} (a : α) : Steps (Pure.pure a : VM α) (fun _ s s' => s' = s) :=
  Steps.mono (Steps.pure _) (fun _ _ _ h => h.2)

/-- `steps_auto` for a fee: the numbers of its formula are never looked at (`2 ^ 63 - 1` taken apart by the closers of
`steps_auto` overflows the stack; the push of the fee is tried first, not unfolded). -/
local macro "fee_steps" : tactic => `(tactic| repeat' (first
  | (refine Steps.pushIntQuiet_end ?_; intros; first
      | exact ⟨_, _, _, rfl, _, rfl⟩ | exact ⟨_, _, _, _, rfl, _, rfl⟩ | exact ⟨_, _, _, _, _, rfl, _, rfl⟩)
  | (refine Steps.keep_bind ?_ (fun _ => ?_); first
      | exact Steps.get | exact Steps.checkUnderflow _ | exact Steps.getMsgPrices _ | exact Steps.getGasPrices _
      | exact Steps.getUnpackedConfigTuple | exact Steps.takeBits _ _ | exact Steps.pureKeep _)
  | (refine Steps.pop_bind ?_ (fun _ => ?_); first
      | exact Steps.popBool' | exact Steps.popNatUpTo _ | exact Steps.popFinite')
  | (refine Steps.push_end ?_; intros; exact ⟨_, _, _, _, _, rfl, _, rfl⟩)
  | exact Steps.throw_R (by decide)
  | exact Steps.throw_bind (by decide)
  | (refine Steps.ite_bind (fun _ => ?_) (fun _ => ?_))
  | (refine Steps.ite_R (fun _ => ?_) (fun _ => ?_))
  | (unfold VM.pushSmallInt)
  | split
  | (dsimp only)))

/-! ## The handlers -/

/-- `fee_framed name op by handler a b ... on X leaves Ok`: the instruction `op` (its handler `handler`) with the arguments `a b ...` on the stack `X` (`s` under
them) is framed: an integer in their place (`Ok`: `FeeOk2`, ...). -/
local syntax "fee_framed " ident term:max " by " ident ident+ " on " term " leaves " ident : command
local macro_rules
  | `(fee_framed $n $op by $hd $a* on $stk leaves $ok) => do
    let s := Lean.mkIdent `s
    `(set_option maxHeartbeats 8000000 in
      set_option maxRecDepth 3000 in
      theorem $n ($s : Stack) ($a* : Value) (st : VmState) (hs : st.stack = $stk) :
          ExecFramed (.tonEnvOp $op) (FeeOk $s) st := by
        have h : Steps ($hd (.tonEnvOp $op) (Pure.pure ())) (fun _ s s' => $ok s s') := by
          unfold $hd
          dsimp only
          fee_steps
        have he : ExceptT.run (execInstr (.tonEnvOp $op)) st = ExceptT.run ($hd (.tonEnvOp $op) (Pure.pure ())) st := by
          simp only [TvmLean.Exec.reduceExecInstrRun]
          rfl
        obtain ⟨h1, h2, h3, h4⟩ := h st
        rw [← he] at h1 h2 h3 h4
        refine ⟨h1, fun hr => ?_, h3, h4⟩
        have hok := h2 () hr
        rw [hs] at hok
        first
          | (obtain ⟨_, _, _, e, hx⟩ := hok
             obtain ⟨_, e⟩ := Array.push_eq_push.mp e; obtain ⟨_, e⟩ := Array.push_eq_push.mp e
             rw [e]; exact hx)
          | (obtain ⟨_, _, _, _, e, hx⟩ := hok
             obtain ⟨_, e⟩ := Array.push_eq_push.mp e; obtain ⟨_, e⟩ := Array.push_eq_push.mp e
             obtain ⟨_, e⟩ := Array.push_eq_push.mp e
             rw [e]; exact hx)
          | (obtain ⟨_, _, _, _, _, e, hx⟩ := hok
             obtain ⟨_, e⟩ := Array.push_eq_push.mp e; obtain ⟨_, e⟩ := Array.push_eq_push.mp e
             obtain ⟨_, e⟩ := Array.push_eq_push.mp e; obtain ⟨_, e⟩ := Array.push_eq_push.mp e
             rw [e]; exact hx))

fee_framed getGasFee_framed .getGasFee by execInstrTonEnvGetGasFee a b on (s.push a).push b leaves FeeOk2
fee_framed getGasFeeSimple_framed .getGasFeeSimple by execInstrTonEnvGetGasFeeSimple a b on (s.push a).push b leaves FeeOk2
fee_framed getOriginalFwdFee_framed .getOriginalFwdFee by execInstrTonEnvGetOriginalFwdFee a b on (s.push a).push b leaves FeeOk2
fee_framed getForwardFee_framed .getForwardFee by execInstrTonEnvGetForwardFee a b c on ((s.push a).push b).push c leaves FeeOk3
fee_framed getForwardFeeSimple_framed .getForwardFeeSimple by execInstrTonEnvGetForwardFeeSimple a b c on ((s.push a).push b).push c leaves FeeOk3
fee_framed getStorageFee_framed .getStorageFee by execInstrTonEnvGetStorageFee a b c d on (((s.push a).push b).push c).push d leaves FeeOk4

end TvmLean.Framed
