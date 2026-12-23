import TvmLean.Proofs.Exec.FramedStdAddr
import TvmLean.Proofs.Exec.FineStep
import TvmLean.Proofs.Contracts.Bits
import TvmLean.Proofs.Exec.Spec.DictSet

/-!
# `REWRITESTDADDR` by the address it reads

`Slice.stdAddr s gv`: the workchain and the 256-bit account of the standard (or variable, 256-bit) address the slice
`s` consists of, as `REWRITESTDADDR{Q}` reads it (C++ `util::parse_std_addr`, tonops.cpp:1779-1813), or none if it is
none. The instruction is a `match` on it (`run_rewriteStdAddr`): on an address of which the run knows no bits, or
not enough, a fast step (TvmLean/Proofs/Check/FastStep.lean) splits on it and keeps what was read as a hypothesis
`Slice.stdAddr s gv = some (wc, a)`, with `a < 2 ^ 256` (`Slice.stdAddr_lt`).
-/

namespace TvmLean

/-- The address `REWRITESTDADDR` reads in the slice `s`. -/
def Slice.stdAddrE (s : Slice) (gv : Nat) : Except Excno (Int × Nat) := do
  let (tup, rest) ← s.parseMessageAddr gv
  if rest.bitsRemaining != 0 || rest.refsRemaining != 0 then
    throw .cellUnd
  if tup.size != 4 then
    throw .cellUnd
  match tup[0]!, tup[1]!, tup[2]!, tup[3]! with
  | .int (.num t), pfxVal, .int (.num wc), .slice addr =>
      if t != 2 && t != 3 then
        throw .cellUnd
      let hash ← rewriteMessageAddr256 addr pfxVal
      return (wc, hash)
  | _, _, _, _ =>
      throw .cellUnd

theorem Slice.stdAddrE_errCellUnd (s : Slice) (gv : Nat) : ErrCellUnd (s.stdAddrE gv) := by
  unfold Slice.stdAddrE
  repeat' (first
    | exact ErrCellUnd.ok _ | exact ErrCellUnd.pure _ | exact ErrCellUnd.throw
    | exact Slice.parseMessageAddr_errCellUnd _ _ | exact rewriteMessageAddr256_errCellUnd _ _
    | (refine ErrCellUnd.bind ?_ (fun _ => ?_)) | (refine ErrCellUnd.ite ?_ ?_) | split)

/-- **The standard address in the slice `s`**: its workchain and account; none if it is no such address. -/
@[irreducible] def Slice.stdAddr (s : Slice) (gv : Nat) : Option (Int × Nat) := (s.stdAddrE gv).toOption

/-- What `r` gives is less than `2 ^ 256`. -/
private def Lt256 (r : Except Excno Nat) : Prop := ∀ a, r = .ok a → a < 2 ^ 256

private theorem Lt256.bind {α : Type} {x : Except Excno α} {f : α → Except Excno Nat} (hf : ∀ a, x = .ok a → Lt256 (f a)) :
    Lt256 (x >>= f) := by
  intro a h
  cases x with
  | error e => cases h
  | ok b => exact hf b rfl a h

private theorem Lt256.pure {n : Nat} (h : n < 2 ^ 256) : Lt256 (Pure.pure n) := by
  intro a h'; cases h'; exact h

private theorem Lt256.throw {e : Excno} : Lt256 (MonadExcept.throw e) := by
  intro a h; cases h

theorem rewriteMessageAddr256_lt {addr : Slice} {pfx : Value} {a : Nat} (h : rewriteMessageAddr256 addr pfx = .ok a) :
    a < 2 ^ 256 := by
  refine (?_ : Lt256 (rewriteMessageAddr256 addr pfx)) a h
  clear h a
  unfold rewriteMessageAddr256
  by_cases hsz : addr.bitsRemaining = 256
  · have h256 : (addr.readBits 256).size = 256 :=
      Slice.readBits_size_of_haveBits (by simp only [Slice.haveBits, decide_eq_true_eq]; unfold Slice.bitsRemaining at hsz; omega)
    simp only [hsz, bne_self_eq_false, Bool.false_eq_true, if_false]
    refine Lt256.bind fun _ _ => ?_
    split
    · exact Lt256.pure (bitsToNat_lt_of_size h256)
    · rename_i pfx
      split
      · exact Lt256.pure (bitsToNat_lt_of_size h256)
      · rename_i h0
        have hp : (pfx.readBits pfx.bitsRemaining).size = pfx.bitsRemaining :=
          Slice.readBits_size_of_haveBits (by
            simp only [Slice.haveBits, decide_eq_true_eq]; unfold Slice.bitsRemaining at h0 ⊢; omega)
        refine Lt256.bind fun _ _ => ?_
        split
        · exact Lt256.bind fun _ h => by cases h
        · rename_i h1
          refine Lt256.bind fun _ _ => Lt256.pure (bitsToNat_lt_of_size ?_)
          simp only [Array.size_append, hp, Array.drop, Array.size_extract, h256]
          omega
    · exact Lt256.throw
  · have h : (addr.bitsRemaining != 256) = true := by simpa using hsz
    simp only [h, if_true]
    exact Lt256.bind fun _ h => by cases h

/-- The account is a number of 256 bits. -/
theorem Slice.stdAddr_lt {s : Slice} {gv : Nat} {x : Int × Nat} (h : s.stdAddr gv = some x) : x.2 < 2 ^ 256 := by
  unfold Slice.stdAddr at h
  cases hE : s.stdAddrE gv with
  | error e => rw [hE] at h; cases h
  | ok y =>
    rw [hE] at h
    simp only [Except.toOption, Option.some.injEq] at h
    subst h
    unfold Slice.stdAddrE at hE
    dsimp only [bind, Except.bind] at hE
    repeat' (first | (cases hE; done) | split at hE)
    all_goals
      first
        | (cases hE; exact rewriteMessageAddr256_lt (by assumption))
        | (simp only [pure, Except.pure, Except.ok.injEq] at hE; subst hE; exact rewriteMessageAddr256_lt (by assumption))

/-- **`REWRITESTDADDR`/`REWRITESTDADDRQ`** on a slice, by the address it reads. -/
theorem run_rewriteStdAddr (st : VmState) (s : Stack) (sl : Slice) (quiet : Bool) (hs : st.stack = s.push (.slice sl)) :
    ExceptT.run (execInstr (.tonEnvOp (.rewriteStdAddr quiet))) st =
      match sl.stdAddr st.globalVersion with
      | none => if quiet then (.ok (), { st with stack := s.push (.int (.num 0)) }) else (.error .cellUnd, { st with stack := s })
      | some x => (.ok (), { st with stack :=
          if quiet then ((s.push (.int (.num x.1))).push (.int (.num x.2))).push (.int (.num (-1)))
          else (s.push (.int (.num x.1))).push (.int (.num x.2)) }) := by
  rw [Framed.rewriteStdAddr_eq]
  have hpop : ExceptT.run VM.popSlice st = (.ok sl, { st with stack := s }) := by vm_simp [hs, VM.popSlice]
  have hrun : ExceptT.run (execInstrTonEnvRewriteStdAddr (.tonEnvOp (.rewriteStdAddr quiet)) (Pure.pure () : VM Unit)) st =
      ExceptT.run (match sl.stdAddrE st.globalVersion with
        | .ok (wc, addr) => do
            VM.pushSmallInt wc
            VM.pushIntQuiet (.num (Int.ofNat addr)) false
            if quiet then VM.pushSmallInt (-1)
        | .error e => if quiet then VM.pushSmallInt 0 else throw e) { st with stack := s } := by
    have e : execInstrTonEnvRewriteStdAddr (.tonEnvOp (.rewriteStdAddr quiet)) (Pure.pure () : VM Unit) =
        (VM.popSlice >>= fun csr0 => get >>= fun t : VmState => match csr0.stdAddrE t.globalVersion with
          | .ok (wc, addr) => do
              VM.pushSmallInt wc
              VM.pushIntQuiet (.num (Int.ofNat addr)) false
              if quiet then VM.pushSmallInt (-1)
          | .error e => if quiet then VM.pushSmallInt 0 else throw e) := rfl
    rw [e, VM.run_bind, hpop]
    rfl
  rw [hrun]
  have hlt := fun x (h : sl.stdAddr st.globalVersion = some x) => Slice.stdAddr_lt h
  have herr := Slice.stdAddrE_errCellUnd sl st.globalVersion
  unfold Slice.stdAddr at hlt ⊢
  cases hE : sl.stdAddrE st.globalVersion with
  | error e =>
    have he := herr e hE
    subst he
    cases quiet <;> rfl
  | ok x =>
    obtain ⟨wc, a⟩ := x
    have ha := hlt (wc, a) (by rw [hE]; rfl)
    have hfit : IntVal.signedFits257 (.num (Int.ofNat a)) = true := by
      rw [VM.intVal_signedFits257_num, decide_eq_true_eq]
      have h1 : ((a : Nat) : Int) < 2 ^ 256 := by exact_mod_cast ha
      have h2 : (0 : Int) ≤ (a : Int) := Int.natCast_nonneg a
      exact ⟨(by omega : (-2 ^ 256 : Int) ≤ (a : Int)), h1⟩
    simp only [Except.toOption]
    have hpush : VM.pushIntQuiet (.num (Int.ofNat a)) false = VM.push (.int (.num (Int.ofNat a))) := by
      unfold VM.pushIntQuiet; simp only [hfit, if_true]
    rw [hpush]
    cases quiet <;> rfl

end TvmLean

namespace TvmLean.Framed

/-- A `match` on the address a slice has, of which the run does not know it: none, or a workchain and an account. -/
theorem Fine.stdAddr {P : StepResult → Prop} {cs : CommittedState} {fuel : Nat} {R : Array BitString} {mll : Option Nat}
    {sl : Slice} {gv : Nat} (f : Option (Int × Nat) → Except Excno Unit × VmState)
    (hn : sl.stdAddr gv = none → Fine P cs fuel R mll (f none))
    (hs : ∀ wc a, sl.stdAddr gv = some (wc, a) →
      a < 115792089237316195423570985008687907853269984665640564039457584007913129639936 → Fine P cs fuel R mll (f (some (wc, a)))) :
    Fine P cs fuel R mll (f (sl.stdAddr gv)) := by
  cases h : sl.stdAddr gv with
  | none => exact hn h
  | some x => exact hs x.1 x.2 h (Slice.stdAddr_lt h)

/-- The outcome of a `match` on a result the run does not know (the rest after an address read), split. -/
theorem Fine.except {P : StepResult → Prop} {cs : CommittedState} {fuel : Nat} {R : Array BitString} {mll : Option Nat}
    {α : Type} {o o' : Except Excno α} (f : Except Excno α → Except Excno Unit × VmState) (ho : o = o')
    (he : ∀ e, o' = .error e → Fine P cs fuel R mll (f (.error e))) (hs : ∀ a, o' = .ok a → Fine P cs fuel R mll (f (.ok a))) :
    Fine P cs fuel R mll (f o) := by
  subst ho
  cases h : o with
  | error e => exact he e h
  | ok a => exact hs a h

end TvmLean.Framed
