import TvmLean.Proofs.Exec.FineStep

/-!
# Who makes the account pay for the gas

An external message brings no money. The VM runs it on credit (`gas_credit`, 10 000), and the account pays only if the code
says so: `ACCEPT` or `SETGASLIMIT` set the credit to 0 (vm.h `GasLimits::change_limit`); a run that ends with a credit left is
no transaction at all and costs nothing. After one of these instructions the account pays for the whole run, whether it
commits or fails: a contract that accepts before it has checked who writes is emptied by fees, by anybody.

`PaysIf A r`: of the result `r` of a run of some number of steps (`VmState.runWith`): if the run stopped, its steps used up,
in front of such an instruction (`AtAccept`), `A` holds. For every number of steps: **the run comes to no `ACCEPT` and no
`SETGASLIMIT` unless `A`**, whatever happens after it, a failure included. The rules on committed runs (`Keeps`) say nothing of
runs that fail.

That no other instruction ends the credit is read off the model (`GasLimits.changeLimit`, the only function that sets
`gasCredit`, is called by these two alone), not a theorem here.
-/

namespace TvmLean

/-- The instructions after which the account pays for the run. -/
def Instr.paysGas : Instr → Bool
  | .tonEnvOp .accept | .tonEnvOp .setGasLimit => true
  | _ => false

namespace Check

open Framed

/-- A mark in the context of a path that has accepted the gas, for the probe of `contract-check --standard`: it says nothing. -/
def Accepted : Prop := True

/-- The next instruction of the run in the state `st` is `ACCEPT` or `SETGASLIMIT`. -/
def AtAccept (st : VmState) : Prop :=
  ∃ code after cregs cdata i n rest, st.cc = .ordinary code after cregs cdata ∧ code.bitsRemaining ≠ 0 ∧
    decodeCp0WithBits code = .ok (i, n, rest) ∧ i.paysGas = true

/-- If the run stopped in front of an `ACCEPT` or a `SETGASLIMIT` (its steps used up: the exit code `fatal`), `A` holds. -/
def PaysIf (A : Prop) (r : StepResult) : Prop :=
  ∀ st, r = .halt Excno.fatal.toInt st → AtAccept st → A

variable {A : Prop} {cs : CommittedState} {st : VmState}

/-- Where `A` is known, nothing more is to be shown of the run. -/
theorem paysIf_of (h : A) (r : StepResult) : PaysIf A r := fun _ _ _ => h

theorem paysIf_calm (r : StepResult) (_ : r.state.cstate = cs) (h : Calm r) : PaysIf A r := by
  rintro st rfl ⟨_, _, _, _, _, _, _, hcc, _⟩
  rw [h rfl] at hcc
  cases hcc

theorem paysIf_halt {ec : Int} (h : ec ≠ Excno.fatal.toInt) (st : VmState) : PaysIf A (VmState.haltResult ec st) := by
  have := calm_runCont_halt 0 h st
  rw [VmState.runCont_halt] at this
  exact paysIf_calm (cs := (VmState.haltResult ec st).state.cstate) _ rfl this

theorem paysIf_ne {ec : Int} (h : ec ≠ Excno.fatal.toInt) (st : VmState) : PaysIf A (.halt ec st) := by
  rintro st' he _
  cases he
  exact (h rfl).elim

theorem paysIf_ends (h : ¬AtAccept st) : Ends (PaysIf A) cs st :=
  ⟨by rintro st' he ha; cases he; exact (h ha).elim, paysIf_calm⟩

/-- In front of another instruction. -/
theorem notAt_instr {code rest : Slice} {after : Continuation} {cregs : OrdCregs} {cdata : OrdCdata} {i : Instr}
    (hcc : st.cc = .ordinary code after cregs cdata) (hdec : ∃ n, decodeCp0WithBits code = .ok (i, n, rest))
    (h : i.paysGas = false) : ¬AtAccept st := by
  rintro ⟨_, _, _, _, i', _, _, hcc', _, hdec', h'⟩
  rw [hcc] at hcc'
  cases hcc'
  obtain ⟨n, hdec⟩ := hdec
  rw [hdec] at hdec'
  cases hdec'
  rw [h] at h'
  cases h'

/-- At the end of a cell of the code. -/
theorem notAt_end {code : Slice} {after : Continuation} {cregs : OrdCregs} {cdata : OrdCdata}
    (hcc : st.cc = .ordinary code after cregs cdata) (h : code.bitsRemaining = 0) : ¬AtAccept st := by
  rintro ⟨_, _, _, _, _, _, _, hcc', hb, _⟩
  rw [hcc] at hcc'
  cases hcc'
  exact hb h

/-- The continuation is code. -/
def _root_.TvmLean.Continuation.isCode : Continuation → Bool
  | .ordinary .. => true
  | _ => false

theorem notAt_other {c : Continuation} (hcc : st.cc = c) (h : c.isCode = false) : ¬AtAccept st := by
  rintro ⟨_, _, _, _, _, _, _, hcc', _⟩
  rw [← hcc, hcc'] at h
  cases h

/-- The properties of what a run committed say nothing of a run stopped. -/
theorem ends_of_all {P : StepResult → Prop} (h : ∀ r : StepResult, r.state.cstate = cs → P r) (hc : st.cstate = cs) : Ends P cs st :=
  ⟨h _ hc, fun r hr _ => h r hr⟩

theorem dead_of_all {P : StepResult → Prop} (h : ∀ r : StepResult, r.state.cstate = cs → P r) :
    ∀ r : StepResult, r.state.cstate = cs → Calm r → P r := fun r hr _ => h r hr

end Check

end TvmLean
