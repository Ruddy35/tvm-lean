import TvmLean.Proofs.Exec.PaysIf
import TvmLean.Proofs.Check.InMsg
import TvmLean.Proofs.Check.MsgAddr
import TvmLean.Proofs.Check.Loops
import TvmLean.Proofs.Check.Layout
import TvmLean.Proofs.Check.Globals
import TvmLean.Proofs.Layout.Change
import TvmLean.Proofs.Exec.Spec.ParamAny
import TvmLean.Proofs.Check.Sent
import TvmLean.Proofs.Tx.Rules
import TvmLean.Proofs.Check.TimeLimit

/-!
# Checking rules on the transactions of a contract

`RunsRule C P A R K G` states the runs of a contract for an invariant `P` of its data and a rule `R env old c4 c5`
on its transactions (`KeepsRule`, TvmLean/Proofs/Tx/Rules.lean): every run of the code `C` in an environment `e`
(TvmLean/Proofs/Tx/Env.lean) of a kind in `K` and a global version in `G`, from data satisfying `P`, that commits
leaves data satisfying `P`, actions `SENDRAWMSG` and `RAWRESERVE` only, and satisfies `R`. `keepsRule_of`
collects the six kinds. `ran_rule [hints]` proves one of them as `ran_case` (TvmLean/Proofs/Check/Tactic.lean)
does `RunsKeep`, the environment written out: the run then knows

* the parameters `c7[0]` (`Env.Params`): `NOW`, `MYADDR`, `BALANCE`, `INMSG_SRC`, ... push the values of the
  environment (`check_env_param`, a step of `check_extra_step`); an instruction that writes the seed (`RAND`)
  leaves parameters of the same environment (`check_forget_seed`);
* the sender in the message cell (`IntHeader`): `LDMSGADDR` after the four flags of `in_msg_full` reads the bits
  of `e.info.src` (`check_env_src`), the slice `INMSG_SRC` pushes;

and the end of a path that commits must satisfy `R` (`check_rule_close`): the rule unfolded, its hypotheses taken
apart, its witnesses found by unification, the rest from the facts of the path.
-/

namespace TvmLean.Tx.Env

/-! ## The parameters of the environment, read by the run -/

section

variable {e : Env} {code : Cell} {params : Array Value}

/-- The start of a read of `c7[0]`: what the specifications of TvmLean/Proofs/Exec/Spec/TonEnv.lean ask. -/
theorem Params.c7 {st : VmState} (h : e.Params code params) (hc7 : st.regs.c7[0]? = some (.tuple params)) :
    0 < st.regs.c7.size ∧ st.regs.c7[0]! = .tuple params ∧ params.size ≤ 255 := by
  obtain ⟨h0, h1⟩ := Array.getElem?_eq_some_iff.1 hc7
  exact ⟨h0, by rw [getElem!_pos st.regs.c7 0 h0]; exact h1, Nat.le_trans h.size_le (by decide)⟩

theorem Params.run_now (h : e.Params code params) (st : VmState) (hc7 : st.regs.c7[0]? = some (.tuple params)) :
    ExceptT.run (execInstr (.tonEnvOp .now)) st =
      (.ok (), { st with stack := st.stack.push (.int (.num (Int.ofNat e.now))) }) := by
  obtain ⟨h0, h1, h2⟩ := h.c7 hc7
  rw [Spec.now' st params h0 h1 (Nat.lt_of_lt_of_le (by decide) h.size_ge) h2, h.now]

theorem Params.run_blockLt (h : e.Params code params) (st : VmState) (hc7 : st.regs.c7[0]? = some (.tuple params)) :
    ExceptT.run (execInstr (.tonEnvOp .blockLt)) st =
      (.ok (), { st with stack := st.stack.push (.int (.num (Int.ofNat e.blockLt))) }) := by
  obtain ⟨h0, h1, h2⟩ := h.c7 hc7
  rw [Spec.blockLt st params h0 h1 (Nat.lt_of_lt_of_le (by decide) h.size_ge) h2, h.blockLt]

theorem Params.run_lTime (h : e.Params code params) (st : VmState) (hc7 : st.regs.c7[0]? = some (.tuple params)) :
    ExceptT.run (execInstr (.tonEnvOp .lTime)) st =
      (.ok (), { st with stack := st.stack.push (.int (.num (Int.ofNat e.lt))) }) := by
  obtain ⟨h0, h1, h2⟩ := h.c7 hc7
  rw [Spec.lTime st params h0 h1 (Nat.lt_of_lt_of_le (by decide) h.size_ge) h2, h.lt]

theorem Params.run_balance (h : e.Params code params) (st : VmState) (hc7 : st.regs.c7[0]? = some (.tuple params)) :
    ExceptT.run (execInstr (.tonEnvOp .balance)) st =
      (.ok (), { st with stack := st.stack.push (balanceTuple e.balance e.balanceExtra) }) := by
  obtain ⟨h0, h1, h2⟩ := h.c7 hc7
  rw [Spec.balance st params h0 h1 (Nat.lt_of_lt_of_le (by decide) h.size_ge) h2, h.balance]

theorem Params.run_myAddr (h : e.Params code params) (st : VmState) (hc7 : st.regs.c7[0]? = some (.tuple params)) :
    ExceptT.run (execInstr (.tonEnvOp .myAddr)) st =
      (.ok (), { st with stack := st.stack.push (.slice (Slice.ofCell e.myAddr)) }) := by
  obtain ⟨h0, h1, h2⟩ := h.c7 hc7
  rw [Spec.myAddr st params h0 h1 (Nat.lt_of_lt_of_le (by decide) h.size_ge) h2, h.myAddr]

theorem Params.run_configRoot (h : e.Params code params) (st : VmState) (hc7 : st.regs.c7[0]? = some (.tuple params)) :
    ExceptT.run (execInstr (.tonEnvOp .configRoot)) st =
      (.ok (), { st with stack := st.stack.push (.cell e.configRoot) }) := by
  obtain ⟨h0, h1, h2⟩ := h.c7 hc7
  rw [Spec.configRoot st params h0 h1 (Nat.lt_of_lt_of_le (by decide) h.size_ge) h2, h.config]

theorem Params.run_myCode (h : e.Params code params) (hv : 4 ≤ e.gv) (st : VmState)
    (hc7 : st.regs.c7[0]? = some (.tuple params)) :
    ExceptT.run (execInstr (.tonEnvOp .myCode)) st =
      (.ok (), { st with stack := st.stack.push (.cell code) }) := by
  obtain ⟨h0, h1, h2⟩ := h.c7 hc7
  obtain ⟨h3, h4, _⟩ := h.v4 hv
  rw [Spec.myCode st params h0 h1 (Nat.lt_of_lt_of_le (by decide) h3) h2, h4]

theorem Params.run_incomingValue (h : e.Params code params) (hv : 4 ≤ e.gv) (st : VmState)
    (hc7 : st.regs.c7[0]? = some (.tuple params)) :
    ExceptT.run (execInstr (.tonEnvOp .incomingValue)) st =
      (.ok (), { st with stack := st.stack.push (balanceTuple e.value e.valueExtra) }) := by
  obtain ⟨h0, h1, h2⟩ := h.c7 hc7
  obtain ⟨h3, _, h4, _⟩ := h.v4 hv
  rw [Spec.incomingValue st params h0 h1 (Nat.lt_of_lt_of_le (by decide) h3) h2, h4]

theorem Params.run_prevBlocks (h : e.Params code params) (hv : 4 ≤ e.gv) (st : VmState)
    (hc7 : st.regs.c7[0]? = some (.tuple params)) :
    ExceptT.run (execInstr (.tonEnvOp .prevBlocksInfoTuple)) st =
      (.ok (), { st with stack := st.stack.push e.prevBlocks }) := by
  obtain ⟨h0, h1, h2⟩ := h.c7 hc7
  obtain ⟨h3, _, _, _, h4⟩ := h.v4 hv
  rw [Spec.prevBlocksInfoTuple st params h0 h1 (Nat.lt_of_lt_of_le (by decide) h3) h2, h4]

theorem Params.run_storageFees (h : e.Params code params) (hv : 4 ≤ e.gv) (st : VmState)
    (hc7 : st.regs.c7[0]? = some (.tuple params)) :
    ExceptT.run (execInstr (.tonEnvOp .storageFees)) st =
      (.ok (), { st with stack := st.stack.push (.int (.num (Int.ofNat e.storageFees))) }) := by
  obtain ⟨h0, h1, h2⟩ := h.c7 hc7
  obtain ⟨h3, _, _, h4, _⟩ := h.v4 hv
  rw [Spec.storageFees st params h0 h1 (Nat.lt_of_lt_of_le (by decide) h3) h2, h4]

theorem Params.run_duePayment (h : e.Params code params) (hv : 6 ≤ e.gv) (st : VmState)
    (hc7 : st.regs.c7[0]? = some (.tuple params)) :
    ExceptT.run (execInstr (.tonEnvOp .duePayment)) st =
      (.ok (), { st with stack := st.stack.push (.int (.num (Int.ofNat e.duePayment))) }) := by
  obtain ⟨h0, h1, h2⟩ := h.c7 hc7
  obtain ⟨h3, h4⟩ := h.v6 hv
  rw [Spec.duePayment st params h0 h1 (Nat.lt_of_lt_of_le (by decide) h3) h2, h4]

/-- A parameter that a later global version added is not there before it. -/
theorem Params.absent (h : e.Params code params) {k i : Nat} (hv : ¬k ≤ e.gv)
    (hk : (k = 4 ∧ 10 ≤ i) ∨ (k = 6 ∧ 14 ≤ i) ∨ (k = 11 ∧ 17 ≤ i)) : ¬paramOk #[.tuple params] i = true := by
  obtain ⟨h1, h2, h3⟩ := h.below
  have hs : ¬i < params.size := by
    rcases hk with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩
    · have := h1 (by omega); omega
    · have := h2 (by omega); omega
    · have := h3 (by omega); omega
  intro ho
  unfold paramOk at ho
  rw [Bool.and_eq_true] at ho
  have h' : (!decide (255 < params.size) && decide (i < params.size)) = true := ho.2
  rw [Bool.and_eq_true] at h'
  exact hs (of_decide_eq_true h'.2)

/-- `INMSG_*` and `INMSGPARAM i`: the parameter `i` of the message of the environment. -/
theorem Params.run_inMsgParam (h : e.Params code params) (hv : 11 ≤ e.gv) (i : Nat) (hi : i < 10) (st : VmState)
    (hc7 : st.regs.c7[0]? = some (.tuple params)) :
    ExceptT.run (execInstr (.tonEnvOp (.inMsgParam i))) st =
      (.ok (), { st with stack := st.stack.push e.inMsgParams[i]! }) := by
  obtain ⟨h0, h1, h2⟩ := h.c7 hc7
  obtain ⟨h3, h4⟩ := h.v11 hv
  have hs : e.inMsgParams.size = 10 := by
    unfold Env.inMsgParams
    cases e.kind <;> rfl
  rw [Spec.inMsgParam st i params e.inMsgParams h0 h1 (by rw [h3]; decide) h2 h4 (by rw [hs]; exact hi)]

end

/-- The stack of tick-tock (`run_ticktock`): the balance, the address, -1 for tock or 0 for tick, -2. -/
theorem stack_tickTock {e : Env} (h : e.kind = .tick ∨ e.kind = .tock) :
    e.stack = Check.tickTockStack (Int.ofNat e.balance) (bitsToIntSignedTwos e.addr)
      (if e.kind = .tock then -1 else 0) := by
  unfold stack Check.tickTockStack
  rcases h with h | h <;> rw [h] <;> rfl

/-- The body of the message, none for tick-tock: what a condition on the codes installed (`code K`) speaks of. -/
def msgBody (e : Env) : Option Slice :=
  match e.kind with
  | .external | .internal => some e.body
  | .tick | .tock => none

theorem msgBody_external {e : Env} (h : e.kind = .external) : e.msgBody = some e.body := by simp [msgBody, h]
theorem msgBody_internal {e : Env} (h : e.kind = .internal) : e.msgBody = some e.body := by simp [msgBody, h]
theorem msgBody_tickTock {e : Env} (h : e.kind = .tick ∨ e.kind = .tock) : e.msgBody = none := by
  rcases h with h | h <;> simp [msgBody, h]

end TvmLean.Tx.Env

namespace TvmLean.Check

open TvmLean.Tx

/-! ## The statements -/

/-- The runs of `code` in every environment of a kind in `K` and a global version in `G`, from data satisfying
`P`, for any gas limits, libraries, limits, loaded cells and number of steps: a run that commits leaves data
satisfying `P`, an action list satisfying `A` (`fun _ => SafeActs`: `SENDRAWMSG` and `RAWRESERVE` actions only; `fun e => Acts
(K e)`: the last `SETCODE` installs a code satisfying `K e`), and satisfies the rule `R`. `cell`: the code cell of the account,
which `MYCODE` gives: `code`, or its library cell. -/
def RunsRuleOf (cell code : Cell) (P : Option Cell → Prop) (A : Env → Cell → Prop) (R : Env → Cell → Cell → Cell → Prop)
    (K : MsgKind → Prop) (G : Nat → Prop) : Prop :=
  ∀ e : Env, K e.kind → e.WF → G e.gv → ∀ data : Option Cell, P data →
    ∀ params : Array Value, e.Params cell params →
    ∀ (gl gm gc : Int) (libs : Array Cell) (mdd : Nat) (mll : Option Nat) (lc : Array (Array UInt8)) (fuel : Nat),
      KeepsActs P (fun c4 c5 => A e c5 ∧ R e (data.getD Cell.empty) c4 c5) (VmState.runWith execInstr fuel
        (start code (data.getD Cell.empty) e.stack (.tuple params) gl gm gc e.gv libs mdd mll lc))

/-- `RunsRuleOf` of an account whose code is the ordinary cell `code`. -/
abbrev RunsRule (code : Cell) : (Option Cell → Prop) → (Env → Cell → Prop) → (Env → Cell → Cell → Cell → Prop) →
    (MsgKind → Prop) → (Nat → Prop) → Prop := RunsRuleOf code code

/-- **Who pays for the gas**: the runs of `code` in every environment of a kind in `K`, from data satisfying `P`, for any gas
limits, libraries, limits, loaded cells: they come to no `ACCEPT` and no `SETGASLIMIT` unless `A e old`, `old` the data
(`PaysIf`, TvmLean/Proofs/Exec/PaysIf.lean), whether they commit, fail, or have not ended after `fuel` steps. `cell`: the code
cell of the account (`RunsRuleOf`). -/
def RunsPayOf (cell code : Cell) (P : Option Cell → Prop) (A : Env → Cell → Prop) (K : MsgKind → Prop) (G : Nat → Prop) : Prop :=
  ∀ e : Env, K e.kind → e.WF → G e.gv → ∀ data : Option Cell, P data →
    ∀ params : Array Value, e.Params cell params →
    ∀ (gl gm gc : Int) (libs : Array Cell) (mdd : Nat) (mll : Option Nat) (lc : Array (Array UInt8)) (fuel : Nat),
      PaysIf (A e (data.getD Cell.empty)) (VmState.runWith execInstr fuel
        (start code (data.getD Cell.empty) e.stack (.tuple params) gl gm gc e.gv libs mdd mll lc))

/-- `RunsPayOf` of an account whose code is the ordinary cell `code`. -/
abbrev RunsPay (code : Cell) : (Option Cell → Prop) → (Env → Cell → Prop) → (MsgKind → Prop) → (Nat → Prop) → Prop := RunsPayOf code code

/-- The runs of any global version, of some. -/
theorem RunsRuleOf.anyVersion {cell code : Cell} {P : Option Cell → Prop} {A : Env → Cell → Prop} {R : Env → Cell → Cell → Cell → Prop}
    {K : MsgKind → Prop} {G : Nat → Prop} (h : RunsRuleOf cell code P A R K (0 ≤ ·)) : RunsRuleOf cell code P A R K G :=
  fun e hk hwf _ => h e hk hwf (Nat.zero_le _)

/-- Tick-tock (`RunsRule`). -/
def TickTock (k : MsgKind) : Prop := k = .tick ∨ k = .tock

/-- A code that never changes: no `SETCODE`. -/
theorem noCode_of {c5 : Cell} (h : SafeActs c5) : ∀ c, Installs c5 c → False := fun c hi => h.noSetCode c hi.actionIn

/-- **The obligation of an invariant and a rule from the runs of each kind of transaction**, for an account whose code cell
`L` runs the code `C` (`RunsCode`: `C` itself, or a code kept in a library). -/
theorem keepsRule_of {Lib : LibCond} {L C : Cell} {P : Option Cell → Prop} {A : Env → Cell → Prop} {K : Env → Cell → Prop}
    {R : Env → Cell → Cell → Cell → Prop}
    (hC : RunsCode Lib L C) (hA : ∀ e c5, A e c5 → ∀ c, Installs c5 c → K e c)
    (hext : RunsRuleOf L C P A R (· = .external) (4 ≤ ·)) (hextOld : RunsRuleOf L C P A R (· = .external) (· < 4))
    (hint : RunsRuleOf L C P A R (· = .internal) (4 ≤ ·)) (hintOld : RunsRuleOf L C P A R (· = .internal) (· < 4))
    (htt : RunsRuleOf L C P A R TickTock (4 ≤ ·)) (httOld : RunsRuleOf L C P A R TickTock (· < 4)) : KeepsRuleWith Lib L P K R := by
  intro e data c4 c5 hwf hP hr
  obtain ⟨st, ⟨gv, libs, stack, c7, gl, gm, gc, mdd, mll, -, rfl⟩, ⟨hs, ⟨params, hc7, hpar⟩, hgv⟩, hcomm, -,
    rfl, rfl, hl⟩ := hr
  replace hs : stack = e.stack := hs
  replace hgv : gv = e.gv := hgv
  replace hc7 : c7 = .tuple params := by
    have h : (#[c7] : Array Value) = #[.tuple params] := hc7
    exact (List.cons.inj (congrArg Array.toList h)).1
  subst hs hgv hc7
  rcases hC.start (gv := e.gv) (libs := libs) hl with hc | hno
  rotate_left
  · rw [vmFinal_eq, hno] at hcomm; cases hcomm
  rw [hc] at hcomm ⊢
  have hst : ({ computePhaseInit C (data.getD Cell.empty) e.stack #[.tuple params] gl gm gc e.gv with
      libraries := libs, maxDataDepth := mdd, maxLibraryLoads := mll } : VmState) =
      start C (data.getD Cell.empty) e.stack (.tuple params) gl gm gc e.gv libs mdd mll #[] := rfl
  rw [hst, vmFinal_eq] at hcomm ⊢
  have hk : ∀ fuel, KeepsActs P (fun c4 c5 => A e c5 ∧ R e (data.getD Cell.empty) c4 c5) (VmState.runWith execInstr fuel
      (start C (data.getD Cell.empty) e.stack (.tuple params) gl gm gc e.gv libs mdd mll #[])) := by
    intro fuel
    by_cases hv : 4 ≤ e.gv
    · cases hk : e.kind
      · exact hext e hk hwf hv data hP params hpar gl gm gc libs mdd mll #[] fuel
      · exact hint e hk hwf hv data hP params hpar gl gm gc libs mdd mll #[] fuel
      · exact htt e (Or.inl hk) hwf hv data hP params hpar gl gm gc libs mdd mll #[] fuel
      · exact htt e (Or.inr hk) hwf hv data hP params hpar gl gm gc libs mdd mll #[] fuel
    · have hv' : e.gv < 4 := by omega
      cases hk : e.kind
      · exact hextOld e hk hwf hv' data hP params hpar gl gm gc libs mdd mll #[] fuel
      · exact hintOld e hk hwf hv' data hP params hpar gl gm gc libs mdd mll #[] fuel
      · exact httOld e (Or.inl hk) hwf hv' data hP params hpar gl gm gc libs mdd mll #[] fuel
      · exact httOld e (Or.inr hk) hwf hv' data hP params hpar gl gm gc libs mdd mll #[] fuel
  obtain ⟨h4, h5, hR⟩ := hk _ hcomm
  exact ⟨h4, hA e _ h5, hR⟩

open Lean Meta Elab Tactic

/-! ## What the run knows of its environment -/

/-- The hypothesis `h : Env.Params e code params` of the context on the parameters `params`, with its `e` and
`code`. -/
def envParams? (params : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Env.Params 3 && ty.getArg! 2 == params then
      return some (d.toExpr, ty.getArg! 0, ty.getArg! 1)
  return none

/-- The register `c7` of the state `S` written out, and the term `params` if its first entry is `.tuple params` (the others:
the global variables the code has set, `SETGLOB`). -/
def c7Params? (S : Expr) : MetaM (Option (Expr × Expr)) := do
  unless TvmLean.Exec.isVmStateMk S do return none
  let fields := getStructureFields (← getEnv) ``VmState
  let some iR := fields.idxOf? `regs | return none
  let regs := S.getArg! iR
  unless regs.isAppOfArity ``Regs.mk 7 do return none
  let c7 := regs.getArg! 6
  let some (v :: _) := arrayEntries? c7 | return none
  unless v.isAppOfArity ``Value.tuple 1 do return none
  return some (c7, v.appArg!)

/-- The lemma of `Env.Params` that runs the instruction `i` (a read of `c7[0]`), the least global version it needs
and, for `INMSG_*`, the index of the parameter. -/
def envRead? : Instr → Option (Name × Nat × Option Nat)
  | .tonEnvOp .now => some (``Env.Params.run_now, 0, none)
  | .tonEnvOp .blockLt => some (``Env.Params.run_blockLt, 0, none)
  | .tonEnvOp .lTime => some (``Env.Params.run_lTime, 0, none)
  | .tonEnvOp .balance => some (``Env.Params.run_balance, 0, none)
  | .tonEnvOp .myAddr => some (``Env.Params.run_myAddr, 0, none)
  | .tonEnvOp .configRoot => some (``Env.Params.run_configRoot, 0, none)
  | .tonEnvOp .myCode => some (``Env.Params.run_myCode, 4, none)
  | .tonEnvOp .incomingValue => some (``Env.Params.run_incomingValue, 4, none)
  | .tonEnvOp .prevBlocksInfoTuple => some (``Env.Params.run_prevBlocks, 4, none)
  | .tonEnvOp .storageFees => some (``Env.Params.run_storageFees, 4, none)
  | .tonEnvOp .duePayment => some (``Env.Params.run_duePayment, 6, none)
  | .tonEnvOp (.inMsgParam i) => if i < 10 then some (``Env.Params.run_inMsgParam, 11, some i) else none
  | _ => none

/-- The index in `c7[0]` of the parameter that `i` reads (`envRead?`), of one that global version 4, 6 or 11 added. -/
def envIndex : Instr → Nat
  | .tonEnvOp .myCode => 10
  | .tonEnvOp .incomingValue => 11
  | .tonEnvOp .storageFees => 12
  | .tonEnvOp .prevBlocksInfoTuple => 13
  | .tonEnvOp .duePayment => 15
  | _ => 17

/-- `e` with every projection of a structure written out reduced, and `ite`s of literals left: a value of the
environment as the run holds it. -/
def envValue (e : Expr) : MetaM Expr := do
  reduceProjCtors (← whnf (← reduceProjCtors e))

/-- `check_env_param`: the run is about to read a parameter of `c7[0]` that its environment knows
(`Env.Params`, `envRead?`): the instruction pushes the value of the environment. Under a global version the run
does not know to reach the parameter's, split on it first. -/
elab "check_env_param" : tactic => do
  let (g, i, S) ← mainNextInstr "check_env_param"
  let some (lem, k, idx?) := envRead? i | throwError "check_env_param: not a read of the environment"
  let (gPos, gNeg?) ← g.withContext do
    let some (_, params) ← c7Params? S | throwError "check_env_param: c7 is not the parameters"
    let some _ ← envParams? params | throwError "check_env_param: no environment"
    if k == 0 then return (g, none)
    let gvW ← whnfCore (← whnfR (← mkAppM ``VmState.globalVersion #[S]))
    let p ← mkAppM ``LE.le #[mkNatLit k, gvW]
    if (← Exec.omegaFrom? gvW p).isSome then return (g, none)
    if (← Exec.omegaFrom? gvW (mkNot p)).isSome then
      throwError "check_env_param: the global version is below the {k} of the parameter"
    let (pos, neg) ← g.byCases p `hver
    -- below it the parameter is not there
    let neg ← neg.mvarId.withContext do
      let some (c7, params) ← c7Params? S | return neg.mvarId
      let some (h, _, _) ← envParams? params | return neg.mvarId
      let j := mkNatLit (envIndex i)
      let hk ← mkDecideProof (← mkAppM ``Or #[mkAnd (← mkEq (mkNatLit k) (mkNatLit 4)) (← mkAppM ``LE.le #[mkNatLit 10, j]),
        ← mkAppM ``Or #[mkAnd (← mkEq (mkNatLit k) (mkNatLit 6)) (← mkAppM ``LE.le #[mkNatLit 14, j]),
          mkAnd (← mkEq (mkNatLit k) (mkNatLit 11)) (← mkAppM ``LE.le #[mkNatLit 17, j])]])
      let pf ← mkAppM ``Env.Params.absent #[h, mkFVar neg.fvarId, hk]
      let ty := mkNot (← mkEq (← mkAppM ``paramOk #[c7, j]) (mkConst ``Bool.true))
      return (← (← neg.mvarId.assert `habsent ty (← mkExpectedTypeHint pf ty)).intro1P).2
    return (pos.mvarId, some neg)
  let g' ← gPos.withContext do
    let some (c7, params) ← c7Params? S | throwError "check_env_param: c7 is not the parameters"
    let some (h, _, _) ← envParams? params | throwError "check_env_param: no environment"
    let mut pf ← mkAppM lem #[h]
    if k != 0 then
      let gvW ← whnfCore (← whnfR (← mkAppM ``VmState.globalVersion #[S]))
      let some hv ← Exec.omegaFrom? gvW (← mkAppM ``LE.le #[mkNatLit k, gvW])
        | throwError "check_env_param: the global version"
      pf := mkApp pf hv
    if let some j := idx? then
      let hj ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit j, mkNatLit 10])
      pf := mkApp2 pf (mkNatLit j) hj
    -- `∀ st, st.regs.c7 = #[.tuple params] → run = (.ok (), { st with stack := st.stack.push v })`, stated with
    -- `c7` as the state has it and `v` reduced
    let stTy := mkConst ``VmState
    let (ty, val) ← withLocalDeclD `st stTy fun st => do
      let c7st ← mkAppM ``Regs.c7 #[← mkAppM ``VmState.regs #[st]]
      withLocalDeclD `h (← mkEq c7st c7) fun hc => do
        -- (its first entry read off)
        let first (x : Expr) : MetaM Expr := mkAppM ``GetElem?.getElem? #[x, mkNatLit 0]
        let hc0 ← mkEqTrans (← mkCongrArg (← withLocalDeclD `x (← inferType c7) fun x => do mkLambdaFVars #[x] (← first x)) hc)
          (← mkExpectedTypeHint (← mkEqRefl (← first c7)) (← mkEq (← first c7) (← mkAppM ``Option.some #[mkApp (mkConst ``Value.tuple) params])))
        let e := mkApp2 pf st hc0
        let ty0 ← inferType e
        let some (α, lhs, rhs) := ty0.eq? | throwError "check_env_param: the lemma"
        -- the value pushed: the last argument of the `Array.push`
        let some push := rhs.find? (·.isAppOfArity ``Array.push 3) | throwError "check_env_param: the lemma"
        let v := push.getArg! 2
        let v' ← envValue v
        let rhs' := rhs.replace fun x => if x == v then some v' else none
        let ty := mkApp3 (mkConst ``Eq [← getLevel α]) α lhs rhs'
        return (← mkForallFVars #[st, hc] ty, ← mkLambdaFVars #[st, hc] e)
    let (_, g') ← (← gPos.assert `hvm_env ty val).intro1P
    return g'
  replaceMainGoal [g']
  let hI := mkIdent `hvm_env
  evalTactic (← `(tactic| check_mark_pos))
  evalTactic (← `(tactic| try (vm_fuel <;> try simp only [VmState.runWith_zero, ↓ excnoToIntStop, Excno.toInt])))
  let mut out : List MVarId := []
  for g in ← getGoals do
    if ← g.isAssigned then continue
    let t ← instantiateMVars (← g.getType)
    if (t.find? (·.isAppOfArity ``VmState.runWith 3)).isSome then
      setGoals [g]
      evalTactic (← `(tactic| check_step [$hI:ident]))
      for g in ← getGoals do
        let t ← instantiateMVars (← g.getType)
        if (t.find? (·.isAppOfArity ``execInstr 1)).isSome then
          throwError "check_env_param: the step left the instruction"
      evalTactic (← `(tactic| all_goals try clear $hI:ident))
      out := out ++ (← getGoals)
    else out := out ++ [g]
  setGoals (out ++ gNeg?.toList)

/-- A slice `⟨msg, 4, 0⟩` of a message cell whose internal header the run knows (`IntHeader msg info`): the
hypothesis, `msg` and `info`. -/
def msgAfterFlags? (sl : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let sl ← whnf sl
  unless sl.isAppOfArity ``Slice.mk 3 do return none
  let c ← whnfR (sl.getArg! 0)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``IntHeader 2 && ty.getArg! 0 == c then
      unless (← whnf (sl.getArg! 1)).nat? == some 4 || (← whnf (sl.getArg! 1)).rawNatLit? == some 4 do return none
      return some (d.toExpr, ty.getArg! 0, ty.getArg! 1)
  return none

/-- `check_env_src`: the goal holds the read of an address (`Slice.skipMessageAddr`, `LDMSGADDR`) after the flags
of an internal message whose header the run knows: the sender, `info.src` (`IntHeader.read`), as the slice
`INMSG_SRC` pushes (`IntHeader.prefix_src`), or cell_und. -/
elab "check_env_src" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some e := t.find? (fun x => x.isAppOfArity ``Slice.skipMessageAddr 2 && !x.hasLooseBVars)
    | throwError "check_env_src: no read of an address"
  let some (h, msg, info) ← msgAfterFlags? (e.getArg! 0) | throwError "check_env_src: not the sender"
  let pf := mkApp (← mkAppM ``And.right #[← mkAppM ``And.right #[← mkAppM ``And.right #[
    ← mkAppM ``IntHeader.read #[h]]]]) (e.getArg! 1)
  let src ← envValue (← mkAppM ``IntMsgInfo.src #[info])
  let mk (p : Expr) := mkApp3 (mkConst ``Slice.mk) msg p (mkNatLit 0)
  let q ← mkAppM ``HAdd.hAdd #[mkNatLit 4, ← mkAppM ``Array.size #[src]]
  let okT := mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``Excno) (mkConst ``Slice) (mk q)
  let erT := mkApp3 (mkConst ``Except.error [0, 0]) (mkConst ``Excno) (mkConst ``Slice) (mkConst ``Excno.cellUnd)
  let ty ← mkAppM ``Or #[← mkEq e okT, ← mkEq e erT]
  let pre ← mkAppM ``IntHeader.prefix_src #[h]
  let preTy ← mkEq (← mkAppM ``Slice.prefixCell #[e.getArg! 0, mk q])
    (← mkAppM ``Cell.mkOrdinary #[src, ← mkArrayLit (mkConst ``Cell) []])
  let (_, g) ← (← g.assert `hvm_src ty (← mkExpectedTypeHint pf ty)).intro1P
  let (_, g) ← (← g.assert `hvm_pre preTy (← mkExpectedTypeHint pre preTy)).intro1P
  replaceMainGoal [g]
  let hs := mkIdent `hvm_src
  let hp := mkIdent `hvm_pre
  evalTactic (← `(tactic| rcases $hs:ident with $hs:ident | $hs:ident <;> simp only [$hs:ident, $hp:ident] <;>
    clear $hs:ident $hp:ident))

/-- `check_split_facts`: the conditions `A ∧ B` of the path taken apart, so that the closers at its end find `A` and
`B` (the address `STSTDADDR` takes is a valid one, and the builder has room for it). Only in a run with rules; fails
if there is none. -/
elab "check_split_facts" : tactic => do
  let mut g ← getMainGoal
  unless (← instantiateMVars (← g.getType)).isAppOfArity ``KeepsActs 3 do throwError "check_split_facts: no rules"
  let mut any := false
  for _ in [0:64] do
    let h? ← g.withContext do
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        if (← instantiateMVars d.type).isAppOfArity ``And 2 then return some d.fvarId
      return none
    let some h := h? | break
    let some sg := (← g.cases h #[{ varNames := [`h, `h] }])[0]? | break
    g := sg.mvarId
    any := true
  unless any do throwError "check_split_facts: no conjunction"
  replaceMainGoal [g]

/-! ## The rules at the end of a path -/

/-- `e` with the names of the parts of an environment (`Env.sender`, `Env.bounced`) unfolded and the projections of the
environment written out reduced: a rule about the variables of the path (`src`, `bounced`), as a report shows it. -/
def envReduce (e : Expr) : MetaM Expr := do
  let e ← Meta.transform e (post := fun x => do
    if x.isAppOfArity ``Env.sender 1 || x.isAppOfArity ``Env.bounced 1 then
      if let some x' ← unfoldDefinition? x then return .done x'
    return .continue)
  reduceProjCtors e

/-- The definitions among the hints `args` (to unfold in hypotheses, as `check_destruct` does). -/
def hintDefs (args : Array Syntax) : TacticM (Array Name) := do
  let mut names : Array Name := #[]
  for a in args do
    if let some id := a.find? (·.isIdent) then
      try
        let n ← realizeGlobalConstNoOverload id
        if let some (.defnInfo _) := (← getEnv).find? n then names := names.push n
      catch _ => pure ()
  return names

/-- The first `n` bits read, cut to `m ≥ n` bits (the signature slice that `LDSLICEX` cuts from the bits read):
all of them. -/
theorem readBits_extract_all (s : Slice) (n m : Nat) (h : n ≤ m) : (s.readBits n).extract 0 m = s.readBits n :=
  Array.extract_eq_self_of_le (by simp [Slice.readBits]; omega)

/-- A hypothesis `h` that is false by itself: `False`, an equation of two different constructors, `a ≠ a`; the goal
`g` closed by it. -/
def closeByAbsurd (g : MVarId) (h : FVarId) : MetaM Bool := g.withContext do
  let ty ← whnfR (← instantiateMVars (← h.getType))
  if ty.isConstOf ``False then
    g.assign (← mkAppOptM ``False.elim #[← g.getType, mkFVar h])
    return true
  if let some (_, a, b) := ty.eq? then
    let a ← whnfR a
    let b ← whnfR b
    let env ← getEnv
    if let (.const ca _, .const cb _) := (a.getAppFn, b.getAppFn) then
      if ca != cb && env.isConstructor ca && env.isConstructor cb then
        g.assign (← mkNoConfusion (← g.getType) (mkFVar h))
        return true
  let body? := if ty.isAppOfArity ``Not 1 then some ty.appArg! else
    if ty.isAppOfArity ``Ne 3 then some (mkApp3 (mkConst ``Eq ty.getAppFn.constLevels!) (ty.getArg! 0) (ty.getArg! 1) (ty.getArg! 2))
    else none
  if let some p := body? then
    if let some (_, a, b) := p.eq? then
      if ← withReducible (isDefEq a b) then
        g.assign (← mkAppOptM ``absurd #[p, ← g.getType, ← mkEqRefl a, mkFVar h])
        return true
  return false

/-- With `check.debug`, a line of the progress log: what was tried and the time it took. -/
def ruleLine (t0 : Nat) (what : String) (g : MVarId) : TacticM Unit := do
  if check.debug.get (← getOptions) then
    let t ← g.withContext do ppExpr (← instantiateMVars (← g.getType))
    progressLine s!"  rule: {what} ({(← IO.monoMsNow) - t0} ms): {(toString t).take 200}"

theorem extract_nested {α : Type} (a : Array α) {i j k l : Nat} (h : i + l ≤ j) :
    (a.extract i j).extract k l = a.extract (i + k) (i + l) := by
  rw [Array.extract_extract, Nat.min_eq_left h]

theorem readBits_eq (c : Cell) (p r n : Nat) : (⟨c, p, r⟩ : Slice).readBits n = c.bits.extract p (p + n) := rfl

/-- Bits of a slice cut off from another (`SDCUTFIRST`, `SDSKIPLAST`: what is signed, in front of its signature) as bits of the cell
itself, when they are inside by the conditions of the path. -/
simproc nestedExtract (Array.extract (Array.extract _ _ _) _ _) := fun e => do
  let_expr Array.extract _ inner k l := e | return .continue
  let_expr Array.extract _ a i j := inner | return .continue
  let goal ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[i, l], j]
  let vs := (collectFVars {} goal).fvarIds
  let mut facts : List Expr := []
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if (ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``LT.lt 4) && (ty.getArg! 0).isConstOf ``Nat && vs.any ty.containsFVar then
      facts := d.toExpr :: facts
  let h ← try linProof goal facts catch _ => return .continue
  let pf ← mkAppOptM ``extract_nested #[none, a, i, j, k, l, h]
  return .visit { expr := (← instantiateMVars (← inferType pf)).appArg!, proof? := some pf }

/-- When a try of a rule is given up. -/
register_option check.ruleDeadline : Nat := {
  defValue := 0
  descr := "the time (milliseconds, as IO.monoMsNow; 0: none) after which no more closer is tried on a rule: set by the probe of \
    contract-check --standard, which tries many rules on every path, most of them false"
}

/-- The time for one rule at the end of one path. -/
register_option check.ruleTime : Nat := {
  defValue := 0
  descr := "the milliseconds after which no more closer is tried on one rule at the end of one path (0: no bound): contract-check --rule-seconds, for \
    rules somebody else wrote, of which some may be false or out of reach, so that one does not take the time of all"
}

/-- Whether the time of the try is over. -/
def ruleTimeOver : CoreM Bool := do
  let t := check.ruleDeadline.get (← getOptions)
  return t != 0 && t < (← IO.monoMsNow)

/-- Closes a part of a rule that is neither a connective nor a quantifier, after the closers of the data
(`closeData`), by the facts of the path: a contradiction among them, one of them the other way round, `simp_all`
with the hints. -/
def closeRuleFact (g : MVarId) (args : Array Syntax) : TacticM Bool := do
  let sargs : Syntax.TSepArray [`Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpLemma] "," := ⟨args⟩
  let closers : Array (TSyntax `tactic) := #[← `(tactic| with_reducible contradiction),
    -- slices moved forward (`advanceBits` of a rule, `bitPos := p + 32 + 32` of the run) in one form
    ← `(tactic| (simp only [check_close, Slice.advanceBits, Nat.add_assoc, Nat.reduceAdd, Nat.le_refl,
        readBits_extract_all, $sargs,*] at *; first | done | with_reducible assumption | omega)),
    -- all reads as bits of the cell, those of a slice cut off too
    ← `(tactic| (simp only [check_close, Slice.advanceBits, readBits_eq, nestedExtract, Nat.add_assoc, Nat.reduceAdd, Nat.zero_add,
        Nat.add_zero, $sargs,*] at *; first | done | with_reducible assumption | omega)),
    -- a read of a slice the run has a layout of (`check_slice_view`): the field there
    ← `(tactic| (simp only [check_close, Slice.advanceBits, $sargs,*]; try layout_simp []; first
        | done | with_reducible assumption | check_omega_rel | omega)),
    ← `(tactic| (exfalso; check_omega_rel)), ← `(tactic| (exfalso; omega)),
    ← `(tactic| (simp_all only [check_close, not_true_eq_false, not_false_eq_true, ne_eq, false_implies,
        true_implies, reduceCtorEq, $sargs,*]; done)),
    ← `(tactic| (simp_all [check_close, $sargs,*]; done))]
  for (c, i) in closers.zipIdx do
    let t0 ← IO.monoMsNow
    if ← ruleTimeOver then return false
    let ok ← closeChecked g c 100000
    ruleLine t0 s!"closer {i} {if ok then "applies" else "fails"}" g
    if ok then return true
  return false

/-- `a ≤ b`, `a < b` where `whnfR` left the field of their instance (`instLENat.1 a b`), which no closer reads. -/
def foldOrder (e : Expr) : MetaM Expr := do
  match e with
  | .app (.app (.proj ``LE 0 _) a) b => mkAppM ``LE.le #[a, b]
  | .app (.app (.proj ``LT 0 _) a) b => mkAppM ``LT.lt #[a, b]
  | _ => return e

/-- The hypothesis a rule introduced taken apart (`destructStep`: `∃`, `∧`, equations of variables, the
definitions of `names`), a disjunction in its cases: the hypotheses `old` of the path are left as they are (over
all of them, whose terms are large after a message is sent, it takes minutes). -/
def destructNew (g : MVarId) (names : Array Name) (old : Array FVarId) : (fuel : Nat := 16) → MetaM (List MVarId)
  | 0 => pure [g]
  | fuel + 1 => do
    let mut g := g
    for _ in [0:100] do
      match ← destructStep g names old with
      | some g' => g := g'
      | none => break
    let orH ← g.withContext do
      for d in ← getLCtx do
        if d.isImplementationDetail || old.contains d.fvarId then continue
        if (← whnfR (← instantiateMVars d.type)).isAppOfArity ``Or 2 then return some d.fvarId
      return none
    let some h := orH | return [g]
    let mut out := []
    for sg in ← g.cases h do
      out := out ++ (← destructNew sg.mvarId names old fuel)
    return out

/-- Proves a rule `g` at the end of a path: a hypothesis introduced and taken apart (`destructNew`), a
conjunction part by part, a disjunction by its first case or, with that one refuted, by its second, the witnesses
of an `∃` by unification (`closeData`), a definition unfolded when its closers fail, the rest by `closeData` and
`closeRuleFact`. The parts left. -/
def proveRule (args : Array Syntax) (names : Array Name) : (fuel : Nat) → MVarId → TacticM (List MVarId)
  | 0, g => return [g]
  | fuel + 1, g => g.withContext do
    if ← ruleTimeOver then return [g]
    let ty ← foldOrder (← whnfR (← instantiateMVars (← g.getType)))
    let tag ← g.getTag
    if ty.isConstOf ``True then
      g.assign (mkConst ``True.intro)
      return []
    if ty.isAppOfArity ``And 2 then
      let ga ← mkFreshExprSyntheticOpaqueMVar (ty.getArg! 0) tag
      let gb ← mkFreshExprSyntheticOpaqueMVar (ty.getArg! 1) tag
      g.assign (← mkAppM ``And.intro #[ga, gb])
      return (← proveRule args names fuel ga.mvarId!) ++ (← proveRule args names fuel gb.mvarId!)
    if ty.isAppOfArity ``Iff 2 then
      let a := ty.getArg! 0
      let b := ty.getArg! 1
      let ga ← mkFreshExprSyntheticOpaqueMVar (← mkArrow a b) tag
      let gb ← mkFreshExprSyntheticOpaqueMVar (← mkArrow b a) tag
      g.assign (← mkAppM ``Iff.intro #[ga, gb])
      return (← proveRule args names fuel ga.mvarId!) ++ (← proveRule args names fuel gb.mvarId!)
    if ty.isForall || ty.isAppOfArity ``Not 1 || ty.isAppOfArity ``Ne 3 then
      let old := (← getLCtx).getFVarIds
      let (h, g1) ← g.intro1P
      -- a hypothesis false by itself (`external = internal`, `Cell.empty ≠ Cell.empty`)
      let t0 ← IO.monoMsNow
      if ← closeByAbsurd g1 h then return []
      ruleLine t0 "a hypothesis introduced" g1
      let hty ← g1.withContext do instantiateMVars (← h.getType)
      let gs ←
        -- a message the contract sends: by the action that sends it
        if hty.isAppOfArity ``Tx.Sent 3 then sentCases (← addrFacts g1) h args
        else if ← g1.withContext do isProp hty then destructNew g1 names old
        else pure [g1]
      ruleLine t0 s!"taken apart, {gs.length} cases" g1
      let mut left := []
      for g2 in gs do
        g2.setTag tag
        left := left ++ (← proveRule args names fuel g2)
      return left
    if ty.isAppOfArity ``Or 2 then
      let a := ty.getArg! 0
      let b := ty.getArg! 1
      let s ← saveState
      let ga ← mkFreshExprSyntheticOpaqueMVar a tag
      if (← proveRule args names fuel ga.mvarId!).isEmpty then
        g.assign (← mkAppOptM ``Or.inl #[a, b, ga])
        return []
      s.restore
      -- the first case refuted, the second
      let gb ← mkFreshExprSyntheticOpaqueMVar (← mkArrow (mkNot a) b) tag
      g.assign (← mkAppM ``Iff.mpr #[mkApp2 (mkConst ``Classical.or_iff_not_imp_left) a b, gb])
      return ← proveRule args names fuel gb.mvarId!
    -- a fact of the path as it is, or the other way round
    for c in #[← `(tactic| with_reducible rfl), ← `(tactic| with_reducible assumption),
        ← `(tactic| (symm; with_reducible assumption))] do
      if ← closeChecked g c 20000 then return []
    -- a fact of the path but for the form of the slices: the data's closers take long to give it up
    let sargs : Syntax.TSepArray [`Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpLemma] "," := ⟨args⟩
    let t1 ← IO.monoMsNow
    let q ← closeChecked g (← `(tactic| (simp only [check_close, Slice.advanceBits, Nat.add_assoc, Nat.reduceAdd,
      Nat.le_refl, readBits_extract_all, $sargs,*] at *; first | done | with_reducible assumption))) 10000
    ruleLine t1 s!"the path's facts {if q then "give" else "do not give"} it" g
    if q then return []
    -- the data's closers, on the whole and on what they leave of it
    let s ← saveState
    let g0 ← g.replaceTargetDefEq ty
    let t0 ← IO.monoMsNow
    let parts ← closeData g0 args (deep := false)
    ruleLine t0 s!"closeData leaves {parts.length} parts" g0
    let mut left := []
    for p in parts do
      let pty ← p.withContext do foldOrder (← whnfR (← instantiateMVars (← p.getType)))
      p.setTag tag
      if pty != ty && (pty.isForall || pty.isAppOfArity ``And 2 || pty.isAppOfArity ``Or 2 || pty.isAppOfArity ``Not 1 ||
          pty.isAppOfArity ``Ne 3 || pty.isAppOfArity ``Iff 2) then
        left := left ++ (← proveRule args names fuel p)
      else unless ← closeRuleFact p args do left := left ++ [p]
    if left.isEmpty then return []
    -- a definition (of the rule's file) unfolded
    if let .const n _ := ty.getAppFn then
      if let some (.defnInfo _) := (← getEnv).find? n then
        if let some ty' ← unfoldDefinition? ty then
          s.restore
          return ← proveRule args names fuel (← g.replaceTargetDefEq (← envReduce ty'.headBeta))
    return left

/-- A part of the data left at the end of a path, by one of the theorems among the hints, its hypotheses from the path
(`closeByHint`, TvmLean/Proofs/Check/Loops.lean): e.g. "the bits of an address `STSTDADDR` takes are standard". -/
@[tactic checkDataClose] def evalCheckDataClose : Tactic := fun stx => do
  let g ← getMainGoal
  for a in stx[2].getSepArgs do
    if let some id := a.find? (·.isIdent) then
      let n? ← try some <$> realizeGlobalConstNoOverload id catch _ => pure none
      if let some n := n? then
        if let some (.thmInfo _) := (← getEnv).find? n then
          if ← closeByHint g n then
            replaceMainGoal []
            return
  throwError "check_data_close: no hint closes the part"

/-- `check_rule_prep [hints]`: what modules imported after this one do to a rule they know, before it is proved: they close
it or write it out, or leave `AsIs why p` where nothing else is to be tried. None here (it fails). -/
def AsIs (_why : String) (p : Prop) : Prop := p

syntax (name := checkRulePrep) "check_rule_prep" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic
macro_rules
  | `(tactic| check_rule_prep [$_args,*]) => `(tactic| fail)

/-- `proveRule` within `check.ruleTime`: no closer is begun after it, and what still runs a while later is given up with what
was shown of the rule. A line for the driver says so (`statusLine`): that a rule was not shown in time is less than that no
closer shows it. -/
def proveRuleTimed (args : Array Syntax) (names : Array Name) (g : MVarId) : TacticM (List MVarId) := do
  let t := check.ruleTime.get (← getOptions)
  if t == 0 then return ← proveRule args names 64 g
  let now ← IO.monoMsNow
  -- (not beyond the time of the whole check)
  let t := match (← IO.getEnv "CONTRACT_CHECK_DEADLINE").bind (·.toNat?) with
    | some d => min t (max 1 (d - now))
    | none => t
  let r ← withTimeLimit (t + t / 4) (withOptions (fun o => check.ruleDeadline.set o (now + t)) (proveRule args names 64 g))
  let left := r.getD [g]
  if !left.isEmpty && now + t < (← IO.monoMsNow) then
    statusLine s!"rule\t{← g.getTag}\tno time\t{(← IO.monoMsNow) - now}"
  return left

/-- The rules at the end of a path, one by one (their conjunction), each unfolded and proved (`proveRule`); the
parts not shown, their tags the names of their rules. -/
@[tactic checkRuleClose] def evalCheckRuleClose : Tactic := fun stx => do
  let args := stx[2].getArgs
  let names ← hintDefs stx[2].getSepArgs
  let g ← getMainGoal
  let mut todo : List MVarId := [g]
  let mut left : List MVarId := []
  for _ in [0:1000] do
    let h :: rest := todo | break
    todo := rest
    let ty := (← instantiateMVars (← h.getType)).headBeta
    if ty.isAppOfArity ``And 2 then
      let ga ← h.withContext do mkFreshExprSyntheticOpaqueMVar (ty.getArg! 0) .anonymous
      let gb ← h.withContext do mkFreshExprSyntheticOpaqueMVar (ty.getArg! 1) .anonymous
      h.assign (← h.withContext do mkAppM ``And.intro #[ga, gb])
      todo := ga.mvarId! :: gb.mvarId! :: rest
      continue
    let name := match ty.getAppFn with
      | .const n _ => n
      | _ => `rule
    h.setTag name
    let sargs : Syntax.TSepArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase,
      `Lean.Parser.Tactic.simpLemma] "," := ⟨args⟩
    if let some gs ← tryTac h (← `(tactic| check_rule_prep [$sargs,*])) then
      for g in gs do
        g.setTag name
        left := left ++ (← if (← g.getType).isAppOf ``AsIs then pure [g] else proveRuleTimed args names g)
      continue
    let ty' ← h.withContext do return (← unfoldDefinition? ty).getD ty
    left := left ++ (← proveRuleTimed args names (← h.replaceTargetDefEq (← h.withContext do envReduce ty'.headBeta)))
  replaceMainGoal left

/-! ## The runs -/

/-- The paths of a run in goals `PaysIf A r` up to the first `ACCEPT` or `SETGASLIMIT` of each, or its end, by `step`; there `A`
by the closers of a rule. Fails with the places where it is not shown, or where the run is not followed. (No cuts: what a path
knows of the signature has to be there at the end; loops and handlers before the gas is accepted are not followed.) -/
def payPaths (args : Array Syntax) (goals : List MVarId) (step : TSyntax `tactic) : TacticM Unit := do
  let mut work := goals.toArray.reverse
  let mut fails : Array MessageData := #[]
  let maxSteps := check.maxSteps.get (← getOptions)
  let mut n := 0
  for _ in [0:100000000] do
    let some g := work.back? | break
    work := work.pop
    if ← g.isAssigned then continue
    let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta
    let pos ← describePos (← g.getTag)
    if t.isAppOfArity ``PaysIf 2 then
      n := n + 1
      if check.progress.get (← getOptions) then progressLine s!"{← IO.monoMsNow} ms, step {n}, {work.size + 1} open: {pos}"
      if maxSteps != 0 && n > maxSteps then
        fails := fails.push m!"the gas: stopped by a budget: the {maxSteps} steps, at {pos}"
        break
      match ← tryTac g step (check.stepHeartbeats.get (← getOptions)) with
      | some gs => work := work ++ gs.reverse.toArray
      | none =>
        if check.debug.get (← getOptions) then
          let why ← tryCatchRuntimeEx (do discard <| Tactic.run g (evalTactic (← `(tactic| check_fast_step [])))
                                          pure m!"") (fun ex => pure ex.toMessageData)
          progressLine s!"not followed: {← why.toString}\n{← ppGoal g}"
        fails := fails.push m!"the gas: a run that is not followed, at {pos}: what comes before an ACCEPT there is not known"
    else
      -- the account is about to pay
      let ok ← g.withContext do
        let gs ← match ← tryTac g (← `(tactic| check_rule_prep [])) 200000 with
          | some gs => pure gs
          | none => pure [g]
        let mut ok := true
        for h in gs do
          -- (a contract that accepts first: what is false is not to be tried for minutes)
          let t0 ← IO.monoMsNow
          ok := ok && (← withOptions (fun o => check.ruleDeadline.set o (t0 + 60000)) (proveRule args #[] 64 h)).isEmpty
        pure ok
      unless ok do
        fails := fails.push (← g.withContext do
          return m!"the gas: accepted by a message that is not shown to be authorised, at {pos}\n{← ppGoal g}")
  if fails.isEmpty then setGoals [] else throwError MessageData.joinSep fails.toList "\n"

/-- `ran_rule [hints] (loop k := Q)*`: one statement `RunsRule C P R K G`: as `ran_case` (the invariant taken
apart, the start state written out, the run to the end of every path, every end closed or reported), with the
environment written out (`kind`, `msg`, the header `ihrDisabled`, `bounce`, `bounced`, `src`, `dest`, ..., `body`,
`value`, `balance`, `now`, ...) and what is known of it as hypotheses. -/
syntax (name := ranRule) "ran_rule" " [" Lean.Parser.Tactic.simpArg,* "]" (checkLoopInv)* : tactic

@[tactic ranRule] def evalRanRule : Tactic := fun stx => do
  match stx with
  | `(tactic| ran_rule [$args,*] $loops:checkLoopInv*) =>
    -- the loop invariants bound while the parameters are variables (as in `ran_case`)
    let mut loops' : Array (TSyntax `TvmLean.Check.checkLoopInv) := #[]
    for (l, i) in loops.zipIdx do
      let nm := mkIdent (Name.mkSimple s!"loopInv{i}")
      let P : Term := ⟨l.raw[4]⟩
      evalTactic (← `(tactic| let $nm:ident := $P))
      let k : TSyntax `num := ⟨l.raw[2]⟩
      loops' := loops'.push (← `(checkLoopInv| (loop $k := $nm)))
    let loops := loops'
    evalTactic (← `(tactic| first
      | ((try unfold TvmLean.Check.RunsRule); unfold TvmLean.Check.RunsRuleOf)
      | ((try unfold TvmLean.Check.RunsPay); unfold TvmLean.Check.RunsPayOf)))
    let pays := ((← getMainTarget).find? (·.isConstOf ``PaysIf)).isSome
    let (_, gr) ← (← getMainGoal).introN 16
      [`e, `hkind, `hwf, `hgv, `data, `hP, `params, `hpar, `gl, `gm, `gc, `libs, `mdd, `mll, `lc, `fuel]
    replaceMainGoal [gr]
    let id (n : Name) := mkIdent n
    -- the stack of tick-tock, tick or tock in one run (`-1` or `0` by the kind)
    evalTactic (← `(tactic| first | rw [Env.stack_tickTock $(id `hkind):ident] | skip))
    -- the body a condition on new code speaks of
    evalTactic (← `(tactic| first
      | simp only [Env.msgBody_external $(id `hkind):ident]
      | simp only [Env.msgBody_internal $(id `hkind):ident]
      | simp only [Env.msgBody_tickTock $(id `hkind):ident]
      | skip))
    evalTactic (← `(tactic| obtain ⟨$(id `kind), $(id `msg), ⟨$(id `ihrDisabled), $(id `bounce), $(id `bounced),
      $(id `src), $(id `dest), $(id `valueHdr), $(id `extraFlags), $(id `fwdFee), $(id `createdLt), $(id `createdAt),
      $(id `extraFlagsCanonical)⟩, $(id `init), $(id `body), $(id `value), $(id `valueExtra), $(id `balance),
      $(id `balanceExtra), $(id `now), $(id `blockLt), $(id `lt), $(id `addr), $(id `myAddr), $(id `myAddrExact), $(id `configRoot),
      $(id `prevBlocks), $(id `storageFees), $(id `duePayment), $(id `gv)⟩ := $(id `e)))
    let hkind := id `hkind
    let hwf := id `hwf
    let hP := id `hP
    let hgv := id `hgv
    let rflI := id `rfl
    evalTactic (← `(tactic| dsimp only at $hkind:ident $hgv:ident))
    -- the kind of the transaction, the message's header
    evalTactic (← `(tactic| first
      | (obtain $rflI:ident := $hkind:ident
         first
           | obtain ⟨$(id `hmsg), $(id `hhdr)⟩ := Env.WF.internal $hwf:ident rfl
           | obtain ⟨$(id `hmsg), $(id `hhdr)⟩ := Env.WF.external $hwf:ident rfl)
      | unfold TvmLean.Check.TickTock at $hkind:ident))
    evalTactic (← `(tactic| clear $hwf:ident))
    evalTactic (← `(tactic| try dsimp only at $(id `hmsg):ident $(id `hhdr):ident))
    evalTactic (← `(tactic| check_destruct $hP [$args,*]))
    evalTactic (← `(tactic| all_goals try simp only [Nat.reducePow] at *))
    evalTactic (← `(tactic| all_goals simp only [TvmLean.Check.start, computePhaseInit, VmState.initial, Env.stack,
      computePhaseStack, TvmLean.Check.tickTockStack, Regs.initial, Option.getD_some, reduceIte, $args,*]))
    evalTactic (← `(tactic| all_goals check_init [$args,*]))
    if pays then payPaths args.elemsAndSeps (← getUnsolvedGoals) (← `(tactic| first
      | check_extra_step [$hgv:ident, $args,*] | check_havoc | check_step_finish | (check_split <;> (try vm_prune_cheap))
      | check_fast_step [$hgv:ident, $args,*]
      | (vm_not_at_loop_head; check_mark_pos; check_step [$hgv:ident, $args,*])
      | (vm_not_at_loop_head; vm_fuel <;> try simp only [VmState.runWith_zero, ↓ excnoToIntStop, Excno.toInt])
      | (vm_has_run; check_step_simp [$hgv:ident, $args,*])))
    else evalTactic (← `(tactic| check_paths [$hgv:ident, $args,*] $loops*))
  | _ => throwUnsupportedSyntax

-- an address pushed by `LDMSGADDR` or `LDSTDADDR`, the slice between two positions: its bits, no reference
attribute [check_run_simp, check_close] TvmLean.Tx.prefixCell_moved

/-- All the bits read, cut again to their number (the signature slice `LDSLICEX` cuts). -/
@[check_run_simp, check_close] theorem readBits_extract_self (s : Slice) (n : Nat) :
    (s.readBits n).extract 0 n = s.readBits n := readBits_extract_all s n n (Nat.le_refl n)

-- slices moved forward, as a rule or a condition on new code writes them
attribute [check_close] Slice.advanceBits

-- the vocabulary of rules on the data before and after
attribute [check_close] Layout.Changes Layout.coins

end TvmLean.Check

namespace TvmLean

macro_rules
  | `(tactic| check_extra_step [$_args,*]) => `(tactic| first | check_env_param | check_env_src | check_split_facts)

end TvmLean
