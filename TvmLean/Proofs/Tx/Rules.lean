import TvmLean.Proofs.Tx.Induction
import TvmLean.Proofs.Tx.InputsProof
import TvmLean.Proofs.Tx.ActionOut

/-!
# Rules on the transactions of an account

`Reachable.good` (TvmLean/Proofs/Tx/Induction.lean) is about the data an account may have. A rule
`R env old c4 c5` is about a transaction: in the environment `env` (`Env`: the sender, the value, the
time, ...) a run from the data cell `old` (the empty cell if the account has none) commits the data `c4` and
the action list `c5` only if `R` holds ("the owner changes only if the sender is the owner", "actions only for
the owner").

* `TookEffect`, `Untouched`: what a transaction from `t₀` to `tf` does, whatever the account's status at its end:
  either no committed run took effect (the code and the data are those the account ran with, no message is sent but
  a bounce, `Quiet`), or the data, the code and the messages are those of a committed run of the account's code in
  the environment of the transaction;
* `EmulateRun.txEffect`, `TickTockRun.txEffect`: every transaction of the model has it, the environment the one
  computed from its inputs (`msgEnv`, `tickTockEnv`, TvmLean/Proofs/Tx/Inputs.lean);
* `Obeys C P R e t₀ tf`: no committed run took effect, or the run that did, of the code `C` from data
  satisfying `P` in `e`, satisfies `R`; from the obligation on runs (`KeepsRule`), **one step**: `EmulateRun.obeys`;
* `Reachable.good_rule`, `Reachable.emulate_obeys`, `Reachable.emulateTickTock_obeys`: **over all
  reachable states**: the invariant holds in every reachable shard account and every transaction from
  one obeys the rule.
-/

namespace TvmLean.Tx

open TvmLean.Proofs.TxTac

/-! ## What a transaction does -/

/-- The transaction sends nothing but the bounce of its message (`Tx.bouncePhaseRun`), if any. -/
def Quiet (tf : Tx) : Prop :=
  tf.outMsgs = #[] ∨ ∃ t : Tx, t.outMsgs = #[] ∧ t.bouncePhaseRun = .ok (some tf)

/-- No committed run took effect in the transaction from `t₀` to `tf`: an active account has the code and
the data it ran with, and no message is sent but a bounce. -/
def Untouched (t₀ tf : Tx) : Prop :=
  (tf.accStatus = .active → Source t₀ tf tf.newCode tf.newData) ∧ Quiet tf

/-- Every message the transaction ending in `tf` sends is of a `SENDRAWMSG` action of the action list `c5`, or
the bounce of its message. -/
def Sends (c5 : Cell) (tf : Tx) : Prop :=
  ∃ t : Tx, (∀ m ∈ t.outMsgs, SentBy c5 m) ∧ (tf = t ∨ t.bouncePhaseRun = .ok (some tf))

/-- A committed run of the code `code` from the data `data` in the environment `e` took effect in the
transaction from `t₀` to `tf`: the data is its `c4`, the code that of the `SETCODE`s of its `c5`, and the
messages those of the `SENDRAWMSG`s of `c5`, and the bounce. -/
def TookEffect (e : Env) (code : Cell) (data : Option Cell) (c4 c5 : Cell) (t₀ tf : Tx) : Prop :=
  e.WF ∧ Source t₀ tf (some code) data ∧ RanIn e code data c4 c5 ∧ tf.newData = some c4 ∧
    NewCode c5 (some code) tf.newCode ∧ Sends c5 tf

/-- Without a `SENDRAWMSG` action nothing is sent but the bounce. -/
theorem Sends.quiet {c5 : Cell} {tf : Tx} (h : Sends c5 tf) (hno : ∀ mode msg, ¬ActionIn c5 (.sendMsg mode msg)) :
    Quiet tf := by
  obtain ⟨t, hm, ht⟩ := h
  have h0 : t.outMsgs = #[] := by
    apply Array.eq_empty_of_size_eq_zero
    rcases Nat.eq_zero_or_pos t.outMsgs.size with h | h
    · exact h
    · obtain ⟨mode, msg, hin, _⟩ := hm t.outMsgs[0] (Array.getElem_mem h)
      exact absurd hin (hno mode msg)
  rcases ht with rfl | hb
  · exact Or.inl h0
  · exact Or.inr ⟨t, h0, hb⟩

/-! ## The compute phase -/

/-- Nothing committed yet (`computePhaseRun_active`). -/
@[reducible] def CpInvS (u : Tx) : Prop := u.computePhase.success = false

/-- Nothing committed yet, and the account runs its own code or takes that of the message. -/
@[reducible] def CpInvA (u : Tx) : Prop :=
  u.computePhase.success = false ∧ (u.useMsgState = true ∨ u.accStatus = .active)

/-- The goals of `computePhaseRun_active` left at a join point: its body and calls under `CpInvA`. -/
local macro "cp_active" : tactic => `(tactic| (
  tx_vcg_inv [CpInvA]
  all_goals try trivial
  all_goals tx_specs [payGas_spec, checkInMsgStateHash_spec, unpackMsgState_spec]
  all_goals (
    tx_prep [Tx.accStatus, Tx.useMsgState, Tx.computePhase, ComputePhase.success] [CpInvA, CpInvS, Tx.SameState, Tx.Fixed]
    (try dsimp only at *)
    (try simp only [bne_eq_false_iff_eq, Bool.not_eq_true] at *)
    grind)))

set_option maxHeartbeats 4000000 in
/-- After a successful compute phase the account is active: it was, or it took the message's `StateInit`. -/
theorem computePhaseRun_active (t₀ : Tx) (gas : GasPrices) (sl : SizeLimits) (seed : BitString)
    (h : t₀.computePhase.success = false) :
    OKe (OKo fun u => u.computePhase.success = true → u.accStatus = .active) (t₀.computePhaseRun gas sl seed) := by
  unfold Tx.computePhaseRun
  tx_vcg keep_jps
  tx_jp_spec [CpInvS]
  all_goals first
    | cp_active
    | (tx_jp_spec [CpInvA]
       -- the join point after the check of the suspended addresses, before the message's state is taken
       all_goals first
         | cp_active
         | (tx_jp_spec [CpInvS]; all_goals cp_active))

/-- **The run of a successful compute phase**, in the environment of its transaction. -/
theorem computePhaseRun_env {t₀ u : Tx} {gas : GasPrices} {sl : SizeLimits} {seed : BitString}
    (h3 : t₀.computePhase.success = false) (hc : t₀.computePhaseRun gas sl seed = .ok (some u))
    (hs : u.computePhase.success = true) :
    ∃ code c4 c5, u.newCode = some code ∧ RanIn u.env code u.newData c4 c5 ∧ u.computePhase.newData = some c4 ∧
      u.computePhase.actions = some c5 := by
  obtain ⟨code, st, h1, h2, h4, h5, h6, h7, hf⟩ :=
    OKo_of (OKe_of (computePhaseRun_facts t₀ gas sl seed h3) hc) rfl hs
  exact ⟨code, _, _, h1, ⟨st, h2, hf.starts h1, h4, h5, rfl, rfl⟩, h6, h7⟩

/-- The phases from the compute phase on, from `t2` (before the compute phase) to `tf`: `effect_of_phases` for
any status at the end, with the environment of the run and the messages. -/
theorem txEffect_of_phases {t₀ t2 t3 t4 tf : Tx} {gas : GasPrices} {sl : SizeLimits} {seed : BitString}
    (h0 : t2.accStatus = .active → t₀.accStatus = .active ∧ t2.newCode = t₀.newCode ∧ t2.newData = t₀.newData)
    (hu : t2.useMsgState = false) (hw : t2.wasActivated = false) (hs : t2.computePhase.success = false)
    (hc : t2.computePhaseRun gas sl seed = .ok (some t3))
    (ha : (t3.computePhase.success = true ∧ t3.actionPhaseRun sl = .ok (some t4)) ∨
      (¬t3.computePhase.success = true ∧ t4 = t3))
    (hb : tf = t4 ∨ t4.bouncePhaseRun = .ok (some tf)) (hout : t3.outMsgs = #[]) (hwf : t3.env.WF) :
    Untouched t₀ tf ∨
      (t3.computePhase.success = true ∧ ∃ code data c4 c5, TookEffect t3.env code data c4 c5 t₀ tf) := by
  have ⟨_, hin3, hactive3, _⟩ := OKo_of (OKe_of (computePhaseRun_spec t2 gas sl seed hu hw hs) hc) rfl
  -- what the bounce phase keeps
  have hbk : tf.accStatus = t4.accStatus ∧ tf.newCode = t4.newCode ∧ tf.newData = t4.newData ∧
      tf.inMsgState = t4.inMsgState ∧ tf.useMsgState = t4.useMsgState := by
    rcases hb with rfl | hb
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · have ⟨⟨_, e1, _⟩, c, d, _, s, u, _⟩ := OKo_of (OKe_of (bouncePhaseRun_spec t4) hb) rfl
      exact ⟨s, c, d, e1, u⟩
  -- what the action phase keeps
  have hak : t4.inMsgState = t3.inMsgState ∧ t4.useMsgState = t3.useMsgState := by
    rcases ha with ⟨_, hap⟩ | ⟨_, rfl⟩
    · have := OKo_of (OKe_of (actionPhaseRun_spec t3 sl) hap) rfl
      exact ⟨this.2.2.1, this.2.2.2.1⟩
    · exact ⟨rfl, rfl⟩
  -- where the code and data come from
  have hsrc : t3.accStatus = .active → Source t₀ tf t3.newCode t3.newData := by
    intro hact3
    rcases hactive3 hact3 with ⟨h2a, hc3, hd3⟩ | ⟨huse3, _, si, hsi, hc3, hd3⟩
    · have ⟨e1, e2, e3⟩ := h0 h2a
      exact Or.inl ⟨e1, hc3.trans e2, hd3.trans e3⟩
    · refine Or.inr ⟨si, ?_, hbk.2.2.2.2.trans (hak.2.trans huse3), hc3, hd3⟩
      unfold msgStateInit? at hsi ⊢
      rw [hbk.2.2.2.1, hak.1, hin3]
      exact hsi
  have hq : t4.outMsgs = #[] → Quiet tf := by
    intro h
    rcases hb with rfl | hb
    · exact Or.inl h
    · exact Or.inr ⟨t4, h, hb⟩
  rcases ha with ⟨hsucc, hap⟩ | ⟨_, rfl⟩
  · have hact3 := OKo_of (OKe_of (computePhaseRun_active t2 gas sl seed hs) hc) rfl hsucc
    rcases OKo_of (OKe_of (actionPhaseRun_out t3 sl) hap) rfl with ⟨e1, e2, e3⟩ | ⟨c5₀, h5, hd, hnc, hm⟩
    · refine Or.inl ⟨fun _ => ?_, hq (e3.trans hout)⟩
      rw [hbk.2.1, hbk.2.2.1, e1, e2]
      exact hsrc hact3
    · obtain ⟨code, c4, c5, hcode, hran, h4, h5'⟩ := computePhaseRun_env hs hc hsucc
      obtain rfl : c5 = c5₀ := Option.some.inj (h5'.symm.trans h5)
      refine Or.inr ⟨hsucc, code, t3.newData, c4, c5, hwf, ?_, hran, ?_, ?_, t4, hm, hb⟩
      · rw [← hcode]; exact hsrc hact3
      · rw [hbk.2.2.1, hd, h4]
      · rw [hbk.2.1, ← hcode]; exact hnc
  · refine Or.inl ⟨fun hact => ?_, hq hout⟩
    rw [hbk.2.1, hbk.2.2.1]
    exact hsrc (hbk.1.symm.trans hact)

/-! ## The transactions of the model -/

section

variable {sa inMsg : Cell} {isTock : Bool} {now lt : Nat} {seed : BitString} {libs : Option Cell} {tf : Tx}
  {sl : SizeLimits}

/-- The phases of an ordinary transaction, for `txEffect_of_phases`. -/
theorem msg_effect {cfg : Config} {wc : Int} {addr addrBits : BitString} {t0 t1 t2 t3 t4 : Tx}
    {pr : Array StoragePrices} {gas : GasPrices} {fwd : MsgPrices} {nc : Bool}
    (hnew : newTx cfg sa inMsg .ord wc addr addrBits lt now libs = .ok (t0, pr, sl, gas, fwd))
    (hin : t0.unpackInputMsg sl fwd = some (.ok t1)) (hsc : StorageCredit pr gas nc t1 t2)
    (hc : t2.computePhaseRun gas sl seed = .ok (some t3))
    (ha : (t3.computePhase.success = true ∧ t3.actionPhaseRun sl = .ok (some t4)) ∨
      (¬t3.computePhase.success = true ∧ t4 = t3))
    (hb : tf = t4 ∨ t4.bouncePhaseRun = .ok (some tf)) :
    StartsFrom sa cfg wc addr .ord t0 ∧ (Untouched t0 tf ∨
      (t3.computePhase.success = true ∧ ∃ code data c4 c5, TookEffect t3.env code data c4 c5 t0 tf)) := by
  have hstart := OKe_of (newTx_spec cfg sa inMsg .ord wc addr addrBits lt now libs) hnew
  refine ⟨hstart, ?_⟩
  obtain ⟨a, _, _, _, _, _, hu0, hw0, _, hs0, _, _, _⟩ := hstart
  have ⟨_, ⟨c1, d1, _, s1, u1, w1, _⟩, cp1, _⟩ := OKe_of (OKo_of (unpackInputMsg_spec t0 sl fwd) hin) rfl
  have ⟨⟨_, _, cp2, _⟩, c2, d2, u2, w2, st2⟩ := StorageCredit.spec hsc
  have hs2 : t2.computePhase.success = false := by rw [cp2, cp1, hs0]
  obtain ⟨hwf, hout⟩ := msg_env_wf hnew hin hsc hc hs2
  refine txEffect_of_phases ?_ (by rw [u2, u1, hu0]) (by rw [w2, w1, hw0]) hs2 hc ha hb hout hwf
  intro h2
  refine ⟨?_, c2.trans c1, d2.trans d1⟩
  rcases st2 with ⟨e1, _⟩ | ⟨_, e2, _⟩ | ⟨e1, _⟩
  · rw [← s1, ← e1]; exact h2
  · rw [e2] at h2; cases h2
  · rw [e1] at h2; cases h2

/-- The phases of a tick or tock transaction. -/
theorem tickTock_effect {cfg : Config} {wc : Int} {addr addrBits : BitString} {t0 t2 t3 : Tx}
    {pr : Array StoragePrices} {gas : GasPrices} {fwd : MsgPrices}
    (hnew : newTx cfg sa Cell.empty (if isTock then .tock else .tick) wc addr addrBits lt now libs =
      .ok (t0, pr, sl, gas, fwd))
    (hs : t0.storagePhaseRun pr gas false = some t2) (hc : t2.computePhaseRun gas sl seed = .ok (some t3))
    (ha : (t3.computePhase.success = true ∧ t3.actionPhaseRun sl = .ok (some tf)) ∨
      (¬t3.computePhase.success = true ∧ tf = t3)) :
    StartsFrom sa cfg wc addr (if isTock then .tock else .tick) t0 ∧ (Untouched t0 tf ∨
      (t3.computePhase.success = true ∧ ∃ code data c4 c5, TookEffect t3.env code data c4 c5 t0 tf)) := by
  have hstart := OKe_of (newTx_spec cfg sa Cell.empty (if isTock then .tock else .tick) wc addr addrBits lt now libs) hnew
  refine ⟨hstart, ?_⟩
  obtain ⟨a, _, _, _, _, _, hu0, hw0, _, hs0, _, hk0, _⟩ := hstart
  have ⟨⟨_, _, cp2, _⟩, c2, d2, _, u2, w2, st2⟩ := OKo_of (storagePhaseRun_spec t0 pr gas false) hs
  have hs2 : t2.computePhase.success = false := by rw [cp2, hs0]
  have hk1 := OKo_of (storagePhaseRun_msg t0 pr gas false) hs
  have hk2 := (OKo_of (OKe_of (computePhaseRun_funds t2 gas sl seed hs2) hc) rfl).1.msg
  have ho : t0.outMsgs = #[] := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ :=
      OKe_of (newTx_funds cfg sa Cell.empty (if isTock then .tock else .tick) wc addr addrBits lt now libs) hnew
    exact h
  refine txEffect_of_phases ?_ (by rw [u2, hu0]) (by rw [w2, hw0]) hs2 hc ha (Or.inl rfl)
    (by rw [hk2.2.2.2.2.2.2, hk1.2.2.2.2.2.2, ho]) (tickTock_env_wf (by rw [hk2.1, hk1.1, hk0]))
  intro h2
  refine ⟨?_, c2, d2⟩
  rcases st2 with ⟨e1, _⟩ | ⟨_, e2, _⟩ | ⟨e1, _⟩
  · rw [← e1]; exact h2
  · rw [e2] at h2; cases h2
  · rw [e1] at h2; cases h2

/-- What an ordinary transaction does (`EmulateFinal.effect` with the environment and the messages), in an
environment of which only `Env.WF` is said; `EmulateRun.txEffect` says which it is. -/
theorem EmulateFinal.txEffect {configRoot : Cell} (h : EmulateFinal configRoot sa inMsg now lt seed libs tf sl) :
    ∃ cfg wc addr t₀, StartsFrom sa cfg wc addr .ord t₀ ∧
      (Untouched t₀ tf ∨ ∃ e code data c4 c5, TookEffect e code data c4 c5 t₀ tf) := by
  obtain ⟨cfg, wc, addr, addrBits, t0, pricing, gas, fwd, t1, t2, t3, t4, _, _, hnew, hin, ⟨nc, hsc⟩, hc, ha, hb⟩ := h
  obtain ⟨h1, h2⟩ := msg_effect hnew hin hsc hc ha hb
  exact ⟨cfg, wc, addr, t0, h1, h2.imp id fun ⟨_, h⟩ => ⟨_, h⟩⟩

theorem TickTockFinal.txEffect {configRoot : Cell} (h : TickTockFinal configRoot sa isTock now lt seed libs tf sl) :
    ∃ cfg wc addr kind t₀, StartsFrom sa cfg wc addr kind t₀ ∧
      (Untouched t₀ tf ∨ ∃ e code data c4 c5, TookEffect e code data c4 c5 t₀ tf) := by
  obtain ⟨cfg, kind, wc, addr, addrBits, t0, pricing, gas, fwd, t2, t3, _, _, hnew, hkind, hs, hc, ha⟩ := h
  have hk : kind = if isTock then .tock else .tick := by
    rcases hkind with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp [h]
  subst hk
  obtain ⟨h1, h2⟩ := tickTock_effect hnew hs hc ha
  exact ⟨cfg, wc, addr, _, t0, h1, h2.imp id fun ⟨_, h⟩ => ⟨_, h⟩⟩

/-- **What an ordinary transaction does, in the environment computed from its inputs** (`msgEnv`): no committed run
took effect, or one of the account's code in that environment did. -/
theorem EmulateRun.txEffect {configRoot : Cell} {prevBlocks : Value} {cfg : Config}
    (hcfg : configOf configRoot prevBlocks = some cfg) (h : EmulateRun cfg sa inMsg now lt seed libs tf sl) :
    ∃ e wc addr t₀, msgEnv configRoot sa inMsg now lt prevBlocks = some e ∧ StartsFrom sa cfg wc addr .ord t₀ ∧
      (Untouched t₀ tf ∨ ∃ code data c4 c5, TookEffect e code data c4 c5 t₀ tf) := by
  obtain ⟨addrBits, wc, addr, t0, pricing, gas, fwd, t1, t2, t3, t4, haddr, hstd, hnew, hin, hsc, hc, ha, hb⟩ := h
  obtain ⟨a, m, hacc, hm, _, henv⟩ := msg_env hstd hnew hin hsc hc
  obtain ⟨nc, hsc'⟩ := hsc.storageCredit
  obtain ⟨h1, h2⟩ := msg_effect hnew hin hsc' hc ha hb
  refine ⟨_, wc, addr, t0, msgEnv_eq hcfg haddr hacc hm, h1, h2.imp id fun ⟨hs, h⟩ => ?_⟩
  rw [← henv hs]
  exact h

/-- What a tick or tock transaction does, in the environment computed from its inputs (`tickTockEnv`). -/
theorem TickTockRun.txEffect {configRoot : Cell} {prevBlocks : Value} {cfg : Config}
    (hcfg : configOf configRoot prevBlocks = some cfg) (h : TickTockRun cfg sa isTock now lt seed libs tf sl) :
    ∃ e wc addr t₀, tickTockEnv configRoot sa isTock now lt prevBlocks = some e ∧
      StartsFrom sa cfg wc addr (if isTock then .tock else .tick) t₀ ∧
      (Untouched t₀ tf ∨ ∃ code data c4 c5, TookEffect e code data c4 c5 t₀ tf) := by
  obtain ⟨addrBits, wc, addr, t0, pricing, gas, fwd, t2, t3, haddr, hstd, hnew, hs, hc, ha⟩ := h
  obtain ⟨a, hacc, _, henv⟩ := tickTock_env hstd hnew hs hc
  obtain ⟨h1, h2⟩ := tickTock_effect hnew hs hc ha
  refine ⟨_, wc, addr, t0, tickTockEnv_eq hcfg haddr hacc, h1, h2.imp id fun ⟨hs, h⟩ => ?_⟩
  rw [← henv hs]
  exact h

end

/-! ## Rules -/

/-- **The obligation of an invariant `P` and a rule `R`** of the code `C`: every committed run of `C`, in any
environment and from any data satisfying `P`, commits data satisfying `P` and an action list without `SETCODE`,
and `R` holds of the environment, the data before, the data and the action list committed. -/
def KeepsRule (C : Cell) (P : Option Cell → Prop) (R : Env → Cell → Cell → Cell → Prop) : Prop :=
  ∀ e data c4 c5, e.WF → P data → RanIn e C data c4 c5 →
    P (some c4) ∧ (∀ c, ¬ActionIn c5 (.setCode c)) ∧ R e (data.getD Cell.empty) c4 c5

/-- The transaction from `t₀` to `tf` in the environment `e` obeys the rule `R`: either no committed run took
effect (the code and the data are those the account ran with, nothing is sent but the bounce), or its code stays
`C`, its new data and messages are those of a committed run in `e`, from data satisfying `P`, and `R` holds of
that run. -/
def Obeys (C : Cell) (P : Option Cell → Prop) (R : Env → Cell → Cell → Cell → Prop) (e : Env)
    (t₀ tf : Tx) : Prop :=
  Untouched t₀ tf ∨ ∃ data c4 c5, P data ∧ Source t₀ tf (some C) data ∧ RanIn e C data c4 c5 ∧
    tf.newCode = some C ∧ tf.newData = some c4 ∧ P (some c4) ∧ Sends c5 tf ∧ R e (data.getD Cell.empty) c4 c5

/-- The code and data an account runs with satisfy `Inv`: its own by the invariant, a deployment's by
`hdeploy`. -/
theorem Source.inv {Init : Cell → Prop} {Inv : Option Cell → Option Cell → Prop} {t₀ tf : Tx}
    {code data : Option Cell} (hsrc : Source t₀ tf code data)
    (h0 : t₀.accStatus = .active → Inv t₀.newCode t₀.newData) (hdep : DeployOK Init tf)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → Inv si.code si.data) :
    Inv code data := by
  rcases hsrc with ⟨ha, rfl, rfl⟩ | ⟨si, hsi, hu, rfl, rfl⟩
  · exact h0 ha
  · unfold msgStateInit? at hsi
    cases hc : tf.inMsgState with
    | none => rw [hc] at hsi; cases hsi
    | some c => rw [hc] at hsi; exact hdeploy c si (hdep c hc hu) hsi

/-- **One transaction**: from the obligation on runs, an account with the code `C` and data satisfying `P` (or
deployed with them) obeys the rule. -/
theorem obeys_of_txEffect {C : Cell} {P : Option Cell → Prop} {R : Env → Cell → Cell → Cell → Prop}
    (hrun : KeepsRule C P R) {Init : Cell → Prop} {t₀ tf : Tx} {e : Env}
    (h0 : t₀.accStatus = .active → t₀.newCode = some C ∧ P t₀.newData) (hdep : DeployOK Init tf)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data)
    (h : Untouched t₀ tf ∨ ∃ code data c4 c5, TookEffect e code data c4 c5 t₀ tf) : Obeys C P R e t₀ tf := by
  rcases h with h | ⟨code, data, c4, c5, hwf, hsrc, hran, hd, hnc, hsend⟩
  · exact Or.inl h
  · obtain ⟨hcode, hp⟩ := hsrc.inv (Inv := fun code data => code = some C ∧ P data) h0 hdep hdeploy
    cases hcode
    obtain ⟨h4, hno, hr⟩ := hrun e data c4 c5 hwf hp hran
    refine Or.inr ⟨data, c4, c5, hp, hsrc, hran, ?_, hd, h4, hsend, hr⟩
    rcases hnc with ⟨h, _⟩ | ⟨c, _, hc⟩
    · exact h
    · exact absurd hc (hno c)

/-- What a transaction that obeys leaves: an active account has the code `C` and data satisfying `P`. -/
theorem Obeys.inv {C : Cell} {P : Option Cell → Prop} {R : Env → Cell → Cell → Cell → Prop} {e : Env}
    {Init : Cell → Prop} {t₀ tf : Tx} (h : Obeys C P R e t₀ tf) (htf : tf.accStatus = .active)
    (h0 : t₀.accStatus = .active → t₀.newCode = some C ∧ P t₀.newData) (hdep : DeployOK Init tf)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data) :
    tf.newCode = some C ∧ P tf.newData := by
  rcases h with ⟨hs, _⟩ | ⟨data, c4, c5, _, _, _, hc, hd, h4, _, _⟩
  · exact (hs htf).inv (Inv := fun code data => code = some C ∧ P data) h0 hdep hdeploy
  · exact ⟨hc, by rw [hd]; exact h4⟩

/-- The invariant an account of the shard account `sa` satisfies: its code is `C`, its data satisfies `P`. -/
@[reducible] def CodeData (C : Cell) (P : Option Cell → Prop) (code data : Option Cell) : Prop :=
  code = some C ∧ P data

section

variable {configRoot : Cell} {Init Start : Cell → Prop} {C : Cell} {P : Option Cell → Prop}
  {R : Env → Cell → Cell → Cell → Prop}

/-- **One ordinary transaction** from a shard account whose active accounts have the code `C` and data
satisfying `P` obeys the rule in the environment of its inputs. -/
theorem EmulateRun.obeys (hrun : KeepsRule C P R)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data)
    {sa inMsg : Cell} {now lt : Nat} {seed : BitString} {libs : Option Cell} {tf : Tx} {sl : SizeLimits}
    {prevBlocks : Value} {cfg : Config} (hcfg : configOf configRoot prevBlocks = some cfg)
    (hg : Good (CodeData C P) sa) (h : EmulateRun cfg sa inMsg now lt seed libs tf sl) (hdep : DeployOK Init tf) :
    ∃ e wc addr t₀, msgEnv configRoot sa inMsg now lt prevBlocks = some e ∧ StartsFrom sa cfg wc addr .ord t₀ ∧
      Obeys C P R e t₀ tf := by
  obtain ⟨e, wc, addr, t₀, he, hst, h⟩ := h.txEffect hcfg
  exact ⟨e, wc, addr, t₀, he, hst, obeys_of_txEffect hrun (hst.good hg) hdep hdeploy h⟩

/-- **One tick-tock transaction** (`EmulateRun.obeys`). -/
theorem TickTockRun.obeys (hrun : KeepsRule C P R)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data)
    {sa : Cell} {isTock : Bool} {now lt : Nat} {seed : BitString} {libs : Option Cell} {tf : Tx} {sl : SizeLimits}
    {prevBlocks : Value} {cfg : Config} (hcfg : configOf configRoot prevBlocks = some cfg)
    (hg : Good (CodeData C P) sa) (h : TickTockRun cfg sa isTock now lt seed libs tf sl) :
    ∃ e wc addr t₀, tickTockEnv configRoot sa isTock now lt prevBlocks = some e ∧
      StartsFrom sa cfg wc addr (if isTock then .tock else .tick) t₀ ∧ Obeys C P R e t₀ tf := by
  have hi := (h.final hcfg).inMsgState
  obtain ⟨e, wc, addr, t₀, he, hst, h⟩ := h.txEffect hcfg
  refine ⟨e, wc, addr, t₀, he, hst, obeys_of_txEffect (Init := Init) hrun (hst.good hg) ?_ hdeploy h⟩
  intro c hc
  rw [hi] at hc
  cases hc

/-- A step keeps the invariant. -/
theorem Step.good_rule (hrun : KeepsRule C P R)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data)
    {sa sa' : Cell} (hs : Step configRoot Init sa sa') (hg : Good (CodeData C P) sa) : Good (CodeData C P) sa' := by
  intro wc addr sp a hu ha
  cases hs with
  | ord hash lt' _ hfin hacc hdep hh =>
    obtain ⟨htf, hc, hd⟩ := computeState_readBack hacc hfin.fits hh lt' hu ha
    obtain ⟨_, _, _, t₀, hst, h⟩ := hfin.txEffect
    rw [hc, hd]
    rcases h with h | ⟨e, h⟩
    · exact (obeys_of_txEffect (e := default) hrun (hst.good hg) hdep hdeploy (Or.inl h)).inv htf (hst.good hg) hdep hdeploy
    · exact (obeys_of_txEffect (e := e) hrun (hst.good hg) hdep hdeploy (Or.inr h)).inv htf (hst.good hg) hdep hdeploy
  | tickTock hash lt' _ hfin hacc hh =>
    obtain ⟨htf, hc, hd⟩ := computeState_readBack hacc hfin.fits hh lt' hu ha
    have hdep : DeployOK Init _ := fun c h => by rw [hfin.inMsgState] at h; cases h
    obtain ⟨_, _, _, _, t₀, hst, h⟩ := hfin.txEffect
    rw [hc, hd]
    rcases h with h | ⟨e, h⟩
    · exact (obeys_of_txEffect (e := default) hrun (hst.good hg) hdep hdeploy (Or.inl h)).inv htf (hst.good hg) hdep hdeploy
    · exact (obeys_of_txEffect (e := e) hrun (hst.good hg) hdep hdeploy (Or.inr h)).inv htf (hst.good hg) hdep hdeploy

/-- **The invariant over all transactions**, from the obligation of the invariant and the rule. -/
theorem Reachable.good_rule (hstart : ∀ sa, Start sa → Good (CodeData C P) sa)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data)
    (hrun : KeepsRule C P R) {sa : Cell} (h : Reachable configRoot Init Start sa) : Good (CodeData C P) sa := by
  induction h with
  | start hs => exact hstart _ hs
  | step _ hs ih => exact Step.good_rule hrun hdeploy hs ih

/-- **The rule over all transactions.** In every shard account `sa` reachable by transactions, every ordinary
transaction the model runs (`emulate`, any message `inMsg`, time, logical time, seed, libraries, previous blocks)
obeys the rule (`Obeys`) in the environment `e` computed from these inputs (`msgEnv`: the sender, the body, the value,
the balance, ... of this very message to this very account): with `t₀` the account's state read from `sa` and `tf`
the state from which `Tx.computeState` writes the new account `acc`. -/
theorem Reachable.emulate_obeys (hstart : ∀ sa, Start sa → Good (CodeData C P) sa)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data)
    (hrun : KeepsRule C P R) {sa : Cell} (h : Reachable configRoot Init Start sa)
    {inMsg : Cell} {now lt : Nat} {seed : BitString} {libs : Option Cell} {prevBlocks : Value} {tx acc : Cell}
    (he : emulate configRoot sa inMsg now lt seed libs prevBlocks = .ok tx acc)
    (hdep : ∀ tf sl, EmulateFinal configRoot sa inMsg now lt seed libs tf sl → DeployOK Init tf) :
    ∃ e cfg wc addr t₀ tf sl t', msgEnv configRoot sa inMsg now lt prevBlocks = some e ∧
      configOf configRoot prevBlocks = some cfg ∧ StartsFrom sa cfg wc addr .ord t₀ ∧
      EmulateRun cfg sa inMsg now lt seed libs tf sl ∧ tf.computeState sl = some (t', acc) ∧ Obeys C P R e t₀ tf := by
  have h1 := emulate_run configRoot sa inMsg now lt seed libs prevBlocks
  unfold OKp at h1
  rw [he] at h1
  obtain ⟨cfg, tf, sl, t', hcfg, hcs, hf⟩ := h1
  obtain ⟨e, wc, addr, t₀, h2, h3, h4⟩ :=
    hf.obeys hrun hdeploy hcfg (Reachable.good_rule hstart hdeploy hrun h) (hdep tf sl (hf.final hcfg))
  exact ⟨e, cfg, wc, addr, t₀, tf, sl, t', h2, hcfg, h3, hf, hcs, h4⟩

/-- The rule over all transactions, for a tick-tock transaction (`Reachable.emulate_obeys`). -/
theorem Reachable.emulateTickTock_obeys (hstart : ∀ sa, Start sa → Good (CodeData C P) sa)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data)
    (hrun : KeepsRule C P R) {sa : Cell} (h : Reachable configRoot Init Start sa)
    {isTock : Bool} {now lt : Nat} {seed : BitString} {libs : Option Cell} {prevBlocks : Value} {tx acc : Cell}
    (he : emulateTickTock configRoot sa isTock now lt seed libs prevBlocks = .ok tx acc) :
    ∃ e cfg wc addr t₀ tf sl t', tickTockEnv configRoot sa isTock now lt prevBlocks = some e ∧
      configOf configRoot prevBlocks = some cfg ∧ StartsFrom sa cfg wc addr (if isTock then .tock else .tick) t₀ ∧
      TickTockRun cfg sa isTock now lt seed libs tf sl ∧ tf.computeState sl = some (t', acc) ∧ Obeys C P R e t₀ tf := by
  have h1 := emulateTickTock_run configRoot sa isTock now lt seed libs prevBlocks
  unfold OKp at h1
  rw [he] at h1
  obtain ⟨cfg, tf, sl, t', hcfg, hcs, hf⟩ := h1
  obtain ⟨e, wc, addr, t₀, h2, h3, h4⟩ := hf.obeys hrun hdeploy hcfg (Reachable.good_rule hstart hdeploy hrun h)
  exact ⟨e, cfg, wc, addr, t₀, tf, sl, t', h2, hcfg, h3, hf, hcs, h4⟩

end

end TvmLean.Tx
