import TvmLean.Proofs.Tx.Induction
import TvmLean.Proofs.Tx.InputsProof
import TvmLean.Proofs.Tx.ActionOut
import TvmLean.Proofs.Tx.Upgrade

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
* `Obeys C P K R e t₀ tf`: no committed run took effect, or the run that did, of the code `C` from data
  satisfying `P` in `e`, satisfies `R`; from the obligation on runs (`KeepsRule`), **one step**: `EmulateRun.obeys`;
* **over all reachable states**: `Reachable.good_rule`: the invariant holds in every reachable shard account, for a code
  that never changes; `ReachableWhile.good_rule`: while the code is `C`, for one that installs codes satisfying a
  condition `K`. `Good.emulate_obeys`, `Good.emulateTickTock_obeys`: every transaction of the model from a shard account
  where the invariant holds obeys the rule; so `Reachable.emulate_obeys`, `ReachableWhile.emulate_obeys` and their
  `emulateTickTock` twins, over all reachable states.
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

/-- Every message the transaction ending in `tf` sends is one that a `SENDRAWMSG` action of the action list `c5` sends
(`SentBy`: the cell of an `OutMsg` whose source, destination, value, body, ... are those `SentAs` says), or the bounce of
its message. -/
def Sends (e : Env) (c5 : Cell) (tf : Tx) : Prop :=
  ∃ t : Tx, (∀ m ∈ t.outMsgs, SentBy e c5 m) ∧ (tf = t ∨ t.bouncePhaseRun = .ok (some tf))

/-- A committed run of the code `code` from the data `data` in the environment `e` took effect in the
transaction from `t₀` to `tf`: the data is its `c4`, the code that of the `SETCODE`s of its `c5`, and the
messages those of the `SENDRAWMSG`s of `c5`, and the bounce. -/
def TookEffect (Lib : LibCond) (e : Env) (code : Cell) (data : Option Cell) (c4 c5 : Cell) (t₀ tf : Tx) : Prop :=
  e.WF ∧ Source t₀ tf (some code) data ∧ RanInWith Lib e code data c4 c5 ∧ tf.newData = some c4 ∧
    NewCode c5 (some code) tf.newCode ∧ Sends e c5 tf

/-- Without a `SENDRAWMSG` action nothing is sent but the bounce. -/
theorem Sends.quiet {e : Env} {c5 : Cell} {tf : Tx} (h : Sends e c5 tf) (hno : ∀ mode msg, ¬ActionIn c5 (.sendMsg mode msg)) :
    Quiet tf := by
  obtain ⟨t, hm, ht⟩ := h
  have h0 : t.outMsgs = #[] := by
    apply Array.eq_empty_of_size_eq_zero
    rcases Nat.eq_zero_or_pos t.outMsgs.size with h | h
    · exact h
    · obtain ⟨_, _, mode, msg, _, hin, _⟩ := hm t.outMsgs[0] (Array.getElem_mem h)
      exact absurd hin.actionIn (hno mode msg)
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
    ∃ code c4 c5, u.newCode = some code ∧ RanInWith ⟨(· ∈ u.vmLibs), (· = u.gv)⟩ u.env code u.newData c4 c5 ∧ u.computePhase.newData = some c4 ∧
      u.computePhase.actions = some c5 := by
  obtain ⟨code, st, h1, h2, h4, h5, h6, h7, hf⟩ :=
    OKo_of (OKe_of (computePhaseRun_facts t₀ gas sl seed h3) hc) rfl hs
  exact ⟨code, _, _, h1, ⟨st, h2, hf.starts h1, h4, h5, rfl, rfl, hf.gv, fun l hl => hf.libs ▸ hl⟩, h6, h7⟩

/-- The phases from the compute phase on, from `t2` (before the compute phase) to `tf`: `effect_of_phases` for
any status at the end, with the environment of the run and the messages. -/
theorem txEffect_of_phases {Lib : LibCond} {t₀ t2 t3 t4 tf : Tx} {gas : GasPrices} {sl : SizeLimits} {seed : BitString}
    (h0 : t2.accStatus = .active → t₀.accStatus = .active ∧ t2.newCode = t₀.newCode ∧ t2.newData = t₀.newData)
    (hu : t2.useMsgState = false) (hw : t2.wasActivated = false) (hs : t2.computePhase.success = false)
    (hc : t2.computePhaseRun gas sl seed = .ok (some t3))
    (ha : (t3.computePhase.success = true ∧ t3.actionPhaseRun sl = .ok (some t4)) ∨
      (¬t3.computePhase.success = true ∧ t4 = t3))
    (hb : tf = t4 ∨ t4.bouncePhaseRun = .ok (some tf)) (hout : t3.outMsgs = #[]) (hwf : t3.env.WF)
    (hl : tf.inMsgState = t2.inMsgState → Lib.Of t3.gv t3.vmLibs) :
    Untouched t₀ tf ∨
      (t3.computePhase.success = true ∧ ∃ code data c4 c5, TookEffect Lib t3.env code data c4 c5 t₀ tf) := by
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
    rcases OKo_of (OKe_of (actionPhaseRun_out t3.env t3 sl ⟨rfl, rfl, rfl, rfl⟩ hout (Nat.le_refl _) (Nat.le_add_right _ _)) hap) rfl with ⟨e1, e2, e3⟩ | ⟨c5₀, h5, hd, hnc, hm⟩
    · refine Or.inl ⟨fun _ => ?_, hq (e3.trans hout)⟩
      rw [hbk.2.1, hbk.2.2.1, e1, e2]
      exact hsrc hact3
    · obtain ⟨code, c4, c5, hcode, hran, h4, h5'⟩ := computePhaseRun_env hs hc hsucc
      obtain rfl : c5 = c5₀ := Option.some.inj (h5'.symm.trans h5)
      refine Or.inr ⟨hsucc, code, t3.newData, c4, c5, hwf, ?_, ?_, ?_, ?_, t4, hm, hb⟩
      · rw [← hcode]; exact hsrc hact3
      · obtain ⟨st, r1, r2, r3, r4, r5, r6, r7⟩ := hran
        obtain ⟨hv, hls⟩ := hl (by rw [hbk.2.2.2.1, hak.1, hin3])
        exact ⟨st, r1, r2, r3, r4, r5, r6, r7.1.symm ▸ hv, fun l h => hls l (r7.2 l h)⟩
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
    (hb : tf = t4 ∨ t4.bouncePhaseRun = .ok (some tf)) {Lib : LibCond} {configRoot : Cell}
    (hl : LibsOf Lib configRoot sa libs tf) (hv : Lib.ver cfg.globalVersion) :
    StartsFrom sa cfg wc addr .ord t0 ∧ (Untouched t0 tf ∨
      (t3.computePhase.success = true ∧ ∃ code data c4 c5, TookEffect Lib t3.env code data c4 c5 t0 tf)) := by
  have hstart := OKe_of (newTx_spec cfg sa inMsg .ord wc addr addrBits lt now libs) hnew
  refine ⟨hstart, ?_⟩
  obtain ⟨a, _, _, _, _, _, hu0, hw0, _, hs0, _, _, _⟩ := hstart
  have ⟨_, ⟨c1, d1, _, s1, u1, w1, _⟩, cp1, _⟩ := OKe_of (OKo_of (unpackInputMsg_spec t0 sl fwd) hin) rfl
  have ⟨⟨_, _, cp2, _⟩, c2, d2, u2, w2, st2⟩ := StorageCredit.spec hsc
  have hs2 : t2.computePhase.success = false := by rw [cp2, cp1, hs0]
  obtain ⟨hwf, hout⟩ := msg_env_wf hnew hin hsc hc hs2
  refine txEffect_of_phases ?_ (by rw [u2, u1, hu0]) (by rw [w2, w1, hw0]) hs2 hc ha hb hout hwf
    (fun hin' => vmLibs_of hnew ((unpackInputMsg_libs hin).trans hsc.libs) hc hin' hl (by rw [gv_of_msg hnew hin hsc hc]; exact hv))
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
      (¬t3.computePhase.success = true ∧ tf = t3)) {Lib : LibCond} {configRoot : Cell}
    (hl : LibsOf Lib configRoot sa libs tf) (hv : Lib.ver cfg.globalVersion) :
    StartsFrom sa cfg wc addr (if isTock then .tock else .tick) t0 ∧ (Untouched t0 tf ∨
      (t3.computePhase.success = true ∧ ∃ code data c4 c5, TookEffect Lib t3.env code data c4 c5 t0 tf)) := by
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
    (fun hin' => vmLibs_of hnew (storagePhaseRun_libs hs) hc hin' hl (by rw [gv_of_tickTock hnew hs hc]; exact hv))
  intro h2
  refine ⟨?_, c2, d2⟩
  rcases st2 with ⟨e1, _⟩ | ⟨_, e2, _⟩ | ⟨e1, _⟩
  · rw [← e1]; exact h2
  · rw [e2] at h2; cases h2
  · rw [e1] at h2; cases h2

/-- What an ordinary transaction does (`EmulateFinal.effect` with the environment and the messages), in an
environment of which only `Env.WF` is said; `EmulateRun.txEffect` says which it is. -/
theorem EmulateFinal.txEffect {configRoot : Cell} (h : EmulateFinal configRoot sa inMsg now lt seed libs tf sl) {Lib : LibCond}
    (hl : LibsOf Lib configRoot sa libs tf) :
    ∃ cfg wc addr t₀, StartsFrom sa cfg wc addr .ord t₀ ∧
      (Untouched t₀ tf ∨ ∃ e code data c4 c5, TookEffect Lib e code data c4 c5 t₀ tf) := by
  obtain ⟨cfg, wc, addr, addrBits, t0, pricing, gas, fwd, t1, t2, t3, t4, ⟨c, pb, hdec, hcfg⟩, _, hnew, hin, ⟨nc, hsc⟩, hc, ha, hb⟩ := h
  obtain ⟨h1, h2⟩ := msg_effect hnew hin hsc hc ha hb hl (by rw [hcfg]; exact hl.ver c hdec)
  exact ⟨cfg, wc, addr, t0, h1, h2.imp id fun ⟨_, h⟩ => ⟨_, h⟩⟩

theorem TickTockFinal.txEffect {configRoot : Cell} (h : TickTockFinal configRoot sa isTock now lt seed libs tf sl) {Lib : LibCond}
    (hl : LibsOf Lib configRoot sa libs tf) :
    ∃ cfg wc addr kind t₀, StartsFrom sa cfg wc addr kind t₀ ∧
      (Untouched t₀ tf ∨ ∃ e code data c4 c5, TookEffect Lib e code data c4 c5 t₀ tf) := by
  obtain ⟨cfg, kind, wc, addr, addrBits, t0, pricing, gas, fwd, t2, t3, ⟨c, pb, hdec, hcfg⟩, _, hnew, hkind, hs, hc, ha⟩ := h
  have hk : kind = if isTock then .tock else .tick := by
    rcases hkind with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp [h]
  subst hk
  obtain ⟨h1, h2⟩ := tickTock_effect hnew hs hc ha hl (by rw [hcfg]; exact hl.ver c hdec)
  exact ⟨cfg, wc, addr, _, t0, h1, h2.imp id fun ⟨_, h⟩ => ⟨_, h⟩⟩

theorem LibsOf.ver_of {configRoot : Cell} {Lib : LibCond} {prevBlocks : Value} {cfg : Config} (hl : LibsOf Lib configRoot sa libs tf)
    (h : configOf configRoot prevBlocks = some cfg) : Lib.ver cfg.globalVersion := by
  unfold configOf at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  exact hl.ver c hc

/-- **What an ordinary transaction does, in the environment computed from its inputs** (`msgEnv`): no committed run
took effect, or one of the account's code in that environment did. -/
theorem EmulateRun.txEffect {configRoot : Cell} {prevBlocks : Value} {cfg : Config}
    (hcfg : configOf configRoot prevBlocks = some cfg) (h : EmulateRun cfg sa inMsg now lt seed libs tf sl) {Lib : LibCond}
    (hl : LibsOf Lib configRoot sa libs tf) :
    ∃ e wc addr t₀, msgEnv configRoot sa inMsg now lt prevBlocks = some e ∧ StartsFrom sa cfg wc addr .ord t₀ ∧
      (Untouched t₀ tf ∨ ∃ code data c4 c5, TookEffect Lib e code data c4 c5 t₀ tf) := by
  obtain ⟨addrBits, wc, addr, t0, pricing, gas, fwd, t1, t2, t3, t4, haddr, hstd, hnew, hin, hsc, hc, ha, hb⟩ := h
  obtain ⟨a, m, hacc, hm, _, henv⟩ := msg_env hstd hnew hin hsc hc
  obtain ⟨nc, hsc'⟩ := hsc.storageCredit
  obtain ⟨h1, h2⟩ := msg_effect hnew hin hsc' hc ha hb hl (hl.ver_of hcfg)
  refine ⟨_, wc, addr, t0, msgEnv_eq hcfg haddr hacc hm, h1, h2.imp id fun ⟨hs, h⟩ => ?_⟩
  rw [← henv hs]
  exact h

/-- What a tick or tock transaction does, in the environment computed from its inputs (`tickTockEnv`). -/
theorem TickTockRun.txEffect {configRoot : Cell} {prevBlocks : Value} {cfg : Config}
    (hcfg : configOf configRoot prevBlocks = some cfg) (h : TickTockRun cfg sa isTock now lt seed libs tf sl) {Lib : LibCond}
    (hl : LibsOf Lib configRoot sa libs tf) :
    ∃ e wc addr t₀, tickTockEnv configRoot sa isTock now lt prevBlocks = some e ∧
      StartsFrom sa cfg wc addr (if isTock then .tock else .tick) t₀ ∧
      (Untouched t₀ tf ∨ ∃ code data c4 c5, TookEffect Lib e code data c4 c5 t₀ tf) := by
  obtain ⟨addrBits, wc, addr, t0, pricing, gas, fwd, t2, t3, haddr, hstd, hnew, hs, hc, ha⟩ := h
  obtain ⟨a, hacc, _, henv⟩ := tickTock_env hstd hnew hs hc
  obtain ⟨h1, h2⟩ := tickTock_effect hnew hs hc ha hl (hl.ver_of hcfg)
  refine ⟨_, wc, addr, t0, tickTockEnv_eq hcfg haddr hacc, h1, h2.imp id fun ⟨hs, h⟩ => ?_⟩
  rw [← henv hs]
  exact h

end

/-! ## Rules -/

/-- **The obligation of an invariant `P` and a rule `R`** of the code `C`: every committed run of `C`, in any
environment and from any data satisfying `P`, commits data satisfying `P` and an action list whose `SETCODE`s install
codes satisfying `K` only (`fun _ _ => False`: it has none), and `R` holds of the environment, the data before, the data
and the action list committed. Of the runs whose global version and library collections satisfy `Lib`. -/
def KeepsRuleWith (Lib : LibCond) (C : Cell) (P : Option Cell → Prop) (K : Env → Cell → Prop) (R : Env → Cell → Cell → Cell → Prop) : Prop :=
  ∀ e data c4 c5, e.WF → P data → RanInWith Lib e C data c4 c5 →
    P (some c4) ∧ (∀ c, Installs c5 c → K e c) ∧ R e (data.getD Cell.empty) c4 c5

/-- `KeepsRuleWith` with any libraries. -/
abbrev KeepsRule : Cell → (Option Cell → Prop) → (Env → Cell → Prop) → (Env → Cell → Cell → Cell → Prop) → Prop :=
  KeepsRuleWith .any

/-- The transaction from `t₀` to `tf` in the environment `e` obeys the rule `R`: either no committed run took
effect (the code and the data are those the account ran with, nothing is sent but the bounce), or its new data and
messages are those of a committed run of the code `C` in `e`, from data satisfying `P`, `R` holds of that run, and the
code stays `C` or becomes one satisfying `K`. -/
def Obeys (C : Cell) (P : Option Cell → Prop) (K : Env → Cell → Prop) (R : Env → Cell → Cell → Cell → Prop) (e : Env)
    (t₀ tf : Tx) : Prop :=
  Untouched t₀ tf ∨ ∃ data c4 c5, P data ∧ Source t₀ tf (some C) data ∧ RanIn e C data c4 c5 ∧
    (tf.newCode = some C ∨ ∃ c, tf.newCode = some c ∧ K e c) ∧ tf.newData = some c4 ∧ P (some c4) ∧ Sends e c5 tf ∧
    R e (data.getD Cell.empty) c4 c5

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
theorem obeys_of_txEffect {Lib : LibCond} {C : Cell} {P : Option Cell → Prop} {K : Env → Cell → Prop}
    {R : Env → Cell → Cell → Cell → Prop}
    (hrun : KeepsRuleWith Lib C P K R) {Init : Cell → Prop} {t₀ tf : Tx} {e : Env}
    (h0 : t₀.accStatus = .active → t₀.newCode = some C ∧ P t₀.newData) (hdep : DeployOK Init tf)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data)
    (h : Untouched t₀ tf ∨ ∃ code data c4 c5, TookEffect Lib e code data c4 c5 t₀ tf) : Obeys C P K R e t₀ tf := by
  rcases h with h | ⟨code, data, c4, c5, hwf, hsrc, hran, hd, hnc, hsend⟩
  · exact Or.inl h
  · obtain ⟨hcode, hp⟩ := hsrc.inv (Inv := fun code data => code = some C ∧ P data) h0 hdep hdeploy
    cases hcode
    obtain ⟨h4, hk, hr⟩ := hrun e data c4 c5 hwf hp hran
    refine Or.inr ⟨data, c4, c5, hp, hsrc, hran.ranIn, ?_, hd, h4, hsend, hr⟩
    rcases hnc with ⟨h, _⟩ | ⟨c, h, hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨c, h, hk c hc⟩

/-- What a transaction that obeys leaves: an active account has the code `C`, or one satisfying `K`, and data satisfying
`P`. -/
theorem Obeys.inv {C : Cell} {P : Option Cell → Prop} {K : Env → Cell → Prop} {R : Env → Cell → Cell → Cell → Prop}
    {e : Env} {Init : Cell → Prop} {t₀ tf : Tx} (h : Obeys C P K R e t₀ tf) (htf : tf.accStatus = .active)
    (h0 : t₀.accStatus = .active → t₀.newCode = some C ∧ P t₀.newData) (hdep : DeployOK Init tf)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data) :
    (tf.newCode = some C ∨ ∃ c, tf.newCode = some c ∧ K e c) ∧ P tf.newData := by
  rcases h with ⟨hs, _⟩ | ⟨data, c4, c5, _, _, _, hc, hd, h4, _, _⟩
  · have := (hs htf).inv (Inv := fun code data => code = some C ∧ P data) h0 hdep hdeploy
    exact ⟨Or.inl this.1, this.2⟩
  · exact ⟨hc, by rw [hd]; exact h4⟩

/-- The invariant an account of the shard account `sa` satisfies: its code is `C`, its data satisfies `P`. -/
@[reducible] def CodeData (C : Cell) (P : Option Cell → Prop) (code data : Option Cell) : Prop :=
  code = some C ∧ P data

section

variable {configRoot : Cell} {Lib : LibCond} {Init Start : Cell → Prop} {C : Cell} {P : Option Cell → Prop} {K : Env → Cell → Prop}
  {R : Env → Cell → Cell → Cell → Prop}

/-- **One ordinary transaction** from a shard account whose active accounts have the code `C` and data
satisfying `P` obeys the rule in the environment of its inputs. -/
theorem EmulateRun.obeys (hrun : KeepsRuleWith Lib C P K R)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data)
    {sa inMsg : Cell} {now lt : Nat} {seed : BitString} {libs : Option Cell} {tf : Tx} {sl : SizeLimits}
    {prevBlocks : Value} {cfg : Config} (hcfg : configOf configRoot prevBlocks = some cfg)
    (hg : Good (CodeData C P) sa) (h : EmulateRun cfg sa inMsg now lt seed libs tf sl) (hdep : DeployOK Init tf) (hl : LibsOf Lib configRoot sa libs tf) :
    ∃ e wc addr t₀, msgEnv configRoot sa inMsg now lt prevBlocks = some e ∧ StartsFrom sa cfg wc addr .ord t₀ ∧
      Obeys C P K R e t₀ tf := by
  obtain ⟨e, wc, addr, t₀, he, hst, h⟩ := h.txEffect hcfg hl
  exact ⟨e, wc, addr, t₀, he, hst, obeys_of_txEffect hrun (hst.good hg) hdep hdeploy h⟩

/-- **One tick-tock transaction** (`EmulateRun.obeys`). -/
theorem TickTockRun.obeys (hrun : KeepsRuleWith Lib C P K R)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data)
    {sa : Cell} {isTock : Bool} {now lt : Nat} {seed : BitString} {libs : Option Cell} {tf : Tx} {sl : SizeLimits}
    {prevBlocks : Value} {cfg : Config} (hcfg : configOf configRoot prevBlocks = some cfg)
    (hg : Good (CodeData C P) sa) (h : TickTockRun cfg sa isTock now lt seed libs tf sl)
    (hl : LibsOf Lib configRoot sa libs tf) :
    ∃ e wc addr t₀, tickTockEnv configRoot sa isTock now lt prevBlocks = some e ∧
      StartsFrom sa cfg wc addr (if isTock then .tock else .tick) t₀ ∧ Obeys C P K R e t₀ tf := by
  have hi := (h.final hcfg).inMsgState
  obtain ⟨e, wc, addr, t₀, he, hst, h⟩ := h.txEffect hcfg hl
  refine ⟨e, wc, addr, t₀, he, hst, obeys_of_txEffect (Init := Init) hrun (hst.good hg) ?_ hdeploy h⟩
  intro c hc
  rw [hi] at hc
  cases hc

/-- The code and data after a step: the code is `C`, or one satisfying `K` in some environment, the data satisfies
`P`. -/
@[reducible] def CodeOrInstalled (C : Cell) (P : Option Cell → Prop) (K : Env → Cell → Prop) (code data : Option Cell) :
    Prop :=
  (code = some C ∨ ∃ c e, code = some c ∧ K e c) ∧ P data

/-- A step from an account with the code `C`. -/
theorem StepWith.good_codes (hrun : KeepsRuleWith Lib C P K R)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data)
    {sa sa' : Cell} (hs : StepWith Lib configRoot Init sa sa') (hg : Good (CodeData C P) sa) :
    Good (CodeOrInstalled C P K) sa' := by
  intro wc addr sp a hu ha
  have key : ∀ {t₀ tf : Tx}, (t₀.accStatus = .active → t₀.newCode = some C ∧ P t₀.newData) → DeployOK Init tf →
      tf.accStatus = .active → (Untouched t₀ tf ∨ ∃ e code data c4 c5, TookEffect Lib e code data c4 c5 t₀ tf) →
      CodeOrInstalled C P K tf.newCode tf.newData := by
    intro t₀ tf h0 hdep htf h
    have fin : ∀ e, (Untouched t₀ tf ∨ ∃ code data c4 c5, TookEffect Lib e code data c4 c5 t₀ tf) →
        CodeOrInstalled C P K tf.newCode tf.newData := by
      intro e h
      obtain ⟨hc, hp⟩ := (obeys_of_txEffect hrun h0 hdep hdeploy h).inv htf h0 hdep hdeploy
      exact ⟨hc.imp id fun ⟨c, h1, h2⟩ => ⟨c, e, h1, h2⟩, hp⟩
    rcases h with h | ⟨e, h⟩
    · exact fin default (Or.inl h)
    · exact fin e (Or.inr h)
  cases hs with
  | ord hash lt' _ hfin hacc hdep hh hl =>
    obtain ⟨htf, hc, hd⟩ := computeState_readBack hacc hfin.fits hh lt' hu ha
    obtain ⟨_, _, _, t₀, hst, h⟩ := hfin.txEffect hl
    rw [hc, hd]
    exact key (hst.good hg) hdep htf h
  | tickTock hash lt' _ hfin hacc hh hl =>
    obtain ⟨htf, hc, hd⟩ := computeState_readBack hacc hfin.fits hh lt' hu ha
    obtain ⟨_, _, _, _, t₀, hst, h⟩ := hfin.txEffect hl
    rw [hc, hd]
    exact key (hst.good hg) (fun c h => by rw [hfin.inMsgState] at h; cases h) htf h

/-- **While the code is `C`**: in every shard account reachable by transactions followed only from accounts with the code
`C` (`ReachableWhile`), an active account has the code `C` or one that a run installed (`K`), and data satisfying `P`. -/
theorem ReachableWhileWith.good_rule (hstart : ∀ sa, Start sa → Good (CodeOrInstalled C P K) sa)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data)
    (hrun : KeepsRuleWith Lib C P K R) {sa : Cell} (h : ReachableWhileWith Lib configRoot Init Start C sa) :
    Good (CodeOrInstalled C P K) sa := by
  induction h with
  | start hs => exact hstart _ hs
  | step _ hcode hs ih =>
    exact StepWith.good_codes hrun hdeploy hs fun wc addr sp a hu ha => ⟨hcode wc addr sp a hu ha, (ih wc addr sp a hu ha).2⟩

/-- A step keeps the invariant, if a run installs the code `C` itself at most. -/
theorem StepWith.good_rule (hrun : KeepsRuleWith Lib C P K R) (hK : ∀ e c, K e c → c = C)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data)
    {sa sa' : Cell} (hs : StepWith Lib configRoot Init sa sa') (hg : Good (CodeData C P) sa) : Good (CodeData C P) sa' := by
  intro wc addr sp a hu ha
  obtain ⟨hc, hp⟩ := StepWith.good_codes hrun hdeploy hs hg wc addr sp a hu ha
  refine ⟨?_, hp⟩
  rcases hc with h | ⟨c, e, h, hk⟩
  · exact h
  · rw [h, hK e c hk]

/-- **The invariant over all transactions**, from the obligation of the invariant and the rule. -/
theorem ReachableWith.good_rule (hstart : ∀ sa, Start sa → Good (CodeData C P) sa)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data)
    (hrun : KeepsRuleWith Lib C P K R) (hK : ∀ e c, K e c → c = C) {sa : Cell} (h : ReachableWith Lib configRoot Init Start sa) :
    Good (CodeData C P) sa := by
  induction h with
  | start hs => exact hstart _ hs
  | step _ hs ih => exact StepWith.good_rule hrun hK hdeploy hs ih

/-- **One transaction of the model** from a shard account whose active accounts have the code `C` and data satisfying `P`:
every ordinary transaction the model runs (`emulate`, any message `inMsg`, time, logical time, seed, libraries, previous
blocks) obeys the rule (`Obeys`) in the environment `e` computed from these inputs (`msgEnv`: the sender, the body, the
value, the balance, ... of this very message to this very account): with `t₀` the account's state read from `sa` and `tf`
the state from which `Tx.computeState` writes the new account `acc`. -/
theorem Good.emulate_obeys (hrun : KeepsRuleWith Lib C P K R)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data)
    {sa : Cell} (hg : Good (CodeData C P) sa)
    {inMsg : Cell} {now lt : Nat} {seed : BitString} {libs : Option Cell} {prevBlocks : Value} {tx acc : Cell}
    (he : emulate configRoot sa inMsg now lt seed libs prevBlocks = .ok tx acc)
    (hdep : ∀ tf sl, EmulateFinal configRoot sa inMsg now lt seed libs tf sl → DeployOK Init tf)
    (hlib : ∀ tf sl, EmulateFinal configRoot sa inMsg now lt seed libs tf sl → LibsOf Lib configRoot sa libs tf) :
    ∃ e cfg wc addr t₀ tf sl t', msgEnv configRoot sa inMsg now lt prevBlocks = some e ∧
      configOf configRoot prevBlocks = some cfg ∧ StartsFrom sa cfg wc addr .ord t₀ ∧
      EmulateRun cfg sa inMsg now lt seed libs tf sl ∧ tf.computeState sl = some (t', acc) ∧ Obeys C P K R e t₀ tf := by
  have h1 := emulate_run configRoot sa inMsg now lt seed libs prevBlocks
  unfold OKp at h1
  rw [he] at h1
  obtain ⟨cfg, tf, sl, t', hcfg, hcs, hf⟩ := h1
  obtain ⟨e, wc, addr, t₀, h2, h3, h4⟩ := hf.obeys hrun hdeploy hcfg hg (hdep tf sl (hf.final hcfg)) (hlib tf sl (hf.final hcfg))
  exact ⟨e, cfg, wc, addr, t₀, tf, sl, t', h2, hcfg, h3, hf, hcs, h4⟩

/-- One tick or tock transaction of the model (`Good.emulate_obeys`), in the environment `tickTockEnv`. -/
theorem Good.emulateTickTock_obeys (hrun : KeepsRuleWith Lib C P K R)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data)
    {sa : Cell} (hg : Good (CodeData C P) sa)
    {isTock : Bool} {now lt : Nat} {seed : BitString} {libs : Option Cell} {prevBlocks : Value} {tx acc : Cell}
    (he : emulateTickTock configRoot sa isTock now lt seed libs prevBlocks = .ok tx acc)
    (hlib : ∀ tf sl, TickTockFinal configRoot sa isTock now lt seed libs tf sl → LibsOf Lib configRoot sa libs tf) :
    ∃ e cfg wc addr t₀ tf sl t', tickTockEnv configRoot sa isTock now lt prevBlocks = some e ∧
      configOf configRoot prevBlocks = some cfg ∧ StartsFrom sa cfg wc addr (if isTock then .tock else .tick) t₀ ∧
      TickTockRun cfg sa isTock now lt seed libs tf sl ∧ tf.computeState sl = some (t', acc) ∧ Obeys C P K R e t₀ tf := by
  have h1 := emulateTickTock_run configRoot sa isTock now lt seed libs prevBlocks
  unfold OKp at h1
  rw [he] at h1
  obtain ⟨cfg, tf, sl, t', hcfg, hcs, hf⟩ := h1
  obtain ⟨e, wc, addr, t₀, h2, h3, h4⟩ := hf.obeys hrun hdeploy hcfg hg (hlib tf sl (hf.final hcfg))
  exact ⟨e, cfg, wc, addr, t₀, tf, sl, t', h2, hcfg, h3, hf, hcs, h4⟩

/-- **The rule over all transactions**, for a code that never changes: every ordinary transaction from a reachable shard
account obeys it (`Good.emulate_obeys`). -/
theorem ReachableWith.emulate_obeys (hstart : ∀ sa, Start sa → Good (CodeData C P) sa)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data)
    (hrun : KeepsRuleWith Lib C P K R) (hK : ∀ e c, K e c → c = C) {sa : Cell} (h : ReachableWith Lib configRoot Init Start sa)
    {inMsg : Cell} {now lt : Nat} {seed : BitString} {libs : Option Cell} {prevBlocks : Value} {tx acc : Cell}
    (he : emulate configRoot sa inMsg now lt seed libs prevBlocks = .ok tx acc)
    (hdep : ∀ tf sl, EmulateFinal configRoot sa inMsg now lt seed libs tf sl → DeployOK Init tf)
    (hlib : ∀ tf sl, EmulateFinal configRoot sa inMsg now lt seed libs tf sl → LibsOf Lib configRoot sa libs tf) :
    ∃ e cfg wc addr t₀ tf sl t', msgEnv configRoot sa inMsg now lt prevBlocks = some e ∧
      configOf configRoot prevBlocks = some cfg ∧ StartsFrom sa cfg wc addr .ord t₀ ∧
      EmulateRun cfg sa inMsg now lt seed libs tf sl ∧ tf.computeState sl = some (t', acc) ∧ Obeys C P K R e t₀ tf :=
  Good.emulate_obeys hrun hdeploy (ReachableWith.good_rule hstart hdeploy hrun hK h) he hdep hlib

/-- The rule over all transactions, for tick and tock. -/
theorem ReachableWith.emulateTickTock_obeys (hstart : ∀ sa, Start sa → Good (CodeData C P) sa)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data)
    (hrun : KeepsRuleWith Lib C P K R) (hK : ∀ e c, K e c → c = C) {sa : Cell} (h : ReachableWith Lib configRoot Init Start sa)
    {isTock : Bool} {now lt : Nat} {seed : BitString} {libs : Option Cell} {prevBlocks : Value} {tx acc : Cell}
    (he : emulateTickTock configRoot sa isTock now lt seed libs prevBlocks = .ok tx acc)
    (hlib : ∀ tf sl, TickTockFinal configRoot sa isTock now lt seed libs tf sl → LibsOf Lib configRoot sa libs tf) :
    ∃ e cfg wc addr t₀ tf sl t', tickTockEnv configRoot sa isTock now lt prevBlocks = some e ∧
      configOf configRoot prevBlocks = some cfg ∧ StartsFrom sa cfg wc addr (if isTock then .tock else .tick) t₀ ∧
      TickTockRun cfg sa isTock now lt seed libs tf sl ∧ tf.computeState sl = some (t', acc) ∧ Obeys C P K R e t₀ tf :=
  Good.emulateTickTock_obeys hrun hdeploy (ReachableWith.good_rule hstart hdeploy hrun hK h) he hlib

/-- The code `C` now, and the data a run or a start state left. -/
theorem ReachableWhileWith.good_now (hstart : ∀ sa, Start sa → Good (CodeOrInstalled C P K) sa)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data)
    (hrun : KeepsRuleWith Lib C P K R) {sa : Cell} (h : ReachableWhileWith Lib configRoot Init Start C sa)
    (hcode : Good (fun code' _ => code' = some C) sa) :
    Good (CodeData C P) sa := fun wc addr sp a hu ha =>
  ⟨hcode wc addr sp a hu ha, (ReachableWhileWith.good_rule hstart hdeploy hrun h wc addr sp a hu ha).2⟩

/-- **The rule over all transactions while the code is `C`**, for a code that may install others: every ordinary transaction
from a shard account reachable while the code is `C` (`ReachableWhile`), and whose code is `C` still, obeys the rule. -/
theorem ReachableWhileWith.emulate_obeys (hstart : ∀ sa, Start sa → Good (CodeOrInstalled C P K) sa)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data)
    (hrun : KeepsRuleWith Lib C P K R) {sa : Cell} (h : ReachableWhileWith Lib configRoot Init Start C sa)
    (hcode : Good (fun code' _ => code' = some C) sa)
    {inMsg : Cell} {now lt : Nat} {seed : BitString} {libs : Option Cell} {prevBlocks : Value} {tx acc : Cell}
    (he : emulate configRoot sa inMsg now lt seed libs prevBlocks = .ok tx acc)
    (hdep : ∀ tf sl, EmulateFinal configRoot sa inMsg now lt seed libs tf sl → DeployOK Init tf)
    (hlib : ∀ tf sl, EmulateFinal configRoot sa inMsg now lt seed libs tf sl → LibsOf Lib configRoot sa libs tf) :
    ∃ e cfg wc addr t₀ tf sl t', msgEnv configRoot sa inMsg now lt prevBlocks = some e ∧
      configOf configRoot prevBlocks = some cfg ∧ StartsFrom sa cfg wc addr .ord t₀ ∧
      EmulateRun cfg sa inMsg now lt seed libs tf sl ∧ tf.computeState sl = some (t', acc) ∧ Obeys C P K R e t₀ tf :=
  Good.emulate_obeys hrun hdeploy (ReachableWhileWith.good_now hstart hdeploy hrun h hcode) he hdep hlib

/-- The rule over all transactions while the code is `C`, for tick and tock. -/
theorem ReachableWhileWith.emulateTickTock_obeys (hstart : ∀ sa, Start sa → Good (CodeOrInstalled C P K) sa)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data)
    (hrun : KeepsRuleWith Lib C P K R) {sa : Cell} (h : ReachableWhileWith Lib configRoot Init Start C sa)
    (hcode : Good (fun code' _ => code' = some C) sa)
    {isTock : Bool} {now lt : Nat} {seed : BitString} {libs : Option Cell} {prevBlocks : Value} {tx acc : Cell}
    (he : emulateTickTock configRoot sa isTock now lt seed libs prevBlocks = .ok tx acc)
    (hlib : ∀ tf sl, TickTockFinal configRoot sa isTock now lt seed libs tf sl → LibsOf Lib configRoot sa libs tf) :
    ∃ e cfg wc addr t₀ tf sl t', tickTockEnv configRoot sa isTock now lt prevBlocks = some e ∧
      configOf configRoot prevBlocks = some cfg ∧ StartsFrom sa cfg wc addr (if isTock then .tock else .tick) t₀ ∧
      TickTockRun cfg sa isTock now lt seed libs tf sl ∧ tf.computeState sl = some (t', acc) ∧ Obeys C P K R e t₀ tf :=
  Good.emulateTickTock_obeys hrun hdeploy (ReachableWhileWith.good_now hstart hdeploy hrun h hcode) he hlib

end

@[inherit_doc ReachableWith.good_rule] abbrev Reachable.good_rule := @ReachableWith.good_rule
@[inherit_doc ReachableWith.emulate_obeys] abbrev Reachable.emulate_obeys := @ReachableWith.emulate_obeys
@[inherit_doc ReachableWith.emulateTickTock_obeys] abbrev Reachable.emulateTickTock_obeys := @ReachableWith.emulateTickTock_obeys
@[inherit_doc ReachableWhileWith.good_rule] abbrev ReachableWhile.good_rule := @ReachableWhileWith.good_rule
@[inherit_doc ReachableWhileWith.good_now] abbrev ReachableWhile.good_now := @ReachableWhileWith.good_now
@[inherit_doc ReachableWhileWith.emulate_obeys] abbrev ReachableWhile.emulate_obeys := @ReachableWhileWith.emulate_obeys
@[inherit_doc ReachableWhileWith.emulateTickTock_obeys] abbrev ReachableWhile.emulateTickTock_obeys := @ReachableWhileWith.emulateTickTock_obeys

end TvmLean.Tx
