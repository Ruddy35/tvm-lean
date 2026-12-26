import TvmLean.Proofs.Tx.Inputs

/-!
# The compute phase runs in the environment of the inputs

`EmulateRun.env`, `TickTockRun.env`: after a successful compute phase `t3` of a transaction the model returns, its
environment `t3.env` (TvmLean/Proofs/Tx/Env.lean) is `Env.ofMsg`, `Env.ofTickTock` of its inputs (`msgEnv`,
`tickTockEnv`, TvmLean/Proofs/Tx/Inputs.lean). One theorem per phase says what it does to the amounts exactly
(`*_funds`).
-/

namespace TvmLean.Tx

open TvmLean.Proofs.TxTac

/-! ## The phases, exactly -/

/-- The state a transaction starts from. -/
theorem newTx_funds (cfg : Config) (sa inMsg : Cell) (kind : TxKind) (wc : Int) (addr addrBits : BitString)
    (lt now : Nat) (libs : Option Cell) :
    OKe (fun r : Tx × Array StoragePrices × SizeLimits × GasPrices × MsgPrices =>
        ∃ a, Account.load sa wc addr (wc == -1 && cfg.isSpecialSmc addr) = some a ∧
          r.2.1 = cfg.storagePrices.getD #[] ∧ cfg.msgPrices (wc == -1) = some r.2.2.2.2 ∧
          r.1.cfg = cfg ∧ r.1.gv = cfg.globalVersion ∧ r.1.kind = kind ∧ r.1.now = now ∧ r.1.inMsg = inMsg ∧
          r.1.account = { a with blockLt := givenLt a lt - givenLt a lt % 1000000 } ∧
          r.1.accStatus = (if a.status == .nonexist then .uninit else a.status) ∧
          r.1.myAddr = a.myAddr ∧ r.1.myAddrExact = a.myAddrExact ∧ r.1.balance = a.balance.grams ∧
          r.1.balanceExtra = a.balance.extra ∧ r.1.msgBalanceRemaining = 0 ∧ r.1.msgExtra = none ∧
          r.1.duePayment = a.duePayment ∧ r.1.startLt = Nat.max (givenLt a lt) a.lastTransEndLt ∧
          r.1.inMsgInfo = { src := #[], dest := addrBits } ∧ r.1.inMsgBody = Slice.ofCell Cell.empty ∧
          r.1.inMsgState = none ∧ r.1.inMsgExtern = false ∧ r.1.bounceEnabled = false ∧ r.1.storagePhase = none ∧
          r.1.computePhase = {} ∧ r.1.outMsgs = #[] ∧ r.1.wasFrozen = false)
      (newTx cfg sa inMsg kind wc addr addrBits lt now libs) := by
  unfold newTx
  simp only [givenLt]
  tx_vcg
  all_goals try trivial
  all_goals
    apply Exists.intro
    apply And.intro
    · assumption
    refine ⟨?_, by with_reducible assumption, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [show cfg.storagePrices = some _ by with_reducible assumption]; rfl

/-- What the phases before the compute phase leave as it is, but the amounts. -/
@[reducible] def KeepsRest (t u : Tx) : Prop :=
  u.cfg = t.cfg ∧ u.gv = t.gv ∧ u.kind = t.kind ∧ u.now = t.now ∧ u.inMsg = t.inMsg ∧ u.account = t.account ∧
    u.myAddr = t.myAddr ∧ u.myAddrExact = t.myAddrExact ∧ u.computePhase = t.computePhase

/-! ### The parts of the message -/

theorem readHeader_int {msg : Cell} {a : IntMsgInfo × Slice} (h1 : ¬(!(Slice.ofCell msg).haveBits 1) = true)
    (h2 : (!((Slice.ofCell msg).readBits 1)[0]!) = true) (h3 : Reader.intMsgInfo (Slice.ofCell msg) = some a) :
    readHeader msg = some (false, a.1, a.2) := by
  unfold readHeader; dsimp only
  rw [if_neg h1, if_pos h2, h3]; rfl

theorem readHeader_ext {msg : Cell} {a : (BitString × BitString × Nat) × Slice}
    (h1 : ¬(!(Slice.ofCell msg).haveBits 1) = true) (h2 : ¬(!((Slice.ofCell msg).readBits 1)[0]!) = true)
    (h3 : Reader.extInMsgInfo (Slice.ofCell msg) = some a) :
    readHeader msg = some (true, { src := a.1.1, dest := a.1.2.1 }, a.2) := by
  unfold readHeader; dsimp only
  rw [if_neg h1, if_neg h2, h3]; rfl

theorem readInit_inline {s : Slice} {a : Cell × Slice} (h1 : (s.haveBits 2 && bitsToNat (s.readBits 2) == 2) = true)
    (h2 : Reader.stateInitCell (s.advanceBits 2) = some a) : readInit s = some (some a.1, a.2) := by
  unfold readInit
  rw [if_pos h1, h2]; rfl

theorem readInit_ref {s : Slice} (h1 : ¬(s.haveBits 2 && bitsToNat (s.readBits 2) == 2) = true)
    (h2 : (s.haveBits 2 && bitsToNat (s.readBits 2) == 3) = true) (h3 : ¬(!(s.advanceBits 2).haveRefs 1) = true) :
    readInit s = some (some (s.advanceBits 2).cell.refs[(s.advanceBits 2).refPos]!,
      { s.advanceBits 2 with refPos := (s.advanceBits 2).refPos + 1 }) := by
  unfold readInit; dsimp only
  rw [if_neg h1, if_pos h2, if_neg h3]

theorem readInit_none {s : Slice} (h1 : ¬(s.haveBits 2 && bitsToNat (s.readBits 2) == 2) = true)
    (h2 : ¬(s.haveBits 2 && bitsToNat (s.readBits 2) == 3) = true) (h3 : ¬(!s.haveBits 1) = true) :
    readInit s = some (none, s.advanceBits 1) := by
  unfold readInit
  rw [if_neg h1, if_neg h2, if_neg h3]

theorem readBody_inline {s : Slice} (h1 : ¬(!s.haveBits 1) = true) (h2 : (!(s.readBits 1)[0]!) = true) :
    readBody s = some (s.advanceBits 1) := by
  unfold readBody
  rw [if_neg h1, if_pos h2]

theorem readBody_ref {s : Slice} (h1 : ¬(!s.haveBits 1) = true) (h2 : ¬(!(s.readBits 1)[0]!) = true)
    (h3 : ¬((s.advanceBits 1).bitsRemaining != 0 || (s.advanceBits 1).refsRemaining != 1) = true) :
    readBody s = some (Slice.ofCell (s.advanceBits 1).cell.refs[(s.advanceBits 1).refPos]!) := by
  unfold readBody; dsimp only
  rw [if_neg h1, if_neg h2, if_neg h3]

theorem readInMsg_of {msg : Cell} {ext : Bool} {info : IntMsgInfo} {rest s body : Slice} {init : Option Cell}
    (h1 : readHeader msg = some (ext, info, rest)) (h2 : readInit rest = some (init, s))
    (h3 : readBody s = some body) :
    readInMsg msg = some { external := ext, info, init, body, rest } := by
  simp [readInMsg, h1, h2, h3]

/-! ### The amounts of the message -/

theorem importFee_int (cfg : Config) (a : Account) (info : IntMsgInfo) (init : Option Cell) (body rest : Slice) :
    InMsg.importFee ⟨false, info, init, body, rest⟩ cfg a = 0 := rfl

theorem importFee_ext {cfg : Config} {a : Account} {p : MsgPrices} {rest : Slice} {c b d : Nat}
    (hp : cfg.msgPrices (a.workchain == -1) = some p) (hs : sliceStorage rest = (c, b, d)) (info : IntMsgInfo)
    (init : Option Cell) (body : Slice) :
    InMsg.importFee ⟨true, info, init, body, rest⟩ cfg a =
      if a.isSpecial = true then 0 else p.fwdFees (c - 1) (b - rest.bitsRemaining) := by
  simp [InMsg.importFee, hp, hs]

/-- The message to the blackhole address. -/
theorem credit_burnt {cfg : Config} {a : Account} (h : (a.isMasterchain && cfg.blackholeAddr == some a.addr) = true)
    (m : InMsg) : 0 = m.credit cfg a := by simp [InMsg.credit, h]

theorem credit_new {cfg : Config} {a : Account} {b gv : Nat} (hb : b = 0) (hgv : gv = cfg.globalVersion)
    (h : ¬(a.isMasterchain && cfg.blackholeAddr == some a.addr) = true) (h12 : 12 ≤ gv) (info : IntMsgInfo)
    (init : Option Cell) (body rest : Slice) :
    b + info.value.grams = InMsg.credit ⟨false, info, init, body, rest⟩ cfg a := by
  subst hb hgv
  simp only [InMsg.credit, Bool.false_or, if_neg h, if_neg (Nat.not_lt.mpr h12)]; omega

theorem credit_old {cfg : Config} {a : Account} {b gv : Nat} (hb : b = 0) (hgv : gv = cfg.globalVersion)
    (h : ¬(a.isMasterchain && cfg.blackholeAddr == some a.addr) = true) (h12 : ¬12 ≤ gv) (info : IntMsgInfo)
    (init : Option Cell) (body rest : Slice) :
    b + info.extraFlags + info.value.grams = InMsg.credit ⟨false, info, init, body, rest⟩ cfg a := by
  subst hb hgv
  simp only [InMsg.credit, Bool.false_or, if_neg h, if_pos (Nat.not_le.mp h12)]; omega

theorem ltAfter_ge {s c : Nat} (h : s ≤ c) :
    (c + 1) % 2 ^ 64 = if (!false && decide (s ≤ c)) = true then (c + 1) % 2 ^ 64 else s := by simp [h]

theorem ltAfter_lt {s c : Nat} (h : ¬s ≤ c) :
    s = if (!false && decide (s ≤ c)) = true then (c + 1) % 2 ^ 64 else s := by simp [h]

set_option maxHeartbeats 4000000 in
/-- **The message unpacked.** -/
theorem unpackInputMsg_funds (t₀ : Tx) (sl : SizeLimits) (fwd : MsgPrices) (h0 : t₀.inMsgExtern = false)
    (h1 : t₀.bounceEnabled = false) (h2 : t₀.msgBalanceRemaining = 0) (h3 : t₀.msgExtra = none)
    (hgv : t₀.gv = t₀.cfg.globalVersion) (hfwd : t₀.cfg.msgPrices (t₀.account.workchain == -1) = some fwd) :
    OKo (OKe fun u => ∃ m, readInMsg t₀.inMsg = some m ∧ KeepsRest t₀ u ∧ u.balanceExtra = t₀.balanceExtra ∧
        u.duePayment = t₀.duePayment ∧ u.storagePhase = t₀.storagePhase ∧ u.accStatus = t₀.accStatus ∧
        u.outMsgs = t₀.outMsgs ∧
        u.inMsgExtern = m.external ∧ u.inMsgInfo = m.info ∧ u.inMsgState = m.init ∧ u.inMsgBody = m.body ∧
        u.bounceEnabled = m.info.bounce ∧ u.msgExtra = (if m.external then none else m.info.value.extra) ∧
        u.balance = t₀.balance - m.importFee t₀.cfg t₀.account ∧ u.msgBalanceRemaining = m.credit t₀.cfg t₀.account ∧
        u.startLt = (if !m.external && t₀.startLt ≤ m.info.createdLt then (m.info.createdLt + 1) % 2 ^ 64
          else t₀.startLt))
      (t₀.unpackInputMsg sl fwd) := by
  unfold Tx.unpackInputMsg
  tx_vcg
  all_goals
    -- the parts of the message first: they are the witness
    apply Exists.intro
    apply And.intro
    apply readInMsg_of
    · first
      | (apply readHeader_int <;> assumption)
      | (apply readHeader_ext <;> assumption)
    · first
      | (apply readInit_inline <;> assumption)
      | (apply readInit_ref <;> assumption)
      | (apply readInit_none <;> assumption)
    · first
      | (apply readBody_inline <;> assumption)
      | (apply readBody_ref <;> assumption)
    · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | rfl
        | exact h0
        | exact h1
        | exact h3
        | exact credit_burnt (by assumption) _
        | exact credit_new h2 hgv (by assumption) (by assumption) _ _ _ _
        | exact credit_old h2 hgv (by assumption) (by assumption) _ _ _ _
        | exact ltAfter_ge (by assumption)
        | exact ltAfter_lt (by assumption)
        | exact congrArg (t₀.balance - ·) (importFee_ext hfwd (by assumption) _ _ _).symm

/-- **The storage phase**: it takes what is due, at most the balance, and lowers the message's value to the balance
if asked to. -/
theorem storagePhaseRun_funds (t₀ : Tx) (pr : Array StoragePrices) (gas : GasPrices) (adj : Bool)
    (hpr : pr = t₀.cfg.storagePrices.getD #[]) (hgv : t₀.gv = t₀.cfg.globalVersion)
    (hdue : t₀.duePayment = t₀.account.duePayment) :
    OKo (fun u => KeepsRest t₀ u ∧ u.balanceExtra = t₀.balanceExtra ∧ u.outMsgs = t₀.outMsgs ∧
        u.inMsgExtern = t₀.inMsgExtern ∧ u.inMsgInfo = t₀.inMsgInfo ∧ u.inMsgState = t₀.inMsgState ∧
        u.inMsgBody = t₀.inMsgBody ∧ u.bounceEnabled = t₀.bounceEnabled ∧ u.msgExtra = t₀.msgExtra ∧
        u.startLt = t₀.startLt ∧
        u.balance = t₀.balance - min (storageDue t₀.cfg t₀.account t₀.now) t₀.balance ∧
        (u.storagePhase.map (·.feesCollected)).getD 0 = min (storageDue t₀.cfg t₀.account t₀.now) t₀.balance ∧
        u.duePayment = debtAfter t₀.cfg t₀.account (storageDue t₀.cfg t₀.account t₀.now) t₀.balance ∧
        u.msgBalanceRemaining = (if adj then min t₀.msgBalanceRemaining u.balance else t₀.msgBalanceRemaining))
      (t₀.storagePhaseRun pr gas adj) := by
  unfold Tx.storagePhaseRun
  have hd : storageFees t₀.now t₀.account.lastPaid t₀.account.isSpecial t₀.account.isMasterchain
      t₀.account.storageUsed pr + t₀.duePayment = storageDue t₀.cfg t₀.account t₀.now := by
    rw [hpr, hdue]; rfl
  rw [hd]
  generalize storageDue t₀.cfg t₀.account t₀.now = due
  tx_vcg
  all_goals
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  all_goals
    tx_subst_records
    try dsimp only at *
  all_goals first
    | omega
    | (split <;> omega)
    | grind [debtAfter]

/-- **The credit phase.** -/
theorem creditPhaseRun_funds (t₀ : Tx) :
    OKe (OKo fun u => KeepsRest t₀ u ∧ u.outMsgs = t₀.outMsgs ∧ u.inMsgExtern = t₀.inMsgExtern ∧
        u.inMsgInfo = t₀.inMsgInfo ∧ u.inMsgState = t₀.inMsgState ∧ u.inMsgBody = t₀.inMsgBody ∧
        u.bounceEnabled = t₀.bounceEnabled ∧ u.msgExtra = t₀.msgExtra ∧ u.startLt = t₀.startLt ∧
        u.duePayment = t₀.duePayment ∧ u.storagePhase = t₀.storagePhase ∧ u.accStatus = t₀.accStatus ∧
        u.msgBalanceRemaining = t₀.msgBalanceRemaining ∧ u.balance = t₀.balance + t₀.msgBalanceRemaining ∧
        extraAdd t₀.balanceExtra t₀.msgExtra = .ok (some u.balanceExtra)) t₀.creditPhaseRun := by
  unfold Tx.creditPhaseRun
  tx_vcg
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, by assumption⟩

/-! ## The compute phase -/

/-- What the environment takes of the transaction but the balance, the address and the code, and the balance, before the
gas is paid. -/
@[reducible] def CpKeeps (t u : Tx) : Prop :=
  u.cfg = t.cfg ∧ u.gv = t.gv ∧ u.kind = t.kind ∧ u.now = t.now ∧ u.inMsg = t.inMsg ∧ u.account = t.account ∧
    u.balanceExtra = t.balanceExtra ∧ u.outMsgs = t.outMsgs ∧ u.inMsgExtern = t.inMsgExtern ∧
    u.inMsgInfo = t.inMsgInfo ∧ u.inMsgState = t.inMsgState ∧ u.inMsgBody = t.inMsgBody ∧ u.msgExtra = t.msgExtra ∧
    u.startLt = t.startLt ∧ u.duePayment = t.duePayment ∧ u.storagePhase = t.storagePhase ∧
    u.msgBalanceRemaining = t.msgBalanceRemaining

theorem payGas_env (t : Tx) (gas : GasPrices) (cp : ComputePhase) :
    OKe (fun r : Tx × ComputePhase => CpKeeps t r.1 ∧ r.1.myAddr = t.myAddr ∧ r.1.myAddrExact = t.myAddrExact ∧
        r.2.success = cp.success ∧
        (cp.gasFees = 0 → r.1.balance + r.2.gasFees = t.balance)) (t.payGas gas cp) := by
  unfold Tx.payGas
  tx_vcg
  all_goals
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, fun _ => ?_⟩
  all_goals (try dsimp only); omega

/-- The address the contract sees after the compute phase of `t` deployed the account or not, before version 10. -/
def addrOld (t : Tx) : Cell :=
  match t.accStatus with
  | .uninit => deployAddr { t.account with myAddrExact := t.myAddrExact } t.inMsgState
  | _ => t.myAddr

/-- Before the limits of gas are set. -/
@[reducible] def CpInvE0 (t₀ u : Tx) : Prop :=
  CpKeeps t₀ u ∧ u.balance = t₀.balance ∧ u.computePhase.success = false ∧ u.myAddr = t₀.myAddr ∧
    u.myAddrExact = t₀.myAddrExact ∧ u.accStatus = t₀.accStatus

/-- After the check of the suspended addresses, before the state of the message is taken. -/
@[reducible] def CpInvEs (t₀ u : Tx) : Prop :=
  CpInvE0 t₀ u ∧ u.computePhase.gasFees = 0 ∧
    (t₀.accStatus = .uninit ∨ t₀.accStatus = .frozen ∨ t₀.accStatus = .active)

/-- The state of the message taken, its address not checked yet. -/
@[reducible] def CpInvEu (t₀ u : Tx) : Prop :=
  CpInvEs t₀ u ∧ u.newFixedPrefixLength =
    ((t₀.inMsgState.bind (Reader.runExact Account.Reader.stateInit)).bind (·.fixedPrefixLength)).getD 0

/-- Once the state of the message is taken and checked. -/
@[reducible] def CpInvE1 (t₀ u : Tx) : Prop :=
  CpKeeps t₀ u ∧ u.balance = t₀.balance ∧ u.computePhase.success = false ∧ u.computePhase.gasFees = 0 ∧
    (¬10 ≤ t₀.gv → u.myAddr = addrOld t₀) ∧ u.myAddrExact = t₀.myAddrExact ∧
    (t₀.accStatus = .uninit ∨ t₀.accStatus = .frozen ∨ t₀.accStatus = .active)

/-- Once the address is that of version 10. -/
@[reducible] def CpInvE2 (t₀ u : Tx) : Prop :=
  CpKeeps t₀ u ∧ u.balance = t₀.balance ∧ u.computePhase.success = false ∧ u.computePhase.gasFees = 0 ∧
    u.myAddr = (if 10 ≤ t₀.gv then t₀.myAddrExact else addrOld t₀) ∧ u.myAddrExact = t₀.myAddrExact ∧
    (t₀.accStatus = .uninit ∨ t₀.accStatus = .frozen ∨ t₀.accStatus = .active)

theorem unpackMsgState_env (t : Tx) (sl : SizeLimits) (libOnly : Bool) :
    OKp (fun r : Tx × Bool => CpKeeps t r.1 ∧ r.1.balance = t.balance ∧ r.1.computePhase = t.computePhase ∧
        r.1.myAddr = t.myAddr ∧ r.1.myAddrExact = t.myAddrExact ∧ r.1.accStatus = t.accStatus ∧
        (libOnly = false → r.2 = true → r.1.newFixedPrefixLength =
          ((t.inMsgState.bind (Reader.runExact Account.Reader.stateInit)).bind (·.fixedPrefixLength)).getD 0))
      (t.unpackMsgState sl libOnly) := by
  unfold Tx.unpackMsgState
  tx_vcg
  all_goals
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
      rfl, rfl, ?_⟩
  all_goals intro h1 h2
  all_goals first
    | (cases h2; done)
    | (rw [show t.inMsgState.bind (Reader.runExact Account.Reader.stateInit) = some _ by with_reducible assumption]; rfl)
    | (subst h1; contradiction)

theorem checkInMsgStateHash_env (t : Tx) :
    OKo (fun u => CpKeeps t u ∧ u.balance = t.balance ∧ u.computePhase = t.computePhase ∧
        u.myAddrExact = t.myAddrExact ∧ u.accStatus = t.accStatus ∧
        (¬10 ≤ t.gv → t.newFixedPrefixLength =
          ((t.inMsgState.bind (Reader.runExact Account.Reader.stateInit)).bind (·.fixedPrefixLength)).getD 0 →
          u.myAddr = deployAddr { t.account with myAddrExact := t.myAddrExact } t.inMsgState)) t.checkInMsgStateHash := by
  unfold Tx.checkInMsgStateHash
  tx_vcg
  all_goals
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
      rfl, ?_⟩
  all_goals intro h1 h2
  · contradiction
  · rename_i h; simp only [deployAddr, ← h2]; rw [if_pos (by assumption)]
  · simp only [deployAddr, ← h2]; rw [if_neg (by assumption), show t.inMsgState = some _ by with_reducible assumption]
    rfl

/-- The goals of `computePhaseRun_funds` left at a join point, its body and calls under one invariant. -/
local macro "cp_env " inv:term : tactic => `(tactic| (
  tx_vcg_inv [$inv]
  all_goals try trivial
  all_goals tx_specs [payGas_env, checkInMsgStateHash_env, unpackMsgState_env]
  all_goals (
    tx_prep [Tx.cfg, Tx.gv, Tx.kind, Tx.now, Tx.inMsg, Tx.account, Tx.balanceExtra, Tx.outMsgs, Tx.inMsgExtern,
      Tx.inMsgInfo, Tx.inMsgState, Tx.inMsgBody, Tx.msgExtra, Tx.startLt, Tx.duePayment, Tx.storagePhase,
      Tx.msgBalanceRemaining, Tx.balance, Tx.myAddr, Tx.myAddrExact, Tx.accStatus, Tx.computePhase,
      Tx.newFixedPrefixLength, ComputePhase.success, ComputePhase.gasFees]
      [CpInvE0, CpInvEs, CpInvEu, CpInvE1, CpInvE2, CpKeeps, Tx.vmBalance, addrOld]
    (try dsimp only at *)
    (try simp only [beq_iff_eq, bne_iff_ne, bne_eq_false_iff_eq, Bool.not_eq_true, ne_eq, Decidable.not_not,
      Classical.not_not] at *)
    grind)))

set_option maxHeartbeats 4000000 in
/-- **The compute phase** leaves what the environment takes of the transaction; a successful one ran with its balance,
and the address of the account is that of `addrOld` or, from version 10, the one without anycast. -/
theorem computePhaseRun_funds (t₀ : Tx) (gas : GasPrices) (sl : SizeLimits) (seed : BitString)
    (h : t₀.computePhase.success = false) :
    OKe (OKo fun u => CpKeeps t₀ u ∧ (u.computePhase.success = true → u.vmBalance = t₀.balance ∧
        u.myAddr = (if 10 ≤ t₀.gv then t₀.myAddrExact else addrOld t₀) ∧ u.myAddrExact = t₀.myAddrExact ∧
        (t₀.accStatus = .uninit ∨ t₀.accStatus = .frozen ∨ t₀.accStatus = .active)))
      (t₀.computePhaseRun gas sl seed) := by
  unfold Tx.computePhaseRun
  tx_vcg keep_jps
  tx_jp_spec [CpInvE0 t₀]
  all_goals first
    | (tx_jp_spec [CpInvE1 t₀]
       -- the run, once the state and the address of the account are what they are
       · tx_jp_spec [CpInvE1 t₀]
         all_goals first
           | cp_env (CpInvE2 t₀)
           | cp_env (CpInvE1 t₀)
       -- the account takes the state of the message, or not
       all_goals first
         | (tx_jp_spec [CpInvEs t₀]
            all_goals first
              | (tx_jp_spec [CpInvEu t₀]
                 all_goals first
                   | (tx_jp_spec [CpInvEu t₀]; all_goals cp_env (CpInvE1 t₀))
                   | cp_env (CpInvE1 t₀))
              | cp_env (CpInvE1 t₀))
         | cp_env (CpInvE1 t₀))
    | cp_env (CpInvE1 t₀)

/-! ## The environment -/

theorem readInMsg_external {msg : Cell} {m : InMsg} (h : readInMsg msg = some m) :
    ((Slice.ofCell msg).haveBits 1 && ((Slice.ofCell msg).readBits 1)[0]!) = m.external := by
  simp only [readInMsg, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨ext, info, rest⟩, h1, ⟨init, s⟩, _, body, _, he⟩ := h
  cases he
  unfold readHeader at h1
  dsimp only at h1 ⊢
  split at h1
  · cases h1
  rename_i h0
  have h0' : (Slice.ofCell msg).haveBits 1 = true := by simpa using h0
  rw [h0', Bool.true_and]
  split at h1
  · rename_i hb
    cases hi : Reader.intMsgInfo (Slice.ofCell msg) with
    | none => rw [hi] at h1; cases h1
    | some p => rw [hi] at h1; cases h1; simpa using hb
  · rename_i hb
    cases hi : Reader.extInMsgInfo (Slice.ofCell msg) with
    | none => rw [hi] at h1; cases h1
    | some p => rw [hi] at h1; cases h1; simpa using hb

theorem unpackAddress_wc (a : Account) (pfx? : Option BitString) (wc : Int) (addrOrig : BitString) :
    OKo (fun u : Account => u.workchain = a.workchain) (Account.unpackAddress a pfx? wc addrOrig) := by
  unfold Account.unpackAddress Account.withMyAddr
  tx_vcg
  all_goals rfl

set_option maxHeartbeats 2000000 in
/-- The account read at `(wc, addr)` is of the workchain `wc`. -/
theorem unpack_wc (sa : Cell) (wc : Int) (addr : BitString) (sp : Bool) :
    OKo (fun a : Account => a.workchain = wc) (Account.unpack sa wc addr sp) := by
  unfold Account.unpack
  tx_vcg
  · rfl
  all_goals
    have hA := OKo_of (unpackAddress_wc base _ _ _) ‹_›
    exact hA

theorem load_wc (sa : Cell) (wc : Int) (addr : BitString) (sp : Bool) :
    OKo (fun a : Account => a.workchain = wc) (Account.load sa wc addr sp) := by
  unfold Account.load
  tx_vcg
  all_goals first
    | rfl
    | exact unpack_wc _ _ _ _
    | exact OKo_of (unpack_wc _ _ _ _) ‹_›

/-- The storage and credit phases of a message: the amounts of `Env.ofMsg`. -/
theorem StorageCreditRun.funds {external : Bool} {gas : GasPrices} {pr : Array StoragePrices} {t u : Tx}
    (h : StorageCreditRun external pr gas t u) (hpr : pr = t.cfg.storagePrices.getD #[])
    (hgv : t.gv = t.cfg.globalVersion) (hdue : t.duePayment = t.account.duePayment)
    (hx : external = true → t.msgBalanceRemaining = 0 ∧ t.msgExtra = none) :
    let due := storageDue t.cfg t.account t.now
    let at_ := if t.bounceEnabled then t.balance else t.balance + t.msgBalanceRemaining
    let fees := min due at_
    let balance := if t.bounceEnabled then at_ - fees + t.msgBalanceRemaining else at_ - fees
    KeepsRest t u ∧ u.outMsgs = t.outMsgs ∧ u.inMsgExtern = t.inMsgExtern ∧ u.inMsgInfo = t.inMsgInfo ∧
      u.inMsgState = t.inMsgState ∧ u.inMsgBody = t.inMsgBody ∧ u.msgExtra = t.msgExtra ∧ u.startLt = t.startLt ∧
      u.balance = balance ∧ (u.storagePhase.map (·.feesCollected)).getD 0 = fees ∧
      u.duePayment = debtAfter t.cfg t.account due at_ ∧
      u.msgBalanceRemaining = (if t.bounceEnabled then t.msgBalanceRemaining else min t.msgBalanceRemaining balance) ∧
      u.balanceExtra = (match extraAdd t.balanceExtra t.msgExtra with | .ok (some e) => e | _ => t.balanceExtra) := by
  intro due at_ fees balance
  have hnone : external = true → (match extraAdd t.balanceExtra t.msgExtra with
      | .ok (some e) => e | _ => t.balanceExtra) = t.balanceExtra := by
    intro h; rw [(hx h).2]; cases t.balanceExtra <;> rfl
  rcases h with ⟨hb, ts, hs, hc⟩ | ⟨hb, tc, hc, hs⟩
  · have hS := OKo_of (storagePhaseRun_funds t pr gas false hpr hgv hdue) hs
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := hS
    rcases hc with ⟨hx', rfl⟩ | ⟨hx', hc⟩
    · have ⟨h0, _⟩ := hx hx'
      refine ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, b2, b3, b4, b5, b6, b8, b9, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp_all [due, at_, fees, balance]
    · have hC := OKo_of (OKe_of (creditPhaseRun_funds ts) hc) rfl
      obtain ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14⟩ := hC
      refine ⟨⟨c1.trans a1, c2.trans a2, c3.trans a3, c4.trans a4, c5.trans a5, c6.trans a6, c7.trans a7, c8.trans a8,
        c9.trans a9⟩, d1.trans b2, d2.trans b3, d3.trans b4, d4.trans b5, d5.trans b6, d7.trans b8, d8.trans b9,
        ?_, ?_, ?_, ?_, ?_⟩
      · simp [d13, b10, b13, hb, due, at_, fees, balance]
      · rw [d10, b11]; simp [hb, due, at_, fees]
      · rw [d9, b12]; simp [hb, due, at_]
      · rw [d12, b13]; simp [hb]
      · rw [b1, b8] at d14; rw [d14]
  · rcases hc with ⟨hx', rfl⟩ | ⟨hx', hc⟩
    · have hS := OKo_of (storagePhaseRun_funds tc pr gas _ hpr hgv hdue) hs
      obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := hS
      have ⟨h0, _⟩ := hx hx'
      refine ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, b2, b3, b4, b5, b6, b8, b9, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp_all [due, at_, fees, balance]
    · have hC := OKo_of (OKe_of (creditPhaseRun_funds t) hc) rfl
      obtain ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14⟩ := hC
      have hS := OKo_of (storagePhaseRun_funds tc pr gas _ (by rw [c1]; exact hpr) (by rw [c1, c2]; exact hgv)
        (by rw [c6, d9]; exact hdue)) hs
      obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := hS
      refine ⟨⟨a1.trans c1, a2.trans c2, a3.trans c3, a4.trans c4, a5.trans c5, a6.trans c6, a7.trans c7, a8.trans c8,
        a9.trans c9⟩, b2.trans d1, b3.trans d2, b4.trans d3, b5.trans d4, b6.trans d5, b8.trans d7, b9.trans d8,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [b10, c1, c4, c6, d13]; simp [hb, due, at_, fees, balance]
      · rw [b11, c1, c4, c6, d13]; simp [hb, due, at_, fees]
      · rw [b12, c1, c4, c6, d13]; simp [hb, due, at_]
      · rw [b13, b10, c1, c4, c6, d13, d12]; simp [hb, hx', due, at_, fees, balance]
      · rw [b1, d14]

/-- The address after the compute phase from the status of the account read. -/
theorem addrOld_eq {t : Tx} {a : Account} {lt : Nat} (h1 : t.account = { a with blockLt := lt })
    (h2 : t.myAddr = a.myAddr) (h3 : t.myAddrExact = a.myAddrExact)
    (hs : t.accStatus = (if a.status == .nonexist then .uninit else a.status) ∨ (a.status = .active ∧ t.accStatus = .frozen)) :
    addrOld t = (match a.status with | .uninit | .nonexist => deployAddr a t.inMsgState | _ => a.myAddr) := by
  unfold addrOld
  rw [h1, h2, h3]
  rcases hs with hs | ⟨ha, hs⟩
  · cases ha : a.status <;> rw [ha] at hs <;> simp at hs <;> rw [hs]
    all_goals rfl
  · rw [ha, hs]

/-- **A successful compute phase of a message ran in the environment of the message** (`Env.ofMsg`). -/
theorem msg_env {cfg : Config} {sa inMsg : Cell} {now lt : Nat} {seed : BitString} {libs : Option Cell}
    {addrBits addr : BitString} {wc : Int} {t0 t1 t2 t3 : Tx} {pr : Array StoragePrices} {sl : SizeLimits} {gas : GasPrices}
    {fwd : MsgPrices} (hstd : stdAddressOf addrBits = some (wc, addr))
    (hnew : newTx cfg sa inMsg .ord wc addr addrBits lt now libs = .ok (t0, pr, sl, gas, fwd))
    (hin : t0.unpackInputMsg sl fwd = some (.ok t1))
    (hsc : StorageCreditRun ((Slice.ofCell inMsg).haveBits 1 && ((Slice.ofCell inMsg).readBits 1)[0]!) pr gas t1 t2)
    (hcp : t2.computePhaseRun gas sl seed = .ok (some t3)) :
    ∃ a m, accountOf cfg sa addrBits = some a ∧ readInMsg inMsg = some m ∧ t3.outMsgs = #[] ∧
      (t3.computePhase.success = true → t3.env = Env.ofMsg cfg a inMsg m now lt) := by
  obtain ⟨a, ha, hpr, hfwd, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20,
    n21, n22, n23, n24⟩ := OKe_of (newTx_funds cfg sa inMsg .ord wc addr addrBits lt now libs) hnew
  dsimp only at hpr hfwd n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24
  have hwc := OKo_of (load_wc sa wc addr _) ha
  obtain ⟨m, hm, ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14⟩ :=
    OKe_of (OKo_of (unpackInputMsg_funds t0 sl fwd n19 n20 n12 n13 (by rw [n2, n1])
      (by rw [n1, n6]; exact hwc ▸ hfwd)) hin) rfl
  rw [n5] at hm
  have hx := readInMsg_external hm
  obtain ⟨⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩ :=
    hsc.funds (by rw [k1, n1]; exact hpr) (by rw [k1, k2, n2, n1]) (by rw [l2, k6, n14, n6]) (by
      intro h
      rw [hx] at h
      rw [l13, l11]
      simp [InMsg.credit, h])
  have hst := (StorageCredit.spec hsc.storageCredit.choose_spec).2.2.2.2.2
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17⟩, hsucc⟩ :=
    OKo_of (OKe_of (computePhaseRun_funds t2 gas sl seed (by rw [p9, k9, n22])) hcp) rfl
  refine ⟨a, m, ?_, hm, by rw [r8, q1, l5, n23], fun hs => ?_⟩
  · unfold accountOf; rw [hstd]; exact ha
  obtain ⟨hb, haddr, hexact, hact⟩ := hsucc hs
  have hst' : t2.accStatus = (if a.status == .nonexist then .uninit else a.status) ∨
      (a.status = .active ∧ t2.accStatus = .frozen) := by
    rcases hst with ⟨h, _⟩ | ⟨h1, h2, _⟩ | ⟨h, _⟩
    · exact Or.inl (by rw [h, l4, n7])
    · rw [l4, n7] at h1
      refine Or.inr ⟨?_, h2⟩
      split at h1
      · cases h1
      · exact h1
    · rw [h] at hact
      rcases hact with h | h | h <;> cases h
  have hmy : t3.myAddr = myAddrOf cfg a m.init := by
    rw [haddr, p2, k2, n2, p8, k8, n9]
    unfold myAddrOf
    split
    · rfl
    · rw [addrOld_eq (a := a) (by rw [p6, k6, n6]) (by rw [p7, k7, n8]) (by rw [p8, k8, n9]) hst', q4, l8]
      rfl
  have c1 : t3.cfg = cfg := by rw [r1, p1, k1, n1]
  have c2 : t1.account = _ := k6.trans n6
  rw [p6] at r6
  rw [c2] at r6 q8 q9 q10 q11
  rw [k1, n1, k4, n4] at q8 q9 q10 q11
  rw [l10, l12, l13, n1, n10, n6] at q8 q9 q10 q11
  simp only [Tx.env, Env.ofMsg, Env.mk.injEq]
  refine ⟨?_, by rw [r5, p5, k5, n5], by rw [r10, q3, l7], by rw [r11, q4, l8], by rw [r12, q5, l9], ?_,
    by rw [r13, q6, l11], ?_, ?_, by rw [r4, p4, k4, n4], by rw [r6], ?_, by rw [r6], hmy, ?_, by rw [c1], by rw [c1], ?_, ?_,
    by rw [r2, p2, k2, n2]⟩
  · rw [r3, p3, k3, n3, r9, q2, l6]
  · rw [r17, q11]; rfl
  · rw [hb, q8]; rfl
  · rw [r7, q12, l1, l11, n11]; rfl
  · rw [r14, q7, l14, n15]
  · rw [hexact, p8, k8, n9]
  · rw [r16, q9]; rfl
  · rw [r15, q10]; rfl

/-- **A successful compute phase of a tick or tock transaction ran in its environment** (`Env.ofTickTock`). -/
theorem tickTock_env {cfg : Config} {sa : Cell} {isTock : Bool} {now lt : Nat} {seed : BitString} {libs : Option Cell}
    {addrBits addr : BitString} {wc : Int} {t0 t2 t3 : Tx} {pr : Array StoragePrices} {sl : SizeLimits} {gas : GasPrices}
    {fwd : MsgPrices} (hstd : stdAddressOf addrBits = some (wc, addr))
    (hnew : newTx cfg sa Cell.empty (if isTock then .tock else .tick) wc addr addrBits lt now libs =
      .ok (t0, pr, sl, gas, fwd))
    (hsp : t0.storagePhaseRun pr gas false = some t2) (hcp : t2.computePhaseRun gas sl seed = .ok (some t3)) :
    ∃ a, accountOf cfg sa addrBits = some a ∧ t3.outMsgs = #[] ∧
      (t3.computePhase.success = true → t3.env = Env.ofTickTock cfg a addrBits isTock now lt) := by
  obtain ⟨a, ha, hpr, hfwd, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20,
    n21, n22, n23, n24⟩ :=
    OKe_of (newTx_funds cfg sa Cell.empty (if isTock then .tock else .tick) wc addr addrBits lt now libs) hnew
  dsimp only at hpr hfwd n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24
  have hwc := OKo_of (load_wc sa wc addr _) ha
  obtain ⟨⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13⟩ :=
    OKo_of (storagePhaseRun_funds t0 pr gas false (by rw [n1]; exact hpr) (by rw [n2, n1]) (by rw [n14, n6])) hsp
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17⟩, hsucc⟩ :=
    OKo_of (OKe_of (computePhaseRun_funds t2 gas sl seed (by rw [p9, n22])) hcp) rfl
  refine ⟨a, ?_, by rw [r8, q2, n23], fun hs => ?_⟩
  · unfold accountOf; rw [hstd]; exact ha
  obtain ⟨hb, haddr, hexact, hact⟩ := hsucc hs
  have hst := (OKo_of (storagePhaseRun_spec t0 pr gas false) hsp).2.2.2.2.2.2
  have hst' : t2.accStatus = (if a.status == .nonexist then .uninit else a.status) ∨
      (a.status = .active ∧ t2.accStatus = .frozen) := by
    rcases hst with ⟨h, _⟩ | ⟨h1, h2, _⟩ | ⟨h, _⟩
    · exact Or.inl (by rw [h, n7])
    · rw [n7] at h1
      refine Or.inr ⟨?_, h2⟩
      split at h1
      · cases h1
      · exact h1
    · rw [h] at hact
      rcases hact with h | h | h <;> cases h
  have hmy : t3.myAddr = myAddrOf cfg a none := by
    rw [haddr, p2, n2, p8, n9]
    unfold myAddrOf
    split
    · rfl
    · rw [addrOld_eq (a := a) (by rw [p6, n6]) (by rw [p7, n8]) (by rw [p8, n9]) hst', q5, n18]
      rfl
  have c1 : t3.cfg = cfg := by rw [r1, p1, n1]
  rw [p6, n6] at r6
  rw [n1, n4, n6, n10] at q10 q11 q12
  simp only [Tx.env, Env.ofTickTock, Env.mk.injEq]
  refine ⟨?_, by rw [r5, p5, n5], by rw [r10, q4, n16], by rw [r11, q5, n18], by rw [r12, q6, n17], ?_,
    by rw [r13, q8, n13], ?_, ?_, by rw [r4, p4, n4], by rw [r6], ?_, by rw [r6], hmy, ?_, by rw [c1], by rw [c1], ?_, ?_,
    by rw [r2, p2, n2]⟩
  · rw [r3, p3, n3]; cases isTock <;> rfl
  · rw [r17, q13]; simp [n12]
  · rw [hb, q10]; rfl
  · rw [r7, q1, n11]
  · rw [r14, q9, n15]
  · rw [hexact, p8, n9]
  · rw [r16, q11]; rfl
  · rw [r15, q12]; rfl

/-! ## From the inputs -/

theorem msgEnv_eq {configRoot sa inMsg : Cell} {now lt : Nat} {prevBlocks : Value} {cfg : Config} {addrBits : BitString}
    {a : Account} {m : InMsg} (h1 : configOf configRoot prevBlocks = some cfg) (h2 : accountAddr sa inMsg = some addrBits)
    (h3 : accountOf cfg sa addrBits = some a) (h4 : readInMsg inMsg = some m) :
    msgEnv configRoot sa inMsg now lt prevBlocks = some (Env.ofMsg cfg a inMsg m now lt) := by
  simp [msgEnv, h1, h2, h3, h4]

theorem tickTockEnv_eq {configRoot sa : Cell} {isTock : Bool} {now lt : Nat} {prevBlocks : Value} {cfg : Config}
    {addrBits : BitString} {a : Account} (h1 : configOf configRoot prevBlocks = some cfg)
    (h2 : accountAddr sa Cell.empty = some addrBits) (h3 : accountOf cfg sa addrBits = some a) :
    tickTockEnv configRoot sa isTock now lt prevBlocks = some (Env.ofTickTock cfg a addrBits isTock now lt) := by
  simp [tickTockEnv, h1, h2, h3]

/-- The environment of a message is well formed. -/
theorem Env.ofMsg_wf (cfg : Config) (a : Account) {msg : Cell} {m : InMsg} (now lt : Nat) (hs : msg.special = false)
    (h : readInMsg msg = some m) : (Env.ofMsg cfg a msg m now lt).WF :=
  ⟨fun _ => ⟨hs, m, h, rfl, rfl, rfl, rfl⟩⟩

theorem Env.ofTickTock_wf (cfg : Config) (a : Account) (addrBits : BitString) (isTock : Bool) (now lt : Nat) :
    (Env.ofTickTock cfg a addrBits isTock now lt).WF :=
  ⟨fun h => by cases isTock <;> rcases h with h | h <;> cases h⟩

/-! ## The environment is well formed whatever the order of the phases

For `EmulateFinal`, which leaves the order open. -/

/-- What of the message the phases after its unpacking keep, and the messages sent. -/
@[reducible] def KeepsParts (t u : Tx) : Prop :=
  u.kind = t.kind ∧ u.inMsg = t.inMsg ∧ u.inMsgInfo = t.inMsgInfo ∧ u.inMsgState = t.inMsgState ∧
    u.inMsgBody = t.inMsgBody ∧ u.inMsgExtern = t.inMsgExtern ∧ u.outMsgs = t.outMsgs

theorem KeepsParts.trans {t u v : Tx} (h1 : KeepsParts t u) (h2 : KeepsParts u v) : KeepsParts t v := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7⟩

theorem storagePhaseRun_msg (t : Tx) (pr : Array StoragePrices) (gas : GasPrices) (adj : Bool) :
    OKo (KeepsParts t) (t.storagePhaseRun pr gas adj) := by
  unfold Tx.storagePhaseRun
  tx_vcg
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem creditPhaseRun_msg (t : Tx) : OKe (OKo (KeepsParts t)) t.creditPhaseRun := by
  unfold Tx.creditPhaseRun
  tx_vcg
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem StorageCredit.msg {pr : Array StoragePrices} {gas : GasPrices} {nc : Bool} {t u : Tx}
    (h : StorageCredit pr gas nc t u) : KeepsParts t u := by
  rcases h with ⟨ts, hs, h⟩ | ⟨tc, hs, h⟩
  · have e1 := OKo_of (storagePhaseRun_msg t pr gas false) hs
    rcases h with ⟨_, rfl⟩ | ⟨_, hc⟩
    · exact e1
    · exact e1.trans (OKo_of (OKe_of (creditPhaseRun_msg ts) hc) rfl)
  · have e2 := OKo_of (storagePhaseRun_msg tc pr gas nc) hs
    rcases h with ⟨_, rfl⟩ | ⟨_, hc⟩
    · exact e2
    · exact (OKo_of (OKe_of (creditPhaseRun_msg t) hc) rfl).trans e2

theorem CpKeeps.msg {t u : Tx} (h : CpKeeps t u) : KeepsParts t u := by
  obtain ⟨_, _, h3, _, h5, _, _, h8, h9, h10, h11, h12, _⟩ := h
  exact ⟨h3, h5, h10, h11, h12, h9, h8⟩

/-- The environment of the compute phase of a message is well formed, and nothing is sent before it. -/
theorem msg_env_wf {cfg : Config} {sa inMsg : Cell} {now lt : Nat} {seed : BitString} {libs : Option Cell}
    {addrBits addr : BitString} {wc : Int} {t0 t1 t2 t3 : Tx} {pr : Array StoragePrices} {sl : SizeLimits} {gas : GasPrices}
    {fwd : MsgPrices} {nc : Bool} (hnew : newTx cfg sa inMsg .ord wc addr addrBits lt now libs = .ok (t0, pr, sl, gas, fwd))
    (hin : t0.unpackInputMsg sl fwd = some (.ok t1)) (hsc : StorageCredit pr gas nc t1 t2)
    (hcp : t2.computePhaseRun gas sl seed = .ok (some t3)) (hs : t2.computePhase.success = false) :
    t3.env.WF ∧ t3.outMsgs = #[] := by
  obtain ⟨a, ha, _, hfwd, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20,
    n21, n22, n23, n24⟩ := OKe_of (newTx_funds cfg sa inMsg .ord wc addr addrBits lt now libs) hnew
  dsimp only at hfwd n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24
  have hwc := OKo_of (load_wc sa wc addr _) ha
  obtain ⟨m, hm, ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩, l1, l2, l3, l4, l5, l6, l7, l8, l9, _⟩ :=
    OKe_of (OKo_of (unpackInputMsg_funds t0 sl fwd n19 n20 n12 n13 (by rw [n2, n1])
      (by rw [n1, n6]; exact hwc ▸ hfwd)) hin) rfl
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ :=
    hsc.msg.trans (OKo_of (OKe_of (computePhaseRun_funds t2 gas sl seed hs) hcp) rfl).1.msg
  refine ⟨⟨fun _ => ⟨?_, m, ?_, ?_, ?_, ?_, ?_⟩⟩, by rw [g7, l5, n23]⟩
  · show t3.inMsg.special = false
    rw [g2, k5]; exact unpackInputMsg_ordinary hin
  · show readInMsg t3.inMsg = some m
    rw [g2, k5]; exact hm
  · simp only [Tx.env]
    rw [g1, k3, n3, g6, l6]
  · exact g3.trans l7
  · exact g4.trans l8
  · exact g5.trans l9

/-- The same for tick-tock. -/
theorem tickTock_env_wf {t : Tx} {isTock : Bool} (h : t.kind = if isTock then .tock else .tick) : t.env.WF := by
  refine ⟨fun hk => ?_⟩
  simp only [Tx.env, h] at hk
  cases isTock <;> rcases hk with hk | hk <;> cases hk

end TvmLean.Tx
