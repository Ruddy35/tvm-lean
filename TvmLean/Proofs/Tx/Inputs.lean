import TvmLean.Proofs.Tx.Env

/-!
# The environment of a contract, computed from the inputs of its transaction

`Tx.env` (TvmLean/Proofs/Tx/Env.lean) reads the environment of the compute phase off the state of the
transaction, a state of the model's own. Here it is a function of what the transaction is given:

* `Env.ofMsg cfg a msg m now lt`, `Env.ofTickTock cfg a isTock now lt`: the environment of the compute phase of the
  account `a` under the configuration `cfg`: what is of the message, and the amounts after the phases before the
  compute phase (the import fee of an external message, the storage fees, the credit), in the order they are run;
* `msgEnv`, `tickTockEnv`: the same from the very inputs of `emulate` and `emulateTickTock`, the cells of the
  configuration and of the shard account.

`EmulateRun`, `TickTockRun` are `EmulateFinal` and `TickTockFinal` (TvmLean/Proofs/Tx/Decompose.lean) with what these
leave out: the previous blocks given, the address, the order of the storage and credit phases. TvmLean/Proofs/Tx/
InputsProof.lean proves that a successful compute phase of either ran in that environment.
-/

namespace TvmLean.Tx

open TvmLean.Proofs.TxTac

/-! ## The amounts -/

/-- The import fee of an external message, paid by the account before anything else. -/
def InMsg.importFee (m : InMsg) (cfg : Config) (a : Account) : Nat :=
  if !m.external || a.isSpecial then 0 else
    match cfg.msgPrices (a.workchain == -1) with
    | some p =>
      let (cells, bits, _) := sliceStorage m.rest
      p.fwdFees (cells - 1) (bits - m.rest.bitsRemaining)
    | none => 0

/-- The grams an internal message brings: its value, before version 12 with the IHR fee; those sent to the
blackhole address of the masterchain are burnt. -/
def InMsg.credit (m : InMsg) (cfg : Config) (a : Account) : Nat :=
  if m.external || (a.isMasterchain && cfg.blackholeAddr == some a.addr) then 0
  else m.info.value.grams + (if cfg.globalVersion < 12 then m.info.extraFlags else 0)

/-- What the storage phase asks for: the fees since the last payment and the debt. -/
def storageDue (cfg : Config) (a : Account) (now : Nat) : Nat :=
  storageFees now a.lastPaid a.isSpecial a.isMasterchain a.storageUsed (cfg.storagePrices.getD #[]) + a.duePayment

/-- The debt after the storage phase asked for `due` from the balance `b`. -/
def debtAfter (cfg : Config) (a : Account) (due b : Nat) : Nat :=
  if due = 0 then a.duePayment
  else if due ≤ b then (if 7 ≤ cfg.globalVersion then 0 else a.duePayment)
  else if a.isSpecial then a.duePayment
  else if 4 ≤ cfg.globalVersion then due - b else a.duePayment

/-- The logical time of a transaction given `lt` (0: the block after the account's last transaction). -/
def givenLt (a : Account) (lt : Nat) : Nat :=
  if lt = 0 then (a.lastTransLt / 1000000 + 1) * 1000000 % 2 ^ 64 else lt

/-- The address of an account deployed by this transaction before version 10 (`check_in_msg_state_hash`): with the
fixed prefix of its `StateInit` as an anycast, if it has one. -/
def deployAddr (a : Account) (init : Option Cell) : Cell :=
  let d := ((init.bind (Reader.runExact Account.Reader.stateInit)).bind (·.fixedPrefixLength)).getD 0
  if d = 0 then a.myAddrExact
  else Account.mkAddr a.workchain (some (a.addr.extract 0 d))
    (((init.map fun c => bytesToBits c.hashBytes).getD #[]).extract 0 d ++ a.addr.extract d 256)

/-- The address of the account as the contract sees it (`my_addr`): from version 10 without anycast. -/
def myAddrOf (cfg : Config) (a : Account) (init : Option Cell) : Cell :=
  if 10 ≤ cfg.globalVersion then a.myAddrExact
  else match a.status with
    | .uninit | .nonexist => deployAddr a init
    | _ => a.myAddr

/-! ## The environments -/

/-- **The environment of the message `msg`**, its parts `m`, to the account `a` under the configuration `cfg` at the
time `now` and the logical time `lt`. -/
def Env.ofMsg (cfg : Config) (a : Account) (msg : Cell) (m : InMsg) (now lt : Nat) : Env :=
  let due := storageDue cfg a now
  let credit := m.credit cfg a
  let b := a.balance.grams - m.importFee cfg a
  -- a message that bounces is credited after the storage phase, another one before it
  let atStorage := if m.info.bounce then b else b + credit
  let fees := min due atStorage
  let balance := if m.info.bounce then atStorage - fees + credit else atStorage - fees
  let extra := if m.external then none else m.info.value.extra
  let startLt := Nat.max (givenLt a lt) a.lastTransEndLt
  { kind := if m.external then .external else .internal
    msg, info := m.info, init := m.init, body := m.body
    value := if m.info.bounce then credit else min credit balance
    valueExtra := extra
    balance
    balanceExtra := match extraAdd a.balance.extra extra with
      | .ok (some e) => e
      | _ => a.balance.extra
    now
    blockLt := givenLt a lt - givenLt a lt % 1000000
    lt := if !m.external && startLt ≤ m.info.createdLt then (m.info.createdLt + 1) % 2 ^ 64 else startLt
    addr := a.addr
    myAddr := myAddrOf cfg a m.init
    myAddrExact := a.myAddrExact
    configRoot := cfg.root
    prevBlocks := cfg.prevBlocks
    storageFees := fees
    duePayment := debtAfter cfg a due atStorage
    gv := cfg.globalVersion }

/-- **The environment of a tick or tock transaction** of the account `a`: no message. -/
def Env.ofTickTock (cfg : Config) (a : Account) (addrBits : BitString) (isTock : Bool) (now lt : Nat) : Env :=
  let due := storageDue cfg a now
  let fees := min due a.balance.grams
  { kind := if isTock then .tock else .tick
    msg := Cell.empty, info := { src := #[], dest := addrBits }, init := none, body := Slice.ofCell Cell.empty
    value := 0
    balance := a.balance.grams - fees
    balanceExtra := a.balance.extra
    now
    blockLt := givenLt a lt - givenLt a lt % 1000000
    lt := Nat.max (givenLt a lt) a.lastTransEndLt
    addr := a.addr
    myAddr := myAddrOf cfg a none
    myAddrExact := a.myAddrExact
    configRoot := cfg.root
    prevBlocks := cfg.prevBlocks
    storageFees := fees
    duePayment := debtAfter cfg a due a.balance.grams
    gv := cfg.globalVersion }

/-! ## From the inputs of the model -/

/-- The address of the account of the shard account `sa`: that of the account, or for `account_none` the
destination of the message (transaction-emulator, `emulate`). -/
def accountAddr (sa inMsg : Cell) : Option BitString := do
  let (acc, _, _) ← Reader.runExact (do return (← Reader.ref, ← Reader.bits 256, ← Reader.uint 64)) sa
  let accS := Slice.ofCell acc
  if accS.haveBits 1 && (accS.readBits 1)[0]! then
    (Reader.msgAddressInt (accS.advanceBits 1)).map (·.1)
  else
    let m := Slice.ofCell inMsg
    if !m.haveBits 1 then none
    else if !(m.readBits 1)[0]! then (Reader.intMsgInfo m).map (·.1.dest)
    else (Reader.extInMsgInfo m).map (·.1.2.1)

/-- The configuration `configRoot` with the previous blocks. -/
def configOf (configRoot : Cell) (prevBlocks : Value) : Option Config :=
  (Config.decode configRoot).map fun c => { c with prevBlocks }

/-- The account of the shard account `sa` at the address `addrBits`. -/
def accountOf (cfg : Config) (sa : Cell) (addrBits : BitString) : Option Account := do
  let (wc, addr) ← stdAddressOf addrBits
  Account.unpack sa wc addr (wc == -1 && cfg.isSpecialSmc addr)

/-- **The environment the contract of the shard account `sa` runs in when it gets the message `inMsg`** under the
configuration `configRoot`, at the time `now` and the logical time `lt`, with the previous blocks `prevBlocks`: the
inputs of `emulate`. -/
def msgEnv (configRoot sa inMsg : Cell) (now lt : Nat) (prevBlocks : Value) : Option Env := do
  let cfg ← configOf configRoot prevBlocks
  let a ← accountOf cfg sa (← accountAddr sa inMsg)
  let m ← readInMsg inMsg
  return Env.ofMsg cfg a inMsg m now lt

/-- **The environment of a tick or tock transaction** of the shard account `sa`: the inputs of `emulateTickTock`. -/
def tickTockEnv (configRoot sa : Cell) (isTock : Bool) (now lt : Nat) (prevBlocks : Value) : Option Env := do
  let cfg ← configOf configRoot prevBlocks
  let addrBits ← accountAddr sa Cell.empty
  let a ← accountOf cfg sa addrBits
  return Env.ofTickTock cfg a addrBits isTock now lt

/-! ## The phases before the action phase, in the order they are run -/

/-- The credit phase, of an internal message only. -/
def CreditRun (external : Bool) (t u : Tx) : Prop :=
  (external = true ∧ u = t) ∨ (¬external = true ∧ t.creditPhaseRun = .ok (some u))

/-- The storage and credit phases of a message: the storage phase first if it bounces, else the credit first. -/
def StorageCreditRun (external : Bool) (pricing : Array StoragePrices) (gas : GasPrices) (t u : Tx) : Prop :=
  (t.bounceEnabled = true ∧ ∃ ts, t.storagePhaseRun pricing gas false = some ts ∧ CreditRun external ts u) ∨
    (¬t.bounceEnabled = true ∧ ∃ tc, CreditRun external t tc ∧ tc.storagePhaseRun pricing gas (!external) = some u)

/-- `EmulateFinal` (TvmLean/Proofs/Tx/Decompose.lean) with what it leaves out: the state `tf` an ordinary
transaction ends in, and the phases from the inputs of `emulate`. -/
def EmulateRun (cfg : Config) (shardAccount inMsg : Cell) (now lt : Nat) (randSeed : BitString) (libs : Option Cell)
    (tf : Tx) (sl : SizeLimits) : Prop :=
  ∃ addrBits wc addr t0 pricing gas fwd t1 t2 t3 t4,
    accountAddr shardAccount inMsg = some addrBits ∧ stdAddressOf addrBits = some (wc, addr) ∧
    newTx cfg shardAccount inMsg .ord wc addr addrBits lt now libs = .ok (t0, pricing, sl, gas, fwd) ∧
    t0.unpackInputMsg sl fwd = some (.ok t1) ∧
    StorageCreditRun ((Slice.ofCell inMsg).haveBits 1 && ((Slice.ofCell inMsg).readBits 1)[0]!) pricing gas t1 t2 ∧
    t2.computePhaseRun gas sl randSeed = .ok (some t3) ∧
    ((t3.computePhase.success = true ∧ t3.actionPhaseRun sl = .ok (some t4)) ∨
      (¬t3.computePhase.success = true ∧ t4 = t3)) ∧
    (tf = t4 ∨ t4.bouncePhaseRun = .ok (some tf))

/-- `TickTockFinal` (TvmLean/Proofs/Tx/Decompose.lean) with the configuration and the address given. -/
def TickTockRun (cfg : Config) (shardAccount : Cell) (isTock : Bool) (now lt : Nat) (randSeed : BitString)
    (libs : Option Cell) (tf : Tx) (sl : SizeLimits) : Prop :=
  ∃ addrBits wc addr t0 pricing gas fwd t2 t3,
    accountAddr shardAccount Cell.empty = some addrBits ∧ stdAddressOf addrBits = some (wc, addr) ∧
    newTx cfg shardAccount Cell.empty (if isTock then .tock else .tick) wc addr addrBits lt now libs =
      .ok (t0, pricing, sl, gas, fwd) ∧
    t0.storagePhaseRun pricing gas false = some t2 ∧
    t2.computePhaseRun gas sl randSeed = .ok (some t3) ∧
    ((t3.computePhase.success = true ∧ t3.actionPhaseRun sl = .ok (some tf)) ∨
      (¬t3.computePhase.success = true ∧ tf = t3))

theorem StorageCreditRun.storageCredit {external : Bool} {pricing : Array StoragePrices} {gas : GasPrices} {t u : Tx}
    (h : StorageCreditRun external pricing gas t u) : ∃ nc, StorageCredit pricing gas nc t u := by
  refine ⟨!external, ?_⟩
  rcases h with ⟨_, ts, hs, ⟨hx, rfl⟩ | ⟨hx, hc⟩⟩ | ⟨_, tc, ⟨hx, rfl⟩ | ⟨hx, hc⟩, hs⟩
  · exact Or.inl ⟨_, hs, Or.inl ⟨by simp [hx], rfl⟩⟩
  · exact Or.inl ⟨_, hs, Or.inr ⟨by simpa using hx, hc⟩⟩
  · exact Or.inr ⟨_, hs, Or.inl ⟨by simp [hx], rfl⟩⟩
  · exact Or.inr ⟨_, hs, Or.inr ⟨by simpa using hx, hc⟩⟩

theorem configOf_eq {configRoot : Cell} {prevBlocks : Value} {cfg : Config}
    (h : configOf configRoot prevBlocks = some cfg) :
    ∃ c prevBlocks, Config.decode configRoot = some c ∧ cfg = { c with prevBlocks } := by
  unfold configOf at h
  cases hc : Config.decode configRoot with
  | none => rw [hc] at h; cases h
  | some c => rw [hc] at h; cases h; exact ⟨c, prevBlocks, rfl, rfl⟩

theorem EmulateRun.final {configRoot sa inMsg : Cell} {now lt : Nat} {seed : BitString} {libs : Option Cell}
    {prevBlocks : Value} {cfg : Config} {tf : Tx} {sl : SizeLimits} (hc : configOf configRoot prevBlocks = some cfg)
    (h : EmulateRun cfg sa inMsg now lt seed libs tf sl) : EmulateFinal configRoot sa inMsg now lt seed libs tf sl := by
  obtain ⟨addrBits, wc, addr, t0, pricing, gas, fwd, t1, t2, t3, t4, _, h1, h2, h3, h4, h5⟩ := h
  exact ⟨cfg, wc, addr, addrBits, t0, pricing, gas, fwd, t1, t2, t3, t4, configOf_eq hc, h1, h2, h3,
    h4.storageCredit, h5⟩

theorem TickTockRun.final {configRoot sa : Cell} {isTock : Bool} {now lt : Nat} {seed : BitString} {libs : Option Cell}
    {prevBlocks : Value} {cfg : Config} {tf : Tx} {sl : SizeLimits} (hc : configOf configRoot prevBlocks = some cfg)
    (h : TickTockRun cfg sa isTock now lt seed libs tf sl) : TickTockFinal configRoot sa isTock now lt seed libs tf sl := by
  obtain ⟨addrBits, wc, addr, t0, pricing, gas, fwd, t2, t3, _, h1, h2, h3, h4⟩ := h
  refine ⟨cfg, _, wc, addr, addrBits, t0, pricing, gas, fwd, t2, t3, configOf_eq hc, h1, h2, ?_, h3, h4⟩
  cases isTock
  · exact Or.inr ⟨by decide, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

/-- The storage and credit phases as `emulate` writes them. -/
theorem StorageCreditRun.of_eq {external : Bool} {pricing : Array StoragePrices} {gas : GasPrices} {t u : Tx} {e : String}
    (h : Except.ok (some u) =
      if t.bounceEnabled = true then
        if t.storageAborts pricing = true then Except.error e else
        match t.storagePhaseRun pricing gas false with
        | none => .ok none
        | some t => if (!external) = true then t.creditPhaseRun else .ok (some t)
      else
        match (if (!external) = true then t.creditPhaseRun else .ok (some t) : Except String (Option Tx)) with
        | .ok (some t) =>
            if t.storageAborts pricing = true then Except.error e
            else .ok (t.storagePhaseRun pricing gas (!external))
        | r => r) : StorageCreditRun external pricing gas t u := by
  split at h
  · rename_i hb
    split at h
    · cases h
    refine Or.inl ⟨hb, ?_⟩
    split at h
    · cases h
    · rename_i ts hs
      refine ⟨ts, hs, ?_⟩
      cases external
      · exact Or.inr ⟨by decide, h.symm⟩
      · cases h; exact Or.inl ⟨rfl, rfl⟩
  · rename_i hb
    refine Or.inr ⟨hb, ?_⟩
    split at h
    · rename_i tc hc
      split at h
      · cases h
      refine ⟨tc, ?_, (Except.ok.inj h).symm⟩
      cases external
      · exact Or.inr ⟨by decide, hc⟩
      · cases hc; exact Or.inl ⟨rfl, rfl⟩
    · rename_i hr
      exact absurd h.symm (hr u)

/-- The address as `emulate` and `emulateTickTock` read it. -/
theorem accountAddr_of {sa inMsg acc : Cell} {h : BitString} {lt : Nat} {addrBits : BitString}
    (h1 : Reader.runExact (do return (← Reader.ref, ← Reader.bits 256, ← Reader.uint 64)) sa = some (acc, h, lt))
    (h2 : some addrBits = if ((Slice.ofCell acc).haveBits 1 && ((Slice.ofCell acc).readBits 1)[0]!) = true then
        (Reader.msgAddressInt ((Slice.ofCell acc).advanceBits 1)).map (·.1)
      else
        if (!(Slice.ofCell inMsg).haveBits 1) = true then none
        else if (!((Slice.ofCell inMsg).readBits 1)[0]!) = true then (Reader.intMsgInfo (Slice.ofCell inMsg)).map (·.1.dest)
        else (Reader.extInMsgInfo (Slice.ofCell inMsg)).map (·.1.2.1)) : accountAddr sa inMsg = some addrBits := by
  unfold accountAddr
  rw [h1, h2]
  rfl

theorem configOf_of {configRoot : Cell} {prevBlocks : Value} {c : Config} (h : Config.decode configRoot = some c) :
    configOf configRoot prevBlocks = some { c with prevBlocks } := by
  unfold configOf; rw [h]; rfl

set_option maxHeartbeats 2000000 in
/-- **Decomposition of `emulate`** with its inputs: `emulate_final` with `EmulateRun`. -/
theorem emulate_run (configRoot sa inMsg : Cell) (now lt : Nat) (seed : BitString) (libs : Option Cell)
    (prevBlocks : Value) :
    OKp (OKout fun _ acc => ∃ cfg tf sl t', configOf configRoot prevBlocks = some cfg ∧
        tf.computeState sl = some (t', acc) ∧ EmulateRun cfg sa inMsg now lt seed libs tf sl)
      (emulate configRoot sa inMsg now lt seed libs prevBlocks) := by
  unfold emulate
  tx_vcg
  all_goals try trivial
  all_goals
    apply Exists.intro
    apply Exists.intro
    apply Exists.intro
    apply Exists.intro
    apply And.intro
    · exact configOf_of (by with_reducible assumption)
    apply And.intro
    · assumption
    repeat apply Exists.intro
    apply And.intro
    · exact accountAddr_of (by assumption) (by assumption)
    apply And.intro
    · with_reducible assumption
    apply And.intro
    · with_reducible assumption
    apply And.intro
    · with_reducible assumption
    apply And.intro
    · exact StorageCreditRun.of_eq (by assumption)
    apply And.intro
    · with_reducible assumption
    apply And.intro
    rotate_left
    · first
        | exact Or.inr (by with_reducible assumption)
        | exact Or.inl rfl
    · first
        | exact Or.inl ⟨by with_reducible assumption, by with_reducible assumption⟩
        | exact Or.inr ⟨by with_reducible assumption, rfl⟩

theorem of_not_not {b : Bool} (h : ¬(!b) = true) : b = true := by simpa using h

set_option maxHeartbeats 2000000 in
/-- **Decomposition of `emulateTickTock`** with its inputs: `emulateTickTock_final` with `TickTockRun`. -/
theorem emulateTickTock_run (configRoot sa : Cell) (isTock : Bool) (now lt : Nat) (seed : BitString)
    (libs : Option Cell) (prevBlocks : Value) :
    OKp (OKout fun _ acc => ∃ cfg tf sl t', configOf configRoot prevBlocks = some cfg ∧
        tf.computeState sl = some (t', acc) ∧ TickTockRun cfg sa isTock now lt seed libs tf sl)
      (emulateTickTock configRoot sa isTock now lt seed libs prevBlocks) := by
  unfold emulateTickTock
  tx_vcg
  all_goals try trivial
  all_goals
    apply Exists.intro
    apply Exists.intro
    apply Exists.intro
    apply Exists.intro
    apply And.intro
    · exact configOf_of (by with_reducible assumption)
    apply And.intro
    · assumption
    repeat apply Exists.intro
    apply And.intro
    · apply accountAddr_of
      · assumption
      · refine Eq.trans ?_ (if_pos (of_not_not ?_)).symm
        · exact Eq.symm (by assumption)
        · assumption
    apply And.intro
    · with_reducible assumption
    apply And.intro
    · with_reducible assumption
    apply And.intro
    · with_reducible assumption
    apply And.intro
    · with_reducible assumption
    · first
        | exact Or.inl ⟨by with_reducible assumption, by with_reducible assumption⟩
        | exact Or.inr ⟨by with_reducible assumption, rfl⟩

end TvmLean.Tx
