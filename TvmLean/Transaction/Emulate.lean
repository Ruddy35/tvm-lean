import TvmLean.Transaction.Action

namespace TvmLean.Tx

/-! ## The emulator (`transaction_emulator_emulate_transaction`) -/

/-- `compute_state` ends with `FAIL_UNLESS(block::tlb::t_Account.validate_ref(new_total_state))`
(transaction.cpp:3733; `account_none` returns before, 3564-3570): `Account::validate_skip`
(block-parse.cpp:1064-1075) of the whole cell. Two parts can fail, the rest C++ builds from parts already
validated: the address must pass `block::tlb::MsgAddressInt`, and does not for an anycast account in
workchain 127, whose address `compute_my_addr` makes `addr_var` of 256 bits; the extra currencies, those
of the account and of the message together, must be valid and within the budget of 1024 cells
(tlblib.hpp:35), of which the account takes one: at most 512. The code, the data and the library cost
nothing (`Maybe<RefAnything>`, 752-758). -/
def accountValid (acc : Cell) : Bool :=
  let s := Slice.ofCell acc
  !(s.haveBits 1 && (s.readBits 1)[0]!) || ((validateCell acc validateMaxCells).bind fun ops =>
    Reader.runExact (do
      -- account$1 addr:MsgAddressInt storage_stat:StorageInfo
      let _ ← Reader.bool
      Reader.msgAddressIntValid
      let _ ← Account.Reader.storageInfo
      -- storage:AccountStorage (1044-1047): last_trans_lt:uint64 balance:CurrencyCollection
      let _ ← Reader.uint 64
      let balance ← Reader.currencies
      let _ ← Reader.ofOption (balance.validate ops)
      -- state:AccountState (1014-1024): account_active$1 _:StateInit, account_frozen$01 state_hash:bits256,
      -- account_uninit$00
      if ← Reader.bool then Reader.stateInitValid
      else if ← Reader.bool then
        let _ ← Reader.bits 256) acc).isSome

/-- `^X` read by `validate_ref`: the reference pays for its cell, then `r` reads all of it. -/
def Reader.refOps (r : Nat → Reader Nat) (ops : Nat) : Reader Nat := do
  let c ← Reader.ref
  let ops ← Reader.ofOption (validateCell c ops)
  Reader.ofOption (Reader.runExact (r ops) c)

/-- `Maybe X` for a type that takes from the budget. -/
def Reader.maybeOps (r : Nat → Reader Nat) (ops : Nat) : Reader Nat := do
  if ← Reader.bool then r ops else pure ops

/-- `CurrencyCollection` of `block::gen` (with `gen`) or `block::tlb`, the nodes of its extra currencies
paid for. -/
def Reader.currenciesOps (gen : Bool) (ops : Nat) : Reader Nat := do
  let c ← Reader.currencies
  Reader.ofOption (if gen then validateExtraGen c.extra ops else c.validate ops)

/-- `TransactionDescr::validate_skip` (block-parse.cpp:1518-1537, block.tlb:356-369) for `trans_ord` and
`trans_tick_tock`: only the credit's extra currencies, `^[ gas_used ... ]` of a compute phase that ran the
VM and `^TrActionPhase` take from the budget. `block::tlb` takes no amount with a leading zero byte. -/
def Reader.transactionDescr (gen : Bool) (ops : Nat) : Reader Nat := do
  let varU (n : Nat) : Reader Nat := if gen then Reader.varUInt n else Reader.varUIntStrict n
  let grams : Reader Nat := varU 16
  -- acst_unchanged$0 acst_frozen$10 acst_deleted$11 = AccStatusChange
  let statusChange : Reader Unit := do if ← Reader.bool then let _ ← Reader.bool
  let used : Reader Unit := do let _ ← varU 7; let _ ← varU 7
  -- TrStoragePhase (1286-1290)
  let storage : Reader Unit := do
    let _ ← grams
    let _ ← Reader.maybe grams
    statusChange
  -- TrCreditPhase (1313-1316)
  let credit (ops : Nat) : Reader Nat := do
    let _ ← Reader.maybe grams
    Reader.currenciesOps gen ops
  -- TrComputePhase (1357-1368), TrComputeInternal1 (1331-1343), ComputeSkipReason (block.tlb:337-340)
  let compute (ops : Nat) : Reader Nat := do
    if ← Reader.bool then
      let _ ← Reader.bits 3
      let _ ← grams
      Reader.refOps (fun ops => do
        used
        let _ ← Reader.maybe (varU 3)
        let _ ← Reader.bits (8 + 32)
        let _ ← Reader.maybe (Reader.bits 32)
        let _ ← Reader.bits (32 + 256 + 256)
        pure ops) ops
    else
      if (← Reader.uint 2) == 3 then
        if ← Reader.bool then Reader.fail
      pure ops
  -- action:(Maybe ^TrActionPhase) (1384-1397)
  let action : Nat → Reader Nat := Reader.maybeOps (Reader.refOps fun ops => do
    let _ ← Reader.bits 3
    statusChange
    let _ ← Reader.maybe grams
    let _ ← Reader.maybe grams
    let _ ← Reader.bits 32
    let _ ← Reader.maybe (Reader.bits 32)
    let _ ← Reader.bits (16 * 4 + 256)
    used
    pure ops)
  -- TrBouncePhase (1416-1431): tr_phase_bounce_ok$1, tr_phase_bounce_nofunds$01, tr_phase_bounce_negfunds$00
  let bounce : Reader Unit := do
    if ← Reader.bool then
      used
      let _ ← grams
      let _ ← grams
    else if ← Reader.bool then
      used
      let _ ← grams
  let tag ← Reader.uint 3
  if tag == 1 then
    -- trans_tick_tock$001 is_tock:Bool
    let _ ← Reader.bool
    storage
    let ops ← compute ops
    let ops ← action ops
    let _ ← Reader.bits 2
    pure ops
  else
    -- trans_ord$0000 credit_first:Bool
    if tag != 0 || (← Reader.bool) then Reader.fail
    let _ ← Reader.bool
    let _ ← Reader.maybe storage
    let ops ← Reader.maybeOps credit ops
    let ops ← compute ops
    let ops ← action ops
    let _ ← Reader.bool
    let _ ← Reader.maybe bounce
    let _ ← Reader.bool
    pure ops

/-- `block::gen::t_Transaction.validate_ref(4096, root)` (`gen`, transaction.cpp:3834) or
`block::tlb::t_Transaction.validate_ref(4096, root)` (3843; block-parse.cpp:1627-1630, 1646-1660), with which
`Transaction::serialize` ends; what is left of the budget. It pays for the transaction, `^[ in_msg out_msgs ]`,
the messages (`validateMessage`) and the nodes of the dictionary of the outbound ones, `state_update` and
`description` (`Reader.transactionDescr`). The inbound message is the only part the transaction does not
build (its `fwd_fee`, `import_fee`, extra currencies and addresses fail here if `block::tlb` does not take
them); the outbound ones have passed the same validation alone, but for a bounced one. -/
def validateTransaction (gen : Bool) (tx : Cell) : Option Nat := do
  let ops ← validateCell tx 4096
  Reader.runExact (do
    -- transaction$0111 account_addr:bits256 lt:uint64 prev_trans_hash:bits256 prev_trans_lt:uint64 now:uint32
    -- outmsg_cnt:uint15 orig_status:AccountStatus end_status:AccountStatus
    if (← Reader.uint 4) != 7 then Reader.fail
    let _ ← Reader.bits (256 + 64 + 256 + 64 + 32 + 15 + 2 + 2)
    -- ^[ in_msg:(Maybe ^(Message Any)) out_msgs:(HashmapE 15 ^(Message Any)) ]
    let ops ← Reader.refOps (fun ops => do
      let ops ← match ← Reader.maybe Reader.ref with
        | some m => Reader.ofOption (validateMessage gen m ops)
        | none => pure ops
      let out ← Reader.hashmapE
      Reader.ofOption (validateDictE (fun v ops =>
        if v.bitsRemaining == 0 && v.refsRemaining == 1 then validateMessage gen v.cell.refs[v.refPos]! ops else none)
        15 out ops)) ops
    -- total_fees:CurrencyCollection
    let ops ← Reader.currenciesOps gen ops
    -- state_update:^(HASH_UPDATE Account), update_hashes#72
    let ops ← Reader.refOps (fun ops => do
      if (← Reader.uint 8) != 0x72 then Reader.fail
      let _ ← Reader.bits 512
      pure ops) ops
    -- description:^TransactionDescr
    Reader.refOps (Reader.transactionDescr gen) ops) tx

/-- The new transaction passes both validations of `serialize` (transaction.cpp:3834, 3843); else it returns
false and the emulator fails (transaction-emulator.cpp:70-73). -/
def transactionValid (tx : Cell) : Bool :=
  (validateTransaction true tx).isSome && (validateTransaction false tx).isSome

/-- `Transaction::commit` (transaction.cpp:4071): `FAIL_UNLESS(account.last_trans_end_lt_ <= start_lt &&
start_lt < end_lt)`, the emulator fails after `serialize` (transaction-emulator.cpp:75-78). The logical
times are `td::uint64`: only a time that wraps around fails (`end_lt` 0 after 2^64 - 1). -/
def Tx.commitLtValid (t : Tx) : Bool :=
  t.account.lastTransEndLt ≤ t.startLt && t.startLt < t.endLt

/-- `CellBuilder::finalize` throws `CellWriteError`, which nothing catches, on a cell deeper than 1024. The new account is made
first (`compute_state`, transaction.cpp:3620, 3726), then `^[ in_msg:(Maybe ^Message) out_msgs:(HashmapE 15 ^Message) ]`
(3764, 3772) before anything else of `serialize`, then the transaction (3795, 3818) and the new `ShardAccount`
(emulator-extern.cpp:203-207, 282-286). Here: whether the dictionary of the outbound messages or the second is too deep. A
message of the network is at most 1022 deep, for it lies in a transaction. -/
def Tx.messagesTooDeep (t : Tx) : Bool :=
  let dict : Option (Option Cell) := (List.range t.outMsgs.size).foldlM (init := none) fun root i =>
    match dictSetRefWithCells root (natToBits i 15) t.outMsgs[i]! .add with
    | .ok (root, _, _, _) => some root
    | .error _ => none
  match dict with
  | none => true
  | some d => !((({} : W).maybeRef (if t.kind == .ord then some t.inMsg else none)).maybeRef d).cell.depthLe Cell.maxDepth

/-- The account at `(wc, addr)` (`Account.load`), `fetch_config_params` and the `Transaction`
constructor (`block_lt` is `lt` rounded down to the block). -/
def newTx (cfg : Config) (shardAccount inMsg : Cell) (kind : TxKind) (wc : Int) (addr addrBits : BitString)
    (lt now : Nat) (libs : Option Cell) : Except String (Tx × Array StoragePrices × SizeLimits × GasPrices × MsgPrices) := do
  let special := wc == -1 && cfg.isSpecialSmc addr
  let some account := Account.load shardAccount wc addr special | throw "account"
  -- without a logical time the emulator takes the block after the account's last transaction, a
  -- `ton::LogicalTime` (`td::uint64`, transaction-emulator.cpp:42-45)
  let lt := if lt = 0 then (account.lastTransLt / 1000000 + 1) * 1000000 % 2 ^ 64 else lt
  let account := { account with blockLt := lt - lt % 1000000 }
  -- `fetch_config_params`
  let some pricing := cfg.storagePrices | throw "storage prices"
  let some sl := cfg.sizeLimits | throw "size limits"
  let mc := wc == -1
  let some gas := cfg.gasPrices mc | throw "gas prices"
  if !cfg.mcGasPricesValid then throw "masterchain gas prices"
  let some fwd := cfg.msgPrices mc | throw "msg prices"
  let some _ := cfg.msgPrices (!mc) | throw "msg prices"
  if !cfg.createFeesValid then throw "block create fees"
  -- the Transaction constructor (transaction.cpp:860-861): `end_lt = start_lt + 1`, `td::uint64`
  let startLt := Nat.max lt account.lastTransEndLt
  let t : Tx :=
    { cfg, kind, globalLibs := libs, gv := cfg.globalVersion, account, now, startLt, endLt := (startLt + 1) % 2 ^ 64,
      accStatus := if account.status == .nonexist then .uninit else account.status,
      myAddr := account.myAddr, myAddrExact := account.myAddrExact, balance := account.balance.grams,
      balanceExtra := account.balance.extra, originalBalance := account.balance.grams,
      originalExtra := account.balance.extra, msgBalanceRemaining := 0, msgBalanceValid := kind == .ord,
      duePayment := account.duePayment,
      lastPaid := account.lastPaid, inMsg, inMsgInfo := { src := #[], dest := addrBits },
      inMsgBody := Slice.ofCell Cell.empty, newCode := account.code, newData := account.data,
      newLibrary := account.library, newTick := account.tick, newTock := account.tock,
      newFixedPrefixLength := account.fixedPrefixLength, frozenHash := account.stateHash }
  return (t, pricing, sl, gas, fwd)

/-- The emulator reads its inputs from bags of cells (`boc_b64_to_cell`, emulator-extern.cpp:15-18),
and `std_boc_deserialize` refuses a root of non-zero level (crypto/vm/boc.cpp:975-977): the
configuration (`decode_config`, emulator-extern.cpp:69, for `transaction_emulator_create`), the
libraries (`transaction_emulator_set_libs`, 383-387), the message (112-115) and the shard account
(120-123; of a tick-tock transaction 232-235). Whether those read after the configuration (`inMsg`: none for tick-tock)
are of level 0; the configuration is read and decoded before them. -/
def inputsAtLevel0 (libs : Option Cell) (inMsg : Option Cell) (shardAccount : Cell) : Bool :=
  libs.all (·.levelMask == 0) && inMsg.all (·.levelMask == 0) && shardAccount.levelMask == 0

/-- The run of an ordinary transaction as the transaction emulator does it: the account at the
address of the `ShardAccount` (or of the message's destination for `account_none`), the
configuration `configRoot`, the time `now`, the logical time `lt`, the block's random seed
`randSeed` (256 bits, not zero), the emulator's libraries `libs`, the previous blocks `prevBlocks`
(`transaction_emulator_set_prev_blocks_info`, emulator-extern.cpp:402-424: a tuple, null if not set; c7[13] from
version 4). Returns the transaction and the new account. -/
def emulate (configRoot shardAccount inMsg : Cell) (now lt : Nat) (randSeed : BitString) (libs : Option Cell := none)
    (prevBlocks : Value := .null) : Outcome := Id.run do
  -- the inputs as bags of cells (emulator-extern.cpp:69, 383-387, 112-115; boc.cpp:975-977): the
  -- configuration, which is decoded at once; the libraries, the message
  if configRoot.levelMask != 0 then return .failed "bag of cells has a root with non-zero level"
  if Config.decodeAborts configRoot then return .unsupported "a malformed configuration: decode_config throws (C++ aborts)"
  let some cfg := Config.decode configRoot | return .failed "config"
  let cfg := { cfg with prevBlocks }
  if !inputsAtLevel0 libs (some inMsg) Cell.empty then return .failed "bag of cells has a root with non-zero level"
  -- `vm::load_cell_slice` of the message (emulator-extern.cpp:117, outside any `try`) throws on a
  -- special cell (cells/CellSlice.cpp:1099-1139): the emulator aborts
  if inMsg.special then return .unsupported "a special message cell: vm::load_cell_slice throws (C++ aborts)"
  -- the shard account (emulator-extern.cpp:120-123)
  if shardAccount.levelMask != 0 then
    return .failed "bag of cells has a root with non-zero level"
  -- `vm::load_cell_slice` of the shard account and of the account in it (124, 131), like that of the message
  if shardAccount.special then return .unsupported "a special shard account cell: vm::load_cell_slice throws (C++ aborts)"
  -- the address: of the account, or of the message's destination; data after the records is allowed (`tlb::unpack`)
  let some (acc, _, _) := Reader.run (do return (← Reader.ref, ← Reader.bits 256, ← Reader.uint 64)) shardAccount
    | return .failed "shard account"
  if acc.special then return .unsupported "a special account cell: vm::load_cell_slice throws (C++ aborts)"
  let accS := Slice.ofCell acc
  if !accS.haveBits 1 then return .failed "account"
  let addrBits? : Option BitString :=
    if accS.haveBits 1 && (accS.readBits 1)[0]! then
      (Reader.msgAddressInt (accS.advanceBits 1)).map (·.1)
    else
      let m := Slice.ofCell inMsg
      if !m.haveBits 1 then none
      else if !(m.readBits 1)[0]! then (Reader.intMsgInfo m).map (·.1.dest)
      else (Reader.extInMsgInfo m).map (·.1.2.1)
  let some addrBits := addrBits? | return .failed "address"
  let some (wc, addr) := stdAddressOf addrBits | return .failed "address"
  if cfg.fetchAborts wc addr acc (Account.load shardAccount wc addr false).isSome then
    return .unsupported "a malformed configuration: fetch_config_params throws (C++ aborts)"
  let (t, pricing, sl, gas, fwd) ← match newTx cfg shardAccount inMsg .ord wc addr addrBits lt now libs with
    | .ok r => pure r
    | .error e => return .failed e
  let external := (Slice.ofCell inMsg).haveBits 1 && ((Slice.ofCell inMsg).readBits 1)[0]!
  let t ← match t.unpackInputMsg sl fwd with
    | none => return .failed (if external then "external message rejected" else "cannot unpack the message")
    | some (.error e) => return .unsupported e
    | some (.ok t) => pure t
  let needCredit := !external
  -- storage and credit phases, credit first unless the message bounces
  let credit (t : Tx) : Except String (Option Tx) := if needCredit then t.creditPhaseRun else .ok (some t)
  -- the storage phase aborts the emulator on a negative payment (`Tx.storageAborts`)
  let t? : Except String (Option Tx) :=
    if t.bounceEnabled then
      if t.storageAborts pricing then .error "storage phase: a negative storage payment (C++ aborts)" else
      match t.storagePhaseRun pricing gas false with
      | none => .ok none
      | some t => credit t
    else
      match credit t with
      | .ok (some t) =>
          if t.storageAborts pricing then .error "storage phase: a negative storage payment (C++ aborts)"
          else .ok (t.storagePhaseRun pricing gas needCredit)
      | r => r
  let t ← match t? with
    | .error e => return .unsupported e
    | .ok none => return .failed "storage or credit phase"
    | .ok (some t) => pure t
  let t ← match t.computePhaseRun gas sl randSeed with
    | .error e => return .unsupported e
    | .ok none => return .failed "compute phase"
    | .ok (some t) => pure t
  if !t.computePhase.accepted && !external && t.computePhase.skipReason == 0 then
    return .failed "not accepted"
  let t ← if t.computePhase.success then
      match t.actionPhaseRun sl with
      | .error e => return .unsupported e
      | .ok none => return .failed "action phase"
      | .ok (some t) => pure t
    else pure t
  let t ← if t.bounceEnabled && (!t.computePhase.success ||
        (t.actionPhase.map (fun ap => ap.stateExceedsLimits || ap.bounce)).getD false) then
      match t.bouncePhaseRun with
      | .error e => return .unsupported e
      | .ok none => return .failed "bounce phase"
      | .ok (some t) => pure t
    else pure t
  if !t.computePhase.accepted && t.inMsgExtern then
    return .externalNotAccepted t.computePhase.exitCode
  -- `serialize` returns false when `compute_state` does (transaction-emulator.cpp:70-73)
  let some (t, newState) := t.computeState sl
    | return .failed "cannot serialize new transaction: compute_state fails"
  if !newState.depthLe Cell.maxDepth then return .unsupported "the new account is too deep: CellBuilder::finalize throws (C++ aborts)"
  if !accountValid newState then return .failed "compute_state: the new account fails block::tlb validation"
  if t.messagesTooDeep then return .unsupported "the transaction is too deep: CellBuilder::finalize throws (C++ aborts)"
  let some tx := t.serialize newState | return .failed "serialize"
  if !tx.depthLe Cell.maxDepth then return .unsupported "the transaction is too deep: CellBuilder::finalize throws (C++ aborts)"
  if !transactionValid tx then return .failed "serialize: the transaction fails TL-B validation"
  if !t.commitLtValid then return .failed "cannot commit new transaction"
  if !newState.depthLe (Cell.maxDepth - 1) then
    return .unsupported "the new shard account is too deep: CellBuilder::finalize throws (C++ aborts)"
  return .ok tx newState

/-! ## Tick-tock (`transaction_emulator_emulate_tick_tock_transaction`) -/

/-- A tick (`isTock` false) or tock transaction of the account in `shardAccount` (not `account_none`)
as the emulator runs it: no message, no credit, the storage phase without adjusting a message's
value, the compute and action phases, no bounce. -/
def emulateTickTock (configRoot shardAccount : Cell) (isTock : Bool) (now lt : Nat) (randSeed : BitString)
    (libs : Option Cell := none) (prevBlocks : Value := .null) : Outcome := Id.run do
  -- the inputs as bags of cells (emulator-extern.cpp:69, 383-387, 232-235; boc.cpp:975-977)
  if configRoot.levelMask != 0 then return .failed "bag of cells has a root with non-zero level"
  if Config.decodeAborts configRoot then return .unsupported "a malformed configuration: decode_config throws (C++ aborts)"
  let some cfg := Config.decode configRoot | return .failed "config"
  let cfg := { cfg with prevBlocks }
  if !inputsAtLevel0 libs none shardAccount then return .failed "bag of cells has a root with non-zero level"
  -- `vm::load_cell_slice` of the shard account and of the account in it (237, 244), outside any `try`
  if shardAccount.special then return .unsupported "a special shard account cell: vm::load_cell_slice throws (C++ aborts)"
  let some (acc, _, _) := Reader.run (do return (← Reader.ref, ← Reader.bits 256, ← Reader.uint 64)) shardAccount
    | return .failed "shard account"
  if acc.special then return .unsupported "a special account cell: vm::load_cell_slice throws (C++ aborts)"
  let accS := Slice.ofCell acc
  if !(accS.haveBits 1 && (accS.readBits 1)[0]!) then return .failed "tick-tock on account_none"
  let some addrBits := (Reader.msgAddressInt (accS.advanceBits 1)).map (·.1) | return .failed "address"
  let some (wc, addr) := stdAddressOf addrBits | return .failed "address"
  if cfg.fetchAborts wc addr acc (Account.load shardAccount wc addr false).isSome then
    return .unsupported "a malformed configuration: fetch_config_params throws (C++ aborts)"
  let (t, pricing, sl, gas, _) ← match newTx cfg shardAccount Cell.empty (if isTock then .tock else .tick) wc addr
      addrBits lt now libs with
    | .ok r => pure r
    | .error e => return .failed e
  if t.storageAborts pricing then return .unsupported "storage phase: a negative storage payment (C++ aborts)"
  let some t := t.storagePhaseRun pricing gas false | return .failed "storage phase"
  let t ← match t.computePhaseRun gas sl randSeed with
    | .error e => return .unsupported e
    | .ok none => return .failed "compute phase"
    | .ok (some t) => pure t
  if !t.computePhase.accepted && t.computePhase.skipReason == 0 then
    return .failed "not accepted"
  let t ← if t.computePhase.success then
      match t.actionPhaseRun sl with
      | .error e => return .unsupported e
      | .ok none => return .failed "action phase"
      | .ok (some t) => pure t
    else pure t
  let some (t, newState) := t.computeState sl
    | return .failed "cannot serialize new transaction: compute_state fails"
  if !newState.depthLe Cell.maxDepth then return .unsupported "the new account is too deep: CellBuilder::finalize throws (C++ aborts)"
  if !accountValid newState then return .failed "compute_state: the new account fails block::tlb validation"
  if t.messagesTooDeep then return .unsupported "the transaction is too deep: CellBuilder::finalize throws (C++ aborts)"
  let some tx := t.serialize newState | return .failed "serialize"
  if !tx.depthLe Cell.maxDepth then return .unsupported "the transaction is too deep: CellBuilder::finalize throws (C++ aborts)"
  if !transactionValid tx then return .failed "serialize: the transaction fails TL-B validation"
  if !t.commitLtValid then return .failed "cannot commit new transaction"
  if !newState.depthLe (Cell.maxDepth - 1) then
    return .unsupported "the new shard account is too deep: CellBuilder::finalize throws (C++ aborts)"
  return .ok tx newState

end TvmLean.Tx
