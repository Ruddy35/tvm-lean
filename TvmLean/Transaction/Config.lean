import TvmLean.Transaction.Tlb

/-!
# The configuration a transaction reads

C++ `block::Config` (`crypto/block/mc-config.cpp`) as the transaction emulator builds it
(`emulator/emulator-extern.cpp`, `decode_config`: modes `needWorkchainInfo | needSpecialSmc |
needCapabilities`), and the phase configurations `FetchConfigParams::fetch_config_params`
(`transaction.cpp`) takes from it.
-/

namespace TvmLean.Tx

/-- The entries of a `Hashmap n X` in ascending key order (C++ `Dictionary::check_for_each`, dict.cpp:2264-2308), `none`
for a malformed dictionary, where C++ throws (`LabelParser::validate_ext`, 341-348: a fork has exactly its label and two
references). `fuel` bounds the depth (the key length suffices). -/
def dictEntriesAux : Nat → Cell → Nat → BitString → Option (Array (BitString × Slice))
  | 0, _, _, _ => none
  | fuel + 1, cell, n, pfx =>
      match parseDictLabel cell n with
      | .error _ => none
      | .ok lbl =>
          if lbl.len > n then none
          else
            let key := pfx ++ dictLabelBits lbl
            let rest := lbl.remainder.advanceBits lbl.storedBits
            if lbl.len = n then some #[(key, rest)]
            else if rest.bitsRemaining != 0 || rest.refsRemaining != 2 then none
            else do
              let l ← dictEntriesAux fuel rest.cell.refs[rest.refPos]! (n - lbl.len - 1) (key.push false)
              let r ← dictEntriesAux fuel rest.cell.refs[rest.refPos + 1]! (n - lbl.len - 1) (key.push true)
              return l ++ r

def dictEntries (root : Option Cell) (n : Nat) : Option (Array (BitString × Slice)) :=
  match root with
  | none => some #[]
  | some c => dictEntriesAux (n + 1) c n #[]

/-- The value under `key`, `none` if absent or the dictionary is malformed. -/
def dictGet (root : Option Cell) (key : BitString) : Option Slice :=
  match dictLookup root key with
  | .ok v => v
  | .error _ => none

/-- `storage_prices#cc utime_since:uint32 bit_price_ps:uint64 cell_price_ps:uint64
mc_bit_price_ps:uint64 mc_cell_price_ps:uint64`. -/
structure StoragePrices where
  validSince : Nat
  bitPrice : Nat
  cellPrice : Nat
  mcBitPrice : Nat
  mcCellPrice : Nat
  deriving Inhabited

/-- `do_get_one_storage_prices` (mc-config.cpp:767-774): the record, with data after it allowed. -/
def StoragePrices.read : Reader StoragePrices := do
  if (← Reader.uint 8) != 0xcc then Reader.fail
  return { validSince := ← Reader.uint 32, bitPrice := ← Reader.uint 64, cellPrice := ← Reader.uint 64,
           mcBitPrice := ← Reader.uint 64, mcCellPrice := ← Reader.uint 64 }

/-- `get_storage_prices` (mc-config.cpp:744-765) takes the entry `v` under `key`. -/
def StoragePrices.validAt (key : BitString) (v : Slice) : Bool :=
  match StoragePrices.read v with
  | some (p, _) => p.validSince == bitsToNat key
  | none => false

/-- C++ `ComputePhaseConfig` gas fields with the due limits of `StoragePhaseConfig`
(`parse_GasLimitsPrices`): `gas_prices#dd`, `gas_prices_ext#de` (with `special_gas_limit`),
optionally under `gas_flat_pfx#d1`. -/
structure GasPrices where
  gasPrice : Nat
  gasLimit : Nat
  specialGasLimit : Nat
  gasCredit : Nat
  freezeDueLimit : Nat
  deleteDueLimit : Nat
  flatGasLimit : Nat := 0
  flatGasPrice : Nat := 0

/-- `msg_forward_prices#ea` (C++ `MsgPrices`). -/
structure MsgPrices where
  lumpPrice : Nat
  bitPrice : Nat
  cellPrice : Nat
  ihrPriceFactor : Nat
  firstFrac : Nat
  nextFrac : Nat

/-- C++ `SizeLimitsConfig` with its defaults (`mc-config.h`), used when parameter 43 is absent. -/
structure SizeLimits where
  maxMsgBits : Nat := 2 ^ 21
  maxMsgCells : Nat := 2 ^ 13
  maxLibraryCells : Nat := 1000
  maxVmDataDepth : Nat := 512
  maxExtMsgSize : Nat := 65535
  maxExtMsgDepth : Nat := 512
  maxAccStateCells : Nat := 2 ^ 16
  maxMcAccStateCells : Nat := 2 ^ 11
  maxAccPublicLibraries : Nat := 256
  deferOutQueueSizeLimit : Nat := 256
  maxMsgExtraCurrencies : Nat := 2
  maxAccFixedPrefixLength : Nat := 8
  accStateCellsForStorageDict : Nat := 26
  maxTransactionLibraryLoads : Option Nat := none
  maxTotalMsgBits : Nat := 2 ^ 21 * 5 / 2
  maxTotalMsgCells : Nat := 2 ^ 13 * 5 / 2

/-- C++ `WorkchainInfo` (parameter 12), the fields the destination checks use. -/
structure WorkchainInfo where
  acceptMsgs : Bool
  minAddrLen : Nat
  maxAddrLen : Nat
  addrLenStep : Nat

/-- `WorkchainInfo::unpack` (mc-config.cpp:2211-2274) of `workchain#a6` or `workchain_v2#a7` with the constraints of
their records (block.tlb:654-685; `WorkchainDescr::unpack` and `WorkchainFormat::skip` generated from it); data after the
record is allowed (`tlb::unpack`). -/
def WorkchainInfo.read : Reader WorkchainInfo := do
  let tag ← Reader.uint 8
  if tag != 0xa6 && tag != 0xa7 then Reader.fail
  let _ ← Reader.uint 32
  let monitorMinSplit ← Reader.uint 8
  let minSplit ← Reader.uint 8
  let maxSplit ← Reader.uint 8
  if monitorMinSplit > minSplit || minSplit > maxSplit || maxSplit > 60 then Reader.fail
  let basic ← Reader.bool
  let _ ← Reader.bool
  let accept ← Reader.bool
  if (← Reader.uint 13) != 0 then Reader.fail
  let _ ← Reader.bits (256 + 256 + 32)
  -- `format:(WorkchainFormat basic)`: `wfmt_basic#1` or `wfmt_ext#0`; the tag of the first is only told from the second's
  -- (`get_tag` is `bselect(4, 3)`, the largest tag not above it: `skip` does not check it again)
  let info ← if basic then do
      if (← Reader.uint 4) == 0 then Reader.fail
      let _ ← Reader.bits (32 + 64)
      pure ({ acceptMsgs := accept, minAddrLen := 256, maxAddrLen := 256, addrLenStep := 256 } : WorkchainInfo)
    else do
      if (← Reader.uint 4) != 0 then Reader.fail
      let mn ← Reader.uint 12
      let mx ← Reader.uint 12
      let st ← Reader.uint 12
      if mn < 64 || mn > mx || mx > 1023 || st > 1023 then Reader.fail
      if (← Reader.uint 32) < 1 then Reader.fail
      pure { acceptMsgs := accept, minAddrLen := mn, maxAddrLen := mx, addrLenStep := st }
  if tag == 0xa7 then
    -- `split_merge_timings:WcSplitMergeTimings` (`wc_split_merge_timings#0`), `persistent_state_split_depth:(## 8)`
    if (← Reader.uint 4) != 0 then Reader.fail
    let _ ← Reader.bits (4 * 32)
    if (← Reader.uint 8) > 63 then Reader.fail
  return info

/-- `Config::unpack_workchain_list_ext` (mc-config.cpp:502-520): every entry of the dictionary is a workchain's
description, and none is that of `workchainInvalid`. -/
def workchainsValid (workchains : Option Cell) : Bool :=
  match dictEntries workchains 32 with
  | none => false
  | some es => es.all fun (key, v) => bitsToNat key != 2 ^ 31 && (WorkchainInfo.read v).isSome

/-- The configuration: the dictionary and what C++ unpacks from it. -/
structure Config where
  root : Cell
  /-- parameter 0 -/
  configAddr : BitString
  /-- parameter 8 (`capabilities#c4`), 0 if absent -/
  globalVersion : Nat
  capabilities : Nat
  /-- parameter 31: the fundamental smart contracts (`HashmapE 256 True`) -/
  specialSmc : Option Cell
  /-- parameter 12 (`WorkchainDescr` dictionary), for the destinations of outbound messages -/
  workchains : Option Cell
  /-- not of the dictionary: the previous blocks (`ConfigInfo::get_prev_blocks_info`, mc-config.cpp:2434-2486), which
  `fetch_config_params` takes beside it and keeps in the configuration of the compute phase (transaction.cpp:4307-4309);
  null where the emulator is not given any -/
  prevBlocks : Value := .null

namespace Config

/-- The cell of parameter `n` (C++ `get_config_param`: the reference stored in the dictionary). -/
def param (cfg : Config) (n : Nat) : Option Cell := do
  let v ← dictGet (some cfg.root) (natToBits n 32)
  if v.haveRefs 1 then some v.cell.refs[v.refPos]! else none

/-- `decode_config` and `Config::unpack` (`needWorkchainInfo | needSpecialSmc | needCapabilities`):
parameter 0 of 256 bits (references are allowed, emulator-extern.cpp:77); parameter 12, if present, a dictionary of workchain
descriptions; parameter 8 read exactly if present. -/
def decode (root : Cell) : Option Config := do
  let base : Config := { root, configAddr := #[], globalVersion := 0, capabilities := 0, specialSmc := none,
                         workchains := none }
  let p0 ← base.param 0
  if p0.bits.size != 256 then none
  let (gv, caps) ←
    match base.param 8 with
    | none => some (0, 0)
    | some c =>
        Reader.runExact (do
          if (← Reader.uint 8) != 0xc4 then Reader.fail
          -- C++ keeps the version in an `int` (mc-config.h:594): from 2^31 on it is negative, below every
          -- version it is compared with, as 0 is
          let v ← Reader.uint 32
          let caps ← Reader.uint 64
          -- and the capabilities in a `long long` (595): negative, `has_capabilities` (617) says that there are none
          return (if v < 2 ^ 31 then v else 0, if caps < 2 ^ 63 then caps else 0)) c
  let special := (base.param 31).bind fun c =>
    -- `vm::Dictionary(load_cell_slice_ref(param), 256)`: the HashmapE in the parameter's cell
    Reader.run Reader.hashmapE c |>.join
  let wcs := (base.param 12).bind fun c => Reader.run Reader.hashmapE c |>.join
  if !workchainsValid wcs then none
  return { base with configAddr := p0.bits, globalVersion := gv, capabilities := caps, specialSmc := special,
                     workchains := wcs }

/-- `Config::get_storage_prices`: every entry of parameter 18 in key order, `utime_since` equal to
its key. -/
def storagePrices (cfg : Config) : Option (Array StoragePrices) := do
  let c ← cfg.param 18
  let entries ← dictEntries (some c) 32
  entries.mapM fun (key, s) => do
    let (p, _) ← StoragePrices.read s
    if p.validSince != bitsToNat key then none
    return p

/-- `ComputePhaseConfig::parse_GasLimitsPrices` of parameter 20 (masterchain) or 21. -/
def gasPrices (cfg : Config) (mc : Bool) : Option GasPrices := do
  let c ← cfg.param (if mc then 20 else 21)
  let body (flatLimit flatPrice : Nat) : Reader GasPrices := do
    let tag ← Reader.uint 8
    if tag == 0xde then
      let gasPrice ← Reader.uint 64
      let gasLimit ← Reader.uint 64
      let special ← Reader.uint 64
      let credit ← Reader.uint 64
      let _ ← Reader.uint 64
      let freeze ← Reader.uint 64
      let delete ← Reader.uint 64
      return { gasPrice, gasLimit, specialGasLimit := special, gasCredit := credit, freezeDueLimit := freeze,
               deleteDueLimit := delete, flatGasLimit := flatLimit, flatGasPrice := flatPrice }
    else if tag == 0xdd then
      let gasPrice ← Reader.uint 64
      let gasLimit ← Reader.uint 64
      let credit ← Reader.uint 64
      let _ ← Reader.uint 64
      let freeze ← Reader.uint 64
      let delete ← Reader.uint 64
      return { gasPrice, gasLimit, specialGasLimit := gasLimit, gasCredit := credit, freezeDueLimit := freeze,
               deleteDueLimit := delete, flatGasLimit := flatLimit, flatGasPrice := flatPrice }
    else Reader.fail
  let flat : Reader GasPrices := do
    if (← Reader.uint 8) != 0xd1 then Reader.fail
    let fl ← Reader.uint 64
    let fp ← Reader.uint 64
    body fl fp
  -- C++ tries `gas_flat_pfx` first (csr_unpack, exact), then the record without it
  match Reader.runExact flat c with
  | some g => some g
  | none => Reader.runExact (body 0 0) c

/-- `Config::get_gas_limits_prices(true)` (`do_get_gas_limits_prices`, mc-config.cpp:776-807), which
`fetch_config_params` requires for an account of any workchain (transaction.cpp:4297-4298): parameter
20 read without requiring the end of the cell, `gas_prices_ext#de` after `gas_flat_pfx#d1` (a
`gas_prices#dd` there is not read: the fallback reads the cell from its start), else `de` or `dd`. -/
def mcGasPricesValid (cfg : Config) : Bool :=
  match cfg.param 20 with
  | none => false
  | some c =>
      let tagged (t n : Nat) : Reader Unit := do
        if (← Reader.uint 8) != t then Reader.fail
        let _ ← Reader.bits (64 * n)
      let flat : Reader Unit := do
        if (← Reader.uint 8) != 0xd1 then Reader.fail
        let _ ← Reader.bits 128
        tagged 0xde 7
      (Reader.run flat c).isSome || (Reader.run (tagged 0xde 7) c).isSome || (Reader.run (tagged 0xdd 6) c).isSome

/-- Parameter 14 (`block_grams_created#6b masterchain_block_fee:Grams basechain_block_fee:Grams`), as
`fetch_config_params` reads it (transaction.cpp:4358-4368): absent, or read exactly with amounts
`block::tlb::t_Grams` accepts (no leading zero byte). The transaction does not use the fees. -/
def createFeesValid (cfg : Config) : Bool :=
  match cfg.param 14 with
  | none => true
  | some c => (Reader.runExact (do
      if (← Reader.uint 8) != 0x6b then Reader.fail
      return (← Reader.gramsStrict, ← Reader.gramsStrict)) c).isSome

/-- `MsgForwardPrices` of parameter 24 (masterchain) or 25 (`tlb::unpack_cell`, exact). -/
def msgPrices (cfg : Config) (mc : Bool) : Option MsgPrices := do
  let c ← cfg.param (if mc then 24 else 25)
  Reader.runExact (do
    if (← Reader.uint 8) != 0xea then Reader.fail
    return { lumpPrice := ← Reader.uint 64, bitPrice := ← Reader.uint 64, cellPrice := ← Reader.uint 64,
             ihrPriceFactor := ← Reader.uint 32, firstFrac := ← Reader.uint 16, nextFrac := ← Reader.uint 16 }) c

/-- `Config::get_size_limits_config` (parameter 43, `size_limits_config` v1, v2, v3; defaults if
absent; `none` if present and invalid). -/
def sizeLimits (cfg : Config) : Option SizeLimits :=
  match cfg.param 43 with
  | none => some {}
  | some c =>
      let v1 (l : SizeLimits) : Reader SizeLimits := do
        return { l with maxMsgBits := ← Reader.uint 32, maxMsgCells := ← Reader.uint 32,
                        maxLibraryCells := ← Reader.uint 32, maxVmDataDepth := ← Reader.uint 16,
                        maxExtMsgSize := ← Reader.uint 32, maxExtMsgDepth := ← Reader.uint 16 }
      let v2 (l : SizeLimits) : Reader SizeLimits := do
        let l ← v1 l
        return { l with maxAccStateCells := ← Reader.uint 32, maxMcAccStateCells := ← Reader.uint 32,
                        maxAccPublicLibraries := ← Reader.uint 32, deferOutQueueSizeLimit := ← Reader.uint 32,
                        maxMsgExtraCurrencies := ← Reader.uint 32, maxAccFixedPrefixLength := ← Reader.uint 8,
                        accStateCellsForStorageDict := ← Reader.uint 32,
                        maxTransactionLibraryLoads := ← Reader.maybe (Reader.uint 32) }
      let tagged (t : Nat) (r : Reader SizeLimits) : Reader SizeLimits := do
        if (← Reader.uint 8) != t then Reader.fail
        r
      match Reader.runExact (tagged 1 (v1 {})) c with
      | some l => some l
      | none =>
          match Reader.runExact (tagged 2 (v2 {})) c with
          | some l => some l
          | none => Reader.runExact (tagged 3 (do
              let l ← v2 {}
              return { l with maxTotalMsgBits := ← Reader.uint 32, maxTotalMsgCells := ← Reader.uint 32 })) c

/-- `Config::get_suspended_addresses`: the dictionary (`HashmapE 288 Unit`) of parameter 44 while
`suspended_until > now`. -/
def suspendedAddresses (cfg : Config) (now : Nat) : Option Cell := do
  let c ← cfg.param 44
  let (addrs, untilTime) ← Reader.runExact (do
    if (← Reader.uint 8) != 0 then Reader.fail
    return (← Reader.hashmapE, ← Reader.uint 32)) c
  if untilTime ≤ now then none else addrs

/-- `Config::get_burning_config().blackhole_addr` (parameter 5). -/
def blackholeAddr (cfg : Config) : Option BitString := do
  let c ← cfg.param 5
  let (addr, _) ← Reader.runExact (do
    if (← Reader.uint 8) != 1 then Reader.fail
    let a ← Reader.maybe (Reader.bits 256)
    let num ← Reader.uint 32
    let denom ← Reader.uint 32
    if num > denom ∨ denom < 1 then Reader.fail
    return (a, num)) c
  addr

/-- `Config::get_precompiled_contracts_config().list` (parameter 45). -/
def precompiledList (cfg : Config) : Option Cell := do
  let c ← cfg.param 45
  let l ← Reader.runExact (do
    if (← Reader.uint 8) != 0xc0 then Reader.fail
    Reader.hashmapE) c
  l

/-- `Config::is_special_smartcontract`: in parameter 31 or the configuration address. -/
def isSpecialSmc (cfg : Config) (addr : BitString) : Bool :=
  (dictGet cfg.specialSmc addr).isSome || addr == cfg.configAddr

/-- `Config::has_capability`. -/
def hasCapability (cfg : Config) (cap : Nat) : Bool := cfg.capabilities &&& cap != 0

end Config

end TvmLean.Tx
