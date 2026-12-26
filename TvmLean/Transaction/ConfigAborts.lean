import TvmLean.Transaction.Config
import TvmLean.Transaction.Message

/-!
# Configurations the transaction emulator aborts on

`block::Config` reads the configuration with `vm::Dictionary` and `vm::load_cell_slice`, which throw a `vm::VmError` on a
malformed dictionary, on a value that is not exactly one reference and on a special cell; nothing in the emulator catches it
(`transaction_emulator_create` calls `decode_config`, emulator-extern.cpp:69-97, `emulate_transaction` calls
`fetch_config_params`, outside any `try`), and the process dies. The network has no such configuration. Here is where that
happens, in the order in which C++ reads the parameters: what C++ answers with an error instead (`Config.decode`, the readers
of `Config.lean`) comes first if it is read first.
-/

namespace TvmLean.Tx

/-- How a read of the configuration ends: well, with an error the emulator returns, with an exception nothing catches. -/
inductive ConfigRead where
  | ok
  | error
  | aborts
  deriving DecidableEq, Repr

namespace ConfigRead

/-- `a`, then `b` if `a` is well. -/
def andThen (a : ConfigRead) (b : Unit → ConfigRead) : ConfigRead :=
  match a with
  | .ok => b ()
  | r => r

/-- An error unless `x`. -/
def check (x : Bool) : ConfigRead := if x then .ok else .error

/-- `Dictionary::check_for_each(f)` (dict.cpp:2264-2308) on a dictionary with `n`-bit keys: stops with an error at the first
value `f` refuses; throws at a node that is not one (`LabelParser::validate_ext`, 341-348). -/
def forEach (f : BitString → Slice → Bool) : Nat → Cell → Nat → BitString → ConfigRead
  | 0, _, _, _ => .aborts
  | fuel + 1, c, n, pfx =>
    match parseDictLabel c n with
    | .error _ => .aborts
    | .ok lbl =>
      let key := pfx ++ dictLabelBits lbl
      let rest := lbl.remainder.advanceBits lbl.storedBits
      if lbl.len = n then check (f key rest)
      else if rest.bitsRemaining != 0 || rest.refsRemaining != 2 then .aborts
      else (forEach f fuel rest.cell.refs[rest.refPos]! (n - lbl.len - 1) (key.push false)).andThen fun _ =>
        forEach f fuel rest.cell.refs[rest.refPos + 1]! (n - lbl.len - 1) (key.push true)

end ConfigRead

/-- `tlb::unpack` of an existing account into the generated record (`block::gen::Account::Record_account`, emulator-extern.cpp:149,
247), before `Account::unpack` looks at it: the parts are only skipped, so an amount may have leading zero bytes, data may follow
the record, and every tag of `StorageExtraInfo` but `000` counts as `storage_extra_info` (`CellSlice::bselect`). -/
def Reader.accountRecord : Reader Unit := do
  if !(← Reader.bool) then Reader.fail
  let _ ← Reader.msgAddressInt
  let _ ← Reader.varUInt 7
  let _ ← Reader.varUInt 7
  if (← Reader.uint 3) != 0 then
    let _ ← Reader.bits 256
  let _ ← Reader.uint 32
  let _ ← Reader.maybe Reader.grams
  let _ ← Reader.uint 64
  let _ ← Reader.currencies
  if ← Reader.bool then
    let _ ← Account.Reader.stateInit
  else if ← Reader.bool then
    let _ ← Reader.bits 256

namespace Config

/-- `get_config_param(n)` (`Dictionary::lookup_ref`, dict.cpp:447-487), then `k` on the parameter, `absent` without it. -/
def readParam (root : Cell) (n : Nat) (absent : ConfigRead) (k : Cell → ConfigRead) : ConfigRead :=
  match dictLookup (some root) (natToBits n 32) with
  | .error _ => .aborts
  | .ok none => absent
  | .ok (some v) => if v.bitsRemaining == 0 && v.refsRemaining == 1 then k v.cell.refs[v.refPos]! else .aborts

/-- `load_cell_slice` of the parameter: it throws on a special cell. -/
def loadParam (k : Cell → ConfigRead) (c : Cell) : ConfigRead := if c.special then .aborts else k c

/-- `vm::Dictionary(load_cell_slice_ref(c), n)`: exactly a `HashmapE` (`DictionaryBase::validate`, dict.cpp:128-154), its
root given to `k`. -/
def dictParam (k : Option Cell → ConfigRead) : Cell → ConfigRead :=
  loadParam fun c =>
    if c.bits.size != 1 || c.refs.size != (if c.bits[0]! then 1 else 0) then .aborts else k c.refs[0]?

/-- `decode_config` (emulator-extern.cpp:69-91) and `Config::unpack` (mc-config.cpp:246-299): parameters 0, 31, 12, 8. -/
def decodeRead (root : Cell) : ConfigRead :=
  (readParam root 0 .error (loadParam fun c => .check (c.bits.size == 256))).andThen fun _ =>
  (readParam root 31 .ok (dictParam fun _ => .ok)).andThen fun _ =>
  (readParam root 12 .ok (dictParam fun
    | none => .ok
    | some c => ConfigRead.forEach (fun key v => bitsToNat key != 2 ^ 31 && (WorkchainInfo.read v).isSome) 33 c 32 #[])).andThen
  fun _ => readParam root 8 .ok fun _ => .ok

/-- The parameters `fetch_config_params` reads (transaction.cpp:4267-4370), in its order, for an account of the masterchain
(`mc`) or not. -/
def fetchRead (cfg : Config) (mc : Bool) : ConfigRead :=
  let p := readParam cfg.root
  let anyCell (_ : Cell) : ConfigRead := .ok
  (p 9 .ok anyCell).andThen fun _ =>
  (p 18 .error fun c => ConfigRead.forEach StoragePrices.validAt 33 c 32 #[]).andThen fun _ =>
  (p 43 .ok (loadParam fun _ => .check cfg.sizeLimits.isSome)).andThen fun _ =>
  (p (if mc then 20 else 21) .error (loadParam fun _ => .check (cfg.gasPrices mc).isSome)).andThen fun _ =>
  (p 20 .error (loadParam fun _ => .check cfg.mcGasPricesValid)).andThen fun _ =>
  -- `get_unpacked_config_tuple` (mc-config.cpp:2140-2174)
  (if cfg.globalVersion ≥ 6 then
      [19, 20, 21, 24, 25, 43].foldl (fun (r : ConfigRead) n => r.andThen fun _ => p n .ok (loadParam anyCell)) .ok
    else .ok).andThen fun _ =>
  (p 44 .ok anyCell).andThen fun _ =>
  (p 45 .ok anyCell).andThen fun _ =>
  (p 24 .error fun _ => .check (cfg.msgPrices true).isSome).andThen fun _ =>
  (p 25 .error fun _ => .check (cfg.msgPrices false).isSome).andThen fun _ =>
  (p 5 .ok anyCell).andThen fun _ =>
  p 14 .ok anyCell

/-- Whether creating the emulator with the configuration `root` aborts. -/
def decodeAborts (root : Cell) : Bool := decodeRead root == .aborts

/-- Whether the emulator aborts reading the configuration for the account at `(wc, addr)`, in the cell `acc`: looking up the
address in parameter 31 (`is_special_smartcontract`, only in the masterchain, emulator-extern.cpp:169, 263), unless the account
exists and cannot be unpacked (149, 247: an error before that), then, if the account can be read (`accountOk`), in
`fetch_config_params`. -/
def fetchAborts (cfg : Config) (wc : Int) (addr : BitString) (acc : Cell) (accountOk : Bool) : Bool :=
  (wc == -1 && (!(acc.bits[0]?.getD false) || (Reader.run Reader.accountRecord acc).isSome) &&
      (match dictLookup cfg.specialSmc addr with | .error _ => true | .ok _ => false)) ||
    (accountOk && cfg.fetchRead (wc == -1) == .aborts)

end Config

end TvmLean.Tx
