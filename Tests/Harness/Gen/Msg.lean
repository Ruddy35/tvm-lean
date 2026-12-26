import Tests.Harness.Registry
import Tests.Harness.Gen.VmCore
import Tests.Harness.Gen.CellDepth

/-!
Oracle cases for the action instructions (C++ `tonops.cpp`: SENDRAWMSG, SENDMSG, RAWRESERVE{X},
SETCODE, SETLIBCODE, CHANGELIB). They append output actions to `c5`; the oracle compares the `c5`
hash with C++, so the exact serialization of every action is checked, together with exit code,
gas and stack. Messages are serialized by hand per `block.tlb` (internal to basechain and
masterchain, body inline or in a reference, large value; external outbound; malformed cells).
-/

namespace Tests.Gen.Msg

open TvmLean

private def iv (n : Int) : Value := .int (.num n)

/-- Grams (VarUInteger 16): 4-bit byte length, then the value. -/
private def grams (g : Nat) : BitString :=
  let len := (Nat.log2 g + 8) / 8
  let len := if g = 0 then 0 else len
  natToBits len 4 ++ natToBits g (8 * len)

private def addrStd (wc : Nat) (h : Nat) : BitString :=
  natToBits 0b10 2 ++ #[false] ++ natToBits wc 8 ++ natToBits h 256

/-- int_msg_info$0 ihr_disabled bounce bounced src dest value ihr_fee fwd_fee created_lt created_at,
then no init and the body (inline empty, or in a reference). -/
private def intMsg (wc : Nat) (value : Nat) (bodyRef : Option Cell) : Cell :=
  let hdr := #[false, true, true, false] ++ natToBits 0 2 ++ addrStd wc 0x1234 ++ grams value ++ #[false] ++
    grams 0 ++ grams 0 ++ natToBits 0 64 ++ natToBits 0 32 ++ #[false]
  match bodyRef with
  | none => Cell.mkOrdinary (hdr ++ #[false]) #[]
  | some b => Cell.mkOrdinary (hdr ++ #[true]) #[b]

/-- ext_out_msg_info$11 src:addr_none dest:addr_none created_lt created_at, no init, empty body. -/
private def extOutMsg : Cell :=
  Cell.mkOrdinary (natToBits 0b11 2 ++ natToBits 0 2 ++ natToBits 0 2 ++ natToBits 0 64 ++ natToBits 0 32 ++
    #[false, false]) #[]

private def body : Cell := Cell.mkOrdinary (natToBits 0xdeadbeef 32) #[]

/-- Message cells. -/
def msgPool : Array Cell :=
  #[ intMsg 0 100 none, intMsg 255 1000000000 none, intMsg 0 (2 ^ 100) (some body), extOutMsg,
     Cell.empty, Cell.mkOrdinary (natToBits 0x5a 8) #[] ]

private def cross (suite : String) (i : Instr) (stacks : Array (Array Value)) : Array OracleCase := Id.run do
  let mut out : Array OracleCase := #[]
  for k in [0:stacks.size] do
    out := out.push
      { name := s!"oracle/stack{k}", instr := { name := suite }, program := #[i], initStack := stacks[k]! }
  return out

private def env (o : TonEnvInstr) : Instr := .tonEnvOp o

private def msgModeStacks (modes : Array Int) : Array (Array Value) :=
  (msgPool.flatMap (fun c => modes.map (fun m => #[.cell c, iv m]))) ++
    #[#[.null, iv 0], #[.cell (msgPool[0]!)], #[]]

/-! ### SENDMSG: messages and parameters the coverage run did not reach (`exec_send_message`)

Messages with a StateInit (inline, or moved into a reference when the root would overflow, or a
reference already), bodies inline, in a reference or moved into one (more than 1023 bits or 4
references in the root), extra currencies (their dictionary is not counted, global version >= 10),
a masterchain destination, a user `fwd_fee` (taken as a minimum below version 14), repeated
subtrees (counted once) and an external message. Parameters: `MYADDR` in the masterchain or not a
slice, `BALANCE` and `INCOMINGVALUE` not tuples or without an integer, the forwarding prices
(unpacked config 4 and 5) missing or malformed, the size limits (unpacked config 6) malformed or
limiting the counted cells to 2. -/

private def tup (xs : Array Value) : Value := .tuple xs
private def sl (bits : BitString) : Value := .slice (Slice.ofCell (Cell.mkOrdinary bits #[]))

/-- msg_forward_prices#ea lump_price bit_price cell_price ihr_price_factor first_frac next_frac -/
private def fwdPrices (lump bit cell : Nat) : Value :=
  sl (natToBits 0xea 8 ++ natToBits lump 64 ++ natToBits bit 64 ++ natToBits cell 64 ++ natToBits 98304 32 ++
    natToBits 21845 16 ++ natToBits 21845 16)

/-- `msg_forward_prices#ea` with the IHR factor `ihr`. -/
private def fwdPricesI (lump bit cell ihr : Nat) : Value :=
  sl (natToBits 0xea 8 ++ natToBits lump 64 ++ natToBits bit 64 ++ natToBits cell 64 ++ natToBits ihr 32 ++
    natToBits 21845 16 ++ natToBits 21845 16)

/-- size_limits_config#01 with `max_msg_cells` cells. -/
private def sizeLimitsBits (maxCells : Nat) : BitString :=
  natToBits 1 8 ++ natToBits 65535 32 ++ natToBits maxCells 32 ++ natToBits 1000 32 ++ natToBits 512 16 ++
    natToBits 65535 32 ++ natToBits 512 16

private def sizeLimits (maxCells : Nat) : Value := sl (sizeLimitsBits maxCells)

private def unpackedConfig (mcPrices prices limits : Value) : Value :=
  tup #[.null, .null, .null, .null, mcPrices, prices, limits]

private def goodConfig : Value :=
  unpackedConfig (fwdPrices 10000000 655360000 65536000000) (fwdPrices 400000 26214400 2621440000) .null

/-- The parameter tuple: `Tests.Gen.TonEnv.params`-like, with what SENDMSG reads. -/
private def sendParams (myAddr balance incoming config : Value) : Array Value :=
  (Array.range 18).map fun i =>
    match i with
    | 0 => iv 0x076ef1ea
    | 7 => balance
    | 8 => myAddr
    | 11 => incoming
    | 14 => config
    | _ => .null

private def myAddrBase : Value := .slice (Slice.ofCell (Cell.mkOrdinary (addrStd 0 0x99) #[]))
private def myAddrMc : Value := .slice (Slice.ofCell (Cell.mkOrdinary (addrStd 255 0x99) #[]))
private def bal : Value := tup #[iv 5000000000, .null]

private def sendC7 (myAddr : Value := myAddrBase) (balance : Value := bal) (incoming : Value := bal)
    (config : Value := goodConfig) : Array Value :=
  #[tup (sendParams myAddr balance incoming config)]

/-- `sendC7` with the parameter tuple padded to `n` entries (nulls). -/
private def sendC7Long (n : Nat) (config : Value := goodConfig) : Array Value :=
  #[tup (sendParams myAddrBase bal bal config ++ Array.replicate (n - 18) .null)]

/-- The unpacked config `goodConfig` padded to `n` entries (nulls). -/
private def configLong (n : Nat) : Value :=
  tup (#[.null, .null, .null, .null, fwdPrices 10000000 655360000 65536000000, fwdPrices 400000 26214400 2621440000,
    .null] ++ Array.replicate (n - 7) .null)

private def sendC7Pool : Array (String × Array Value) :=
  #[ ("base", sendC7),
     -- a parameter tuple and an unpacked config of 255 entries are read (`get_param`,
     -- `get_unpacked_config_tuple`: `as_tuple_range(255)`, tonops.cpp:121-142)
     ("params-255", sendC7Long 255),
     ("config-255", sendC7 (config := configLong 255)),
     -- forwarding prices near 2^64: the fees are `td::uint64`s, modulo 2^64 (tonops.cpp:2264-2276):
     -- a lump price of 2^63 + 5; 2^64 - 1 and 1 per cell (wraps with a cell counted); before version
     -- 11 the IHR fee (a message with IHR) the low 64 bits of `fwd * ihr_factor >> 16`
     ("prices-high", sendC7 (config := unpackedConfig (fwdPrices 1 2 3) (fwdPricesI (2 ^ 63 + 5) 0 0 98304) .null)),
     ("prices-wrap", sendC7 (config := unpackedConfig (fwdPrices 1 2 3) (fwdPricesI (2 ^ 64 - 1) 0 65536 98304) .null)),
     ("prices-ihr-wrap", sendC7 (config := unpackedConfig (fwdPrices 1 2 3)
        (fwdPricesI (2 ^ 48 + 2 ^ 16 + 1) 0 0 (2 ^ 32 - 1)) .null)),
     ("mc-myaddr", sendC7 (myAddr := myAddrMc)),
     ("limits-2-cells", sendC7 (config := unpackedConfig (fwdPrices 1 2 3) (fwdPrices 400000 26214400 2621440000)
        (sizeLimits 2))) ]

private def sendC7Errors : Array (String × Array Value) :=
  #[ ("myaddr-null", sendC7 (myAddr := .null)),
     ("balance-null", sendC7 (balance := .null)),
     ("balance-no-int", sendC7 (balance := tup #[.null, .null])),
     ("incoming-null", sendC7 (incoming := .null)),
     ("incoming-no-int", sendC7 (incoming := tup #[.null])),
     ("prices-null", sendC7 (config := unpackedConfig .null .null .null)),
     ("prices-malformed", sendC7 (config := unpackedConfig (sl (natToBits 0xeb 8)) (sl (natToBits 0xea 8 ++ natToBits 1 40)) .null)),
     ("limits-malformed", sendC7 (config := unpackedConfig (fwdPrices 1 2 3) (fwdPrices 1 2 3) (sl (natToBits 4 8)))),
     ("limits-v1-truncated", sendC7 (config := unpackedConfig (fwdPrices 1 2 3) (fwdPrices 1 2 3)
        (sl (natToBits 1 8 ++ natToBits 65535 32 ++ natToBits 2 32)))),
     ("limits-v1-trailing", sendC7 (config := unpackedConfig (fwdPrices 1 2 3) (fwdPrices 1 2 3)
        (sl (sizeLimitsBits 2 ++ #[true])))),
     ("config-short", sendC7 (config := tup #[.null, .null, .null, .null, fwdPrices 1 2 3, fwdPrices 1 2 3])),
     ("config-5", sendC7 (config := tup #[.null, .null, .null, .null, fwdPrices 1 2 3])),
     ("config-not-tuple", sendC7 (config := iv 5)),
     -- of 256 entries: type_chk (`get_param(st, 8)`, tonops.cpp:2138; `get_unpacked_config_tuple`,
     -- 2188, from version 6)
     ("params-256", sendC7Long 256),
     ("config-256", sendC7 (config := configLong 256)) ]

/-- Size limits that apply (counted cells limited to 2): v1, v2 with and without
`max_transaction_library_loads`, v3; and values that are not slices (the defaults apply). -/
private def sendC7Limits : Array (String × Array Value) :=
  let v2 (loads : Bool) : BitString :=
    natToBits 2 8 ++ (sizeLimitsBits 2).extract 8 168 ++ natToBits 100 32 ++ natToBits 200 32 ++ natToBits 300 32 ++
      natToBits 400 32 ++ natToBits 500 32 ++ natToBits 8 8 ++ natToBits 600 32 ++
      (if loads then #[true] ++ natToBits 7 32 else #[false])
  let v3 : BitString := natToBits 3 8 ++ (v2 true).extract 8 (v2 true).size ++ natToBits 1000 32 ++ natToBits 2000 32
  let cfg (l : Value) : Array Value := sendC7 (config := unpackedConfig (fwdPrices 1 2 3) (fwdPrices 400000 26214400 2621440000) l)
  #[("limits-v2", cfg (sl (v2 false))), ("limits-v2-loads", cfg (sl (v2 true))), ("limits-v3", cfg (sl v3)),
    ("limits-int", cfg (iv 2)), ("limits-cell", cfg (.cell (Cell.mkOrdinary (sizeLimitsBits 2) #[]))),
    ("limits-tuple", cfg (tup #[]))]

/-- `extra_currencies` dictionary with one entry (HashmapE 32 (VarUInteger 32)). -/
private def extraDict : Cell :=
  match dictSetSliceWithCells none (natToBits 7 32) (Slice.ofCell (Cell.mkOrdinary (natToBits 1 5 ++ natToBits 100 8) #[])) .set with
  | .ok (some r, _, _, _) => r
  | _ => Cell.empty

/-- An internal message: header (src addr_none), then the StateInit and the body, each `(inline bits,
refs)` or in a reference (`init := some (true, c)`). -/
private def intMsgWith (wc : Nat) (value : Nat) (extra : Bool) (fwdFee : Nat)
    (init : Option (Bool × BitString × Array Cell)) (bodyRef : Bool) (bodyBits : BitString) (bodyRefs : Array Cell) :
    Cell :=
  let hdr := #[false, true, true, false] ++ natToBits 0 2 ++ addrStd wc 0x1234 ++ grams value ++ #[extra] ++
    grams 0 ++ grams fwdFee ++ natToBits 0 64 ++ natToBits 0 32
  let hdrRefs : Array Cell := if extra then #[extraDict] else #[]
  let (initBits, initRefs) : BitString × Array Cell :=
    match init with
    | none => (#[false], #[])
    | some (false, b, rs) => (#[true, false] ++ b, rs)
    | some (true, b, rs) => (#[true, true], #[Cell.mkOrdinary b rs])
  let (bBits, bRefs) : BitString × Array Cell :=
    if bodyRef then (#[true], #[Cell.mkOrdinary bodyBits bodyRefs]) else (#[false] ++ bodyBits, bodyRefs)
  Cell.mkOrdinary (hdr ++ initBits ++ bBits) (hdrRefs ++ initRefs ++ bRefs)

private def leaf (n : Nat) : Cell := Cell.mkOrdinary (natToBits n 16) #[]

/-- StateInit: no prefix length, special (tick), code and data, no library. -/
private def stateInit : BitString × Array Cell := (#[false, true, true, false, true, true, false], #[leaf 1, leaf 2])

private def sendMsgPool : Array (String × Cell) :=
  #[ ("init-inline", intMsgWith 0 100 false 0 (some (false, stateInit.1, stateInit.2)) false #[] #[]),
     ("init-ref", intMsgWith 0 100 false 0 (some (true, stateInit.1, stateInit.2)) true (natToBits 5 8) #[]),
     -- the root-size check of one part with the other in a reference (msg_root_bits / msg_root_refs,
     -- tonops.cpp:2296-2332)
     ("init-inline-body-ref", intMsgWith 0 100 false 0 (some (false, stateInit.1, stateInit.2)) true (natToBits 5 8) #[]),
     ("init-ref-body-inline", intMsgWith 0 100 false 0 (some (true, stateInit.1, stateInit.2)) false (natToBits 5 8) #[leaf 7]),
     ("body-inline-refs", intMsgWith 0 100 true 0 none false #[] #[leaf 7, leaf 8, leaf 9]),
     ("body-ref", intMsgWith 0 100 false 0 none true (natToBits 0xabcd 16) #[leaf 11]),
     ("extra-currencies", intMsgWith 0 100 true 0 none false (natToBits 3 2) #[]),
     ("mc-dest", intMsgWith 255 100 false 0 none false #[] #[]),
     ("user-fwd-fee", intMsgWith 0 100 false 1000000000 none false #[] #[]),
     -- two references to equal subtrees: counted once
     ("shared-subtrees", intMsgWith 0 100 false 0 none true #[]
        #[Cell.mkOrdinary (natToBits 1 8) #[leaf 12], Cell.mkOrdinary (natToBits 1 8) #[leaf 12]]),
     -- destinations a MessageRelaxed admits but parse_addr_workchain reads differently
     ("dest-var-mc", Cell.mkOrdinary (#[false, true, true, false] ++ natToBits 0 2 ++ natToBits 0b11 2 ++ #[false] ++
        natToBits 100 9 ++ natToBits (2 ^ 32 - 1) 32 ++ natToBits 5 100 ++ grams 100 ++ #[false] ++ grams 0 ++
        grams 0 ++ natToBits 0 64 ++ natToBits 0 32 ++ #[false, false]) #[]),
     ("dest-anycast-mc", Cell.mkOrdinary (#[false, true, true, false] ++ natToBits 0 2 ++ natToBits 0b10 2 ++ #[true] ++
        natToBits 3 5 ++ natToBits 5 3 ++ natToBits 255 8 ++ natToBits 7 256 ++ grams 100 ++ #[false] ++ grams 0 ++
        grams 0 ++ natToBits 0 64 ++ natToBits 0 32 ++ #[false, false]) #[]),
     -- addresses of the wrong kind or an anycast/addr_var source: TL-B decides (invalid -> unknown)
     ("dest-none", Cell.mkOrdinary (#[false, true, true, false] ++ natToBits 0 2 ++ natToBits 0 2 ++ grams 100 ++ #[false] ++
        grams 0 ++ grams 0 ++ natToBits 0 64 ++ natToBits 0 32 ++ #[false, false]) #[]),
     ("dest-anycast-depth0", Cell.mkOrdinary (#[false, true, true, false] ++ natToBits 0 2 ++ natToBits 0b10 2 ++ #[true] ++
        natToBits 0 5 ++ natToBits 0 8 ++ natToBits 7 256 ++ grams 100 ++ #[false] ++ grams 0 ++
        grams 0 ++ natToBits 0 64 ++ natToBits 0 32 ++ #[false, false]) #[]),
     ("src-var", Cell.mkOrdinary (#[false, true, true, false] ++ natToBits 0b11 2 ++ #[false] ++ natToBits 16 9 ++
        natToBits 5 32 ++ natToBits 1 16 ++ addrStd 0 0x1234 ++ grams 100 ++ #[false] ++ grams 0 ++
        grams 0 ++ natToBits 0 64 ++ natToBits 0 32 ++ #[false, false]) #[]),
     ("ext-dest-std", Cell.mkOrdinary (natToBits 0b11 2 ++ natToBits 0 2 ++ addrStd 0 5 ++ natToBits 0 64 ++
        natToBits 0 32 ++ #[false, false]) #[]),
     ("ext-src-anycast", Cell.mkOrdinary (natToBits 0b11 2 ++ natToBits 0b10 2 ++ #[true] ++ natToBits 2 5 ++
        natToBits 3 2 ++ natToBits 0 8 ++ natToBits 9 256 ++ natToBits 0b01 2 ++ natToBits 8 9 ++ natToBits 0x77 8 ++
        natToBits 0 64 ++ natToBits 0 32 ++ #[false, false]) #[]),
     -- a body reference must end the message (type_unpack_cell: empty_ext)
     ("body-ref-trailing", Cell.mkOrdinary (#[false, true, true, false] ++ natToBits 0 2 ++ addrStd 0 0x1234 ++ grams 100 ++
        #[false] ++ grams 0 ++ grams 0 ++ natToBits 0 64 ++ natToBits 0 32 ++ #[false, true, true]) #[leaf 13]),
     ("body-ref-extra-ref", Cell.mkOrdinary (#[false, true, true, false] ++ natToBits 0 2 ++ addrStd 0 0x1234 ++ grams 100 ++
        #[false] ++ grams 0 ++ grams 0 ++ natToBits 0 64 ++ natToBits 0 32 ++ #[false, true]) #[leaf 13, leaf 14]),
     ("ext-out", extOutMsg),
     -- IHR not disabled (ihr_disabled 0): its fee counts before version 11
     ("ihr-enabled", Cell.mkOrdinary (#[false, false, true, false] ++ natToBits 0 2 ++ addrStd 0 0x1234 ++ grams 100 ++
        #[false] ++ grams 0 ++ grams 0 ++ natToBits 0 64 ++ natToBits 0 32 ++ #[false, true]) #[leaf 15]) ]

/-- `MYADDR` slices: parse_addr_workchain (tonops.cpp) does not validate them: an anycast is
skipped only if its depth (5 bits, consumed anyway) is at most 30 and its prefix is there, the
workchain is int8 (addr_std) or int32 after 9 skipped bits (addr_var), and a field cut short
reads as 0; a first bit 0 (or none) is range_chk. -/
private def myAddrPool : Array (String × Value) :=
  let s (b : BitString) : Value := .slice (Slice.ofCell (Cell.mkOrdinary b #[]))
  #[("none", s (natToBits 0 2)), ("extern", s (natToBits 0b01 2 ++ natToBits 8 9 ++ natToBits 0xa5 8)),
    ("empty", s #[]), ("one-bit", s #[true]), ("var-cut", s #[true, true]),
    ("std-anycast-mc", s (natToBits 0b10 2 ++ #[true] ++ natToBits 3 5 ++ natToBits 5 3 ++ natToBits 255 8 ++ natToBits 1 256)),
    ("std-anycast-depth0-mc", s (natToBits 0b10 2 ++ #[true] ++ natToBits 0 5 ++ natToBits 255 8 ++ natToBits 1 256)),
    ("std-anycast-depth31", s (natToBits 0b10 2 ++ #[true] ++ natToBits 31 5 ++ natToBits 255 8)),
    ("std-anycast-cut", s (natToBits 0b10 2 ++ #[true] ++ natToBits 20 5 ++ natToBits 255 8)),
    ("std-wc-cut", s (natToBits 0b10 2 ++ #[false] ++ natToBits 15 4)),
    ("std-mc-only", s (natToBits 0b10 2 ++ #[false] ++ natToBits 255 8)),
    ("var-mc", s (natToBits 0b11 2 ++ #[false] ++ natToBits 64 9 ++ natToBits (2 ^ 32 - 1) 32 ++ natToBits 3 64)),
    ("var-len-cut", s (natToBits 0b11 2 ++ #[false] ++ natToBits 64 5)),
    ("var-wc-cut", s (natToBits 0b11 2 ++ #[false] ++ natToBits 64 9 ++ natToBits 255 8))]

/-- Inline bodies of `n` bits, with and without an inline StateInit: the message cell holds them, but
the root SENDMSG prices (`MYADDR` instead of addr_none, the fees written) may exceed 1023 bits, and
then the StateInit and/or the body move into references. The lengths cross both thresholds. -/
private def movingMsgs : Array (String × Cell) :=
  ((List.range 15).map (fun k => 560 + 5 * k)).toArray.flatMap fun n =>
    #[(s!"body{n}", intMsgWith 0 100 false 0 none false (natToBits 0x5a5 n) #[leaf 6]),
      (s!"init-body{n}", intMsgWith 0 100 false 0 (some (false, stateInit.1, stateInit.2)) false
        (natToBits 0x5a5 (n - 9)) #[leaf 6]),
      (s!"initref-body{n}", intMsgWith 0 100 false 0 (some (true, stateInit.1, stateInit.2)) false
        (natToBits 0x5a5 (n - 2)) #[leaf 6])]

/-- Prices under which the forward fee grows by a byte when the StateInit moves into a reference:
only cells cost, 255 each (`cell_price` 255·2^16), `first_frac` 0. With a StateInit of 12 bits and no
references, the StateInit moves for a body of 354 bits and more, and the body then moves too for 358
bits and more: `msg_root_bits` reads the fee after the StateInit's move (tonops.cpp:2296-2347; 8 bits
fewer with the fee before it). -/
private def feeGrowsC7 : Array Value :=
  let prices : Value := sl (natToBits 0xea 8 ++ natToBits 0 64 ++ natToBits 0 64 ++ natToBits (255 * 65536) 64 ++
    natToBits 98304 32 ++ natToBits 0 16 ++ natToBits 0 16)
  sendC7 (config := unpackedConfig prices prices .null)

private def feeGrowsMsgs : Array (String × Cell) :=
  let init12 : BitString := #[true] ++ natToBits 0 5 ++ #[true] ++ natToBits 0 2 ++ #[false, false, false]
  (#[353, 354, 357, 358, 365, 366] : Array Nat).map fun b =>
    (s!"init12-body{b}", intMsgWith 0 100 false 0 (some (false, init12, #[])) false (natToBits 0x5a5 b) #[])

/-- Messages with four references in the root (or three), of which the StateInit has up to three (a library) and the body the rest,
without extra currencies. Below version 10 the modes 64 and 128 add the reference of the extra currencies of the balance (or of the
incoming value) to the root SENDMSG prices: then there are five, and the StateInit, then the body move into references
(`msg_root_refs`, tonops.cpp:2314-2347). -/
private def fourRefsMsgs : Array (String × Cell) :=
  let init3 : BitString × Array Cell := (#[false, true, true, false, true, true, true], #[leaf 1, leaf 2, leaf 3])
  let init3' := (false, init3.1, init3.2)
  #[("init3-bodyref", intMsgWith 0 100 false 0 (some init3') true (natToBits 5 8) #[leaf 4]),
    ("init3-body1", intMsgWith 0 100 false 0 (some init3') false (natToBits 5 8) #[leaf 4]),
    ("init3", intMsgWith 0 100 false 0 (some init3') false (natToBits 5 8) #[]),
    ("init2-body2", intMsgWith 0 100 false 0 (some (false, stateInit.1, stateInit.2)) false (natToBits 5 8) #[leaf 4, leaf 5]),
    ("initref-body3", intMsgWith 0 100 false 0 (some (true, init3.1, init3.2)) false (natToBits 5 8) #[leaf 4, leaf 5, leaf 6]),
    ("body4", intMsgWith 0 100 false 0 none false (natToBits 5 8) #[leaf 4, leaf 5, leaf 6, leaf 7]),
    ("body3-extra", intMsgWith 0 100 true 0 none false (natToBits 5 8) #[leaf 4, leaf 5, leaf 6]),
    ("init3-extra", intMsgWith 0 100 true 0 (some init3') false (natToBits 5 8) #[])]

private def sendMsgCoverageCases (suite : String) : Array OracleCase := Id.run do
  let mut out : Array OracleCase := #[]
  for (ml, m) in fourRefsMsgs do
    for (bl, b, i) in #[("balance", tup #[iv 5000000000, .cell extraDict], bal), ("incoming", bal, tup #[iv 7, .cell extraDict]), ("none", bal, bal)] do
      for mode in (#[0, 64, 128] : Array Int) do
        out := out.push
          { name := s!"oracle/cov/four-refs/{ml}/{bl}/mode{mode}", instr := { name := suite }, program := #[env .sendMsg],
            initStack := #[.cell m, iv (mode + 1024)], initC7 := sendC7 (balance := b) (incoming := i) }
  for (ml, m) in feeGrowsMsgs do
    out := out.push
      { name := s!"oracle/cov/moves-fee-grows/{ml}", instr := { name := suite }, program := #[env .sendMsg],
        initStack := #[.cell m, iv 1024], initC7 := feeGrowsC7 }
  for (ml, m) in movingMsgs do
    for (cl, c7) in #[("base", sendC7), ("mc-myaddr", sendC7 (myAddr := myAddrMc))] do
      out := out.push
        { name := s!"oracle/cov/moves/{cl}/{ml}", instr := { name := suite }, program := #[env .sendMsg],
          initStack := #[.cell m, iv 1024], initC7 := c7 }
  for (cl, c7) in sendC7Pool ++ sendC7Limits do
    for (ml, m) in sendMsgPool do
      for mode in (#[0, 64, 128, 1024] : Array Int) do
        out := out.push
          { name := s!"oracle/cov/{cl}/{ml}/mode{mode}", instr := { name := suite }, program := #[env .sendMsg],
            initStack := #[.cell m, iv mode], initC7 := c7 }
  for (al, a) in myAddrPool do
    for (ml, m) in #[sendMsgPool[0]!, sendMsgPool[sendMsgPool.size - 1]!] do
      out := out.push
        { name := s!"oracle/cov/myaddr-{al}/{ml}", instr := { name := suite }, program := #[env .sendMsg],
          initStack := #[.cell m, iv 0], initC7 := sendC7 (myAddr := a) }
  for (cl, c7) in sendC7Errors do
    for mode in (#[0, 64, 128] : Array Int) do
      out := out.push
        { name := s!"oracle/cov/{cl}/mode{mode}", instr := { name := suite }, program := #[env .sendMsg],
          initStack := #[.cell (sendMsgPool[0]!).2, iv mode], initC7 := c7 }
  return out

/-- Exotic message cells. C++ loads the message cell twice, both times by `load_cell_slice_impl`
(cells/CellSlice.cpp): `tlb::type_unpack_cell` and `load_cell_slice(msg_cell)` before the cells
are counted. A library cell is replaced by the root of its library: the root is parsed and the
cells below it counted, the action keeps the library cell. A missing library, a library cell
whose library is a library cell, a pruned branch and a Merkle proof are cell_und. -/
private def libMsgCases (suite : String) : Array OracleCase := Id.run do
  let lib := Tests.Gen.VmCore.libCell
  let mk (name : String) (msg : Cell) (libs : Array Cell) (mode : Int) : OracleCase :=
    { name := s!"oracle/cov/lib-msg/{name}/mode{mode}", instr := { name := suite }, program := #[env .sendMsg],
      initStack := #[.cell msg, iv mode], initC7 := sendC7,
      initLibraries := if libs.isEmpty then #[] else #[Tests.Gen.VmCore.libCollection libs] }
  let mut out : Array OracleCase := #[]
  for (ml, m) in sendMsgPool do
    for mode in (#[0, 1024] : Array Int) do
      out := out.push (mk s!"hit/{ml}" (lib m) #[m] mode)
  let m := (sendMsgPool[0]!).2
  let others : Array (String × Cell × Array Cell) :=
    #[("miss", lib m, #[]), ("recursive", lib (lib m), #[lib m, m]), ("not-a-message", lib (leaf 3), #[leaf 3]),
      ("pruned", Tests.Gen.VmCore.pruned, #[]), ("merkle-proof", Tests.Gen.VmCore.merkleProof m, #[]),
      -- exotic cells below the root are counted as they are (`VmStorageStat::add_storage`:
      -- `load_cell_slice_special`, charged, not resolved); a pruned branch makes the message level 1
      ("child-lib", intMsgWith 0 100 false 0 none false #[] #[lib (leaf 4)], #[leaf 4]),
      ("child-pruned", intMsgWith 0 100 false 0 none false #[] #[Tests.Gen.VmCore.pruned], #[]),
      ("child-merkle", intMsgWith 0 100 false 0 none true #[] #[Tests.Gen.VmCore.merkleProof (leaf 5), leaf 5], #[])]
  for (n, c, libs) in others do
    for mode in (#[0, 1024] : Array Int) do
      out := out.push (mk n c libs mode)
  return out

/-- The output action of SENDMSG refers to `c5` and to the message: C++ `DataCell::create`
(`cells/DataCell.cpp:78`) rejects it when one of them is 1024 deep (cell_ov after the creation is
charged); mode 1024 creates no action. `c5` is set by `POP c5`. -/
private def depthMsgCases (suite : String) : Array OracleCase := Id.run do
  let chain := Tests.Gen.CellDepth.chain
  let mut out : Array OracleCase := #[]
  for d in [1023, 1024] do
    for mode in ([0, 1024] : List Int) do
      out := out.push
        { name := s!"oracle/depth/c5-chain{d}/mode{mode}", instr := { name := suite },
          program := #[.popCtr 5, env .sendMsg], initStack := #[.cell (sendMsgPool[0]!).2, iv mode, .cell (chain d)],
          initC7 := sendC7 }
      -- the body reference is `d - 1` deep, the message `d`
      out := out.push
        { name := s!"oracle/depth/msg-depth{d}/mode{mode}", instr := { name := suite }, program := #[env .sendMsg],
          initStack := #[.cell (intMsgWith 0 100 false 0 none true #[] #[chain (d - 2)]), iv mode], initC7 := sendC7 }
  return out

/-- `Grams` written in `len` bytes, more than `g` needs: a zero leading byte. The message is valid as
TL-B (the generated unpacker skips the field), but `t_Grams.as_integer` reads no integer
(block-parse.cpp:320-323): the value makes it an "invalid message" (tonops.cpp:2165), a fee of the
user counts as 0 (tonops.cpp:2169-2182; it matters before version 14, the IHR fee before 11). -/
private def gramsPadded (g len : Nat) : BitString := natToBits len 4 ++ natToBits g (8 * len)

private def paddedMsg (value ihrFee fwdFee : BitString) (ihrDisabled : Bool := true) : Cell :=
  Cell.mkOrdinary (#[false, ihrDisabled, true, false] ++ natToBits 0 2 ++ addrStd 0 0x1234 ++ value ++ #[false] ++
    ihrFee ++ fwdFee ++ natToBits 0 64 ++ natToBits 0 32 ++ #[false, false]) #[]

private def paddedMsgs : Array (String × Cell) :=
  let z := grams 0
  #[("canonical", paddedMsg (grams 1000) z z), ("value", paddedMsg (gramsPadded 1000 3) z z),
    ("value-zero", paddedMsg (gramsPadded 0 1) z z), ("value-zero15", paddedMsg (gramsPadded 0 15) z z),
    ("value-max", paddedMsg (gramsPadded (2 ^ 112 - 1) 15) z z), ("value-full", paddedMsg (gramsPadded (2 ^ 112) 15) z z),
    ("fwd-fee-canonical", paddedMsg (grams 1000) z (grams 5000000)),
    ("fwd-fee", paddedMsg (grams 1000) z (gramsPadded 5000000 4)),
    ("ihr-fee-canonical", paddedMsg (grams 1000) (grams 5000000) z false),
    ("ihr-fee", paddedMsg (grams 1000) (gramsPadded 5000000 4) z false),
    ("ihr-fee-disabled", paddedMsg (grams 1000) (gramsPadded 5000000 4) z),
    -- the header `10` of an external message: skipped as `11`, refused by `csr_unpack` after `MYADDR`
    ("ext-tag10", Cell.mkOrdinary (natToBits 0b10 2 ++ natToBits 0 2 ++ natToBits 0 2 ++ natToBits 0 64 ++
      natToBits 0 32 ++ #[false, false]) #[]),
    ("ext-tag10-cut", Cell.mkOrdinary (natToBits 0b10 2 ++ natToBits 0 2 ++ natToBits 0 2 ++ natToBits 0 64) #[]),
    ("ext-tag11", extOutMsg)]

/-- With the parameters of `sendC7`, and with a parameter that is wrong too: `MYADDR` is checked before
the value (tonops.cpp:2138-2141, 2165), its workchain, the prices, the size limits and the balance after
it, so the exception tells which came first. -/
private def paddedCases (suite : String) : Array OracleCase :=
  (#[("base", sendC7)] ++ sendC7Errors ++ #[("myaddr-none", sendC7 (myAddr := sl (natToBits 0 2)))]).flatMap
    fun (cl, c7) => paddedMsgs.flatMap fun (ml, m) => (#[0, 64, 128, 1024] : Array Int).map fun mode =>
      { name := s!"oracle/padded-grams/{cl}/{ml}/mode{mode}", instr := { name := suite }, program := #[env .sendMsg],
        initStack := #[.cell m, iv mode], initC7 := c7 }

/-- `BALANCE` and `INCOMINGVALUE` a contract may have put in `c7` (tonops.cpp:2229-2256): the first
entry is taken `as_int()`, so a negative number is an integer whose size does not fit a message root
(`bit_size(false)` is 0x7fffffff, bigint.hpp:1758-1816: the StateInit and the body move into
references), an empty tuple is range_chk (`tuple_index`), and numbers of up to 257 bits count with
their size. -/
private def balancePool : Array (String × Value) :=
  #[("empty", tup #[]), ("one-entry", tup #[iv 5]), ("zero", tup #[iv 0, .null]), ("neg", tup #[iv (-1), .null]),
    ("neg-small", tup #[iv (-100), .null]), ("neg-99", tup #[iv (-99), .null]), ("min", tup #[iv (-(2 ^ 256)), .null]),
    ("max", tup #[iv (2 ^ 256 - 1), .null]), ("2^120", tup #[iv (2 ^ 120), .null]),
    ("cell-first", tup #[.cell (leaf 1), .null]), ("extra-cell", tup #[iv 5, .cell extraDict]),
    ("extra-int", tup #[iv 5, iv 6])]

private def balanceCases (suite : String) : Array OracleCase := Id.run do
  let mut out : Array OracleCase := #[]
  let msgs := sendMsgPool.extract 0 6 ++ #[("body-900", intMsgWith 0 100 false 0 none false (natToBits 0x5a5 400) #[leaf 6])]
  for (bl, b) in balancePool do
    for (ml, m) in msgs do
      for (mode, c7) in (#[(1024 + 128, sendC7 (balance := b)), (1024 + 64, sendC7 (incoming := b)),
          (1024 + 192, sendC7 (balance := b) (incoming := b))] : Array (Int × Array Value)) do
        out := out.push
          { name := s!"oracle/c7-balance/{bl}/{ml}/mode{mode}", instr := { name := suite }, program := #[env .sendMsg],
            initStack := #[.cell m, iv mode], initC7 := c7 }
  -- a NaN balance: the program makes the tuple, and `c7` from it
  let nanC7 (idx : Nat) : Array Instr :=
    #[.pushCtr 7, .tupleOp (.index 0), .pushInt .nan, .tupleOp (.mktuple 1),
      .tupleOp (.setIndex idx), .tupleOp (.mktuple 1), .popCtr 7]
  for (ml, m) in msgs do
    for (mode, idx) in (#[(1024 + 128, 7), (1024 + 64, 11)] : Array (Int × Nat)) do
      out := out.push
        { name := s!"oracle/c7-balance/nan/{ml}/mode{mode}", instr := { name := suite },
          program := nanC7 idx ++ #[env .sendMsg], initStack := #[.cell m, iv mode], initC7 := sendC7 }
  return out

/-- Oracle cases of the suite named `suite`. -/
def casesFor (suite : String) : Array OracleCase :=
  match suite with
  | "SENDRAWMSG" => cross suite (env .sendRawMsg) (msgModeStacks #[0, 1, 2, 64, 128, 130, 255, 256, -1])
  | "SENDMSG" => cross suite (env .sendMsg) (msgModeStacks #[0, 1, 64, 128, 1024, 1025, 255, 256, -1]) ++
      sendMsgCoverageCases suite ++ libMsgCases suite ++ depthMsgCases suite ++ paddedCases suite ++ balanceCases suite
  | "RAWRESERVE" => cross suite (env .rawReserve)
      (((#[0, 1, 1000000000, 2 ^ 120 - 1, 2 ^ 120, -1] : Array Int).flatMap
        (fun a => (#[0, 1, 2, 3, 4, 8, 15, 16, 31, 32, -1] : Array Int).map (fun m => #[iv a, iv m]))) ++
        #[#[.null, iv 0], #[iv 5], #[]])
  | "RAWRESERVEX" => cross suite (env .rawReserveX)
      (((#[0, 1000, 2 ^ 120] : Array Int).flatMap (fun a =>
        (#[Value.null, .cell Cell.empty] : Array Value).flatMap (fun d =>
          (#[0, 2, 16, 32, -1] : Array Int).map (fun m => #[iv a, d, iv m])))) ++
        #[#[iv 1, iv 2, iv 0], #[iv 1, .null], #[]])
  | "SETCODE" => cross suite (env .setCode) #[#[.cell Cell.empty], #[.cell body], #[.null], #[iv 1], #[]]
  | "SETLIBCODE" => cross suite (env .setLibCode)
      (((#[0, 1, 2, 3, 16, 17, 18, -1] : Array Int).map (fun m => #[.cell body, iv m])) ++
        #[#[.null, iv 1], #[.cell body], #[]])
  | "CHANGELIB" => cross suite (env .changeLib)
      (((#[0, 2 ^ 256 - 1, -1] : Array Int).flatMap (fun h =>
        (#[0, 1, 2, 3, 16, 17, 18, 19, 31, 32, -1] : Array Int).map (fun m => #[iv h, iv m]))) ++ #[#[.null, iv 1], #[iv 5], #[]])
  | _ => #[]

end Tests.Gen.Msg
