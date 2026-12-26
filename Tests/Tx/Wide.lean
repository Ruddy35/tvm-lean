import Tests.Tx.Verdict

/-!
# Transactions with random action lists, messages and state

Every field of the records is drawn at random, with the edges of its type and the values the transaction compares it with more
often than others: a contract that puts a list of zero to six actions into `c5` as it is (`action_send_msg` with a
`MessageRelaxed` of any form of addresses, anycast, amounts, extra currencies, `StateInit` and body inline or in references;
`action_reserve_currency`, `action_change_library`, `action_set_code`, each with any mode), an account (state, balance, debts,
libraries, anycast prefix), an incoming message and a configuration (prices, size limits, workchains, suspended addresses).
A third of the cases have a random cell changed too (`Tests.Tx.Mutate`).
-/

namespace Tests.Tx.Wide

open TvmLean TvmLean.Tx Tests.Tx

abbrev G := StateM StdGen

def nat (lo hi : Nat) : G Nat := fun rng => randNat rng lo hi
def coin : G Bool := fun rng => randBool rng
/-- True once in `n`. -/
def one (n : Nat) : G Bool := return (← nat 1 n) = 1
def oneOf [Inhabited α] (xs : Array α) : G α := fun rng => pick rng xs
def bits (n : Nat) : G BitString := do
  let mut out := #[]
  for _ in [0:n] do out := out.push (← coin)
  return out

def myAddr : BitString := Cov.a1

/-- An amount: usual ones, the edges of 120 bits, zero. -/
def amount : G Nat := do
  match ← nat 0 9 with
  | 0 => return 0
  | 1 => oneOf #[1, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 100, 2 ^ 119, 2 ^ 120 - 1]
  | 2 => nat 0 1000000000
  | _ => return (← nat 1 9) * 10 ^ (← nat 2 10)

/-- `Grams`, now and then with a leading zero byte. -/
def grams : G BitString := do
  let v ← amount
  if ← one 12 then return Cov.gramsPadded v
  return Cov.gramsBits v

/-- Extra currencies: those of the account or others, amounts of zero or with a leading zero byte. -/
def extra : G (Option Cell) := do
  if ← one 2 then return none
  let mut es := []
  for _ in [0:← nat 1 3] do
    let id ← oneOf #[7, 7, 100, 100, 4000000000, 0, 9, 4294967295]
    let v ← oneOf #[1, 5, 499, 500, 501, 1000000, 0, 2 ^ 64, 2 ^ 247, 2 ^ 248 - 1]
    let raw := if ← one 12 then natToBits 2 5 ++ natToBits (v % 256) 16 else amt v
    es := (id, raw) :: es
  return extraOf es

def anycast (depth : Nat) : G BitString := do return natToBits depth 5 ++ (← bits depth)

/-- `MsgAddress` of any form. -/
def address : G BitString := do
  let wc ← oneOf #[(0 : Int), 0, 0, 0, 0, -1, -1, 1, 5, 127, -128]
  let a ← oneOf #[other, other, other, myAddr, Cov.src0, natToBits 0 256]
  let any ← if ← one 8 then do
      let d ← oneOf #[1, 2, 5, 8, 30, 31, 0]
      let rnd ← anycast d
      pure (#[true] ++ (if ← coin then natToBits d 5 ++ a.extract 0 d else rnd))
    else pure #[false]
  match ← nat 0 19 with
  | 0 | 1 => return #[false, false]
  | 2 => let n ← oneOf #[0, 1, 8, 256, 511]; return #[false, true] ++ natToBits n 9 ++ (← bits n)
  | 3 | 4 | 5 =>
    let n ← oneOf #[256, 256, 256, 255, 257, 64, 100, 0, 511]
    let wc ← oneOf #[wc, wc, (128 : Int), -129, 2147483647, -2147483648]
    let r ← bits n
    return #[true, true] ++ any ++ natToBits n 9 ++ (({} : W).int wc 32).bits ++ (if n = 256 then a else r)
  | _ => return #[true, false] ++ any ++ (({} : W).int wc 8).bits ++ a

def smallCell : G Cell := do
  let k ← nat 0 7
  if k = 0 then return Cell.mkOrdinary (← bits 1023) #[]
  if k = 1 then return Cov.chain (← nat 1 6)
  if k = 2 then return Cell.mkOrdinary (← bits 32) #[Cov.data0, Cov.data1, Cov.data0]
  if k = 3 then return libraryCellOf Cov.data0
  if k = 4 then return Cov.merkleProofOf (Cov.prunedOf Cov.data0)
  return Cell.mkOrdinary (← bits (← nat 0 300)) #[]

/-- Libraries (`HashmapE 256 SimpleLib`), some malformed. -/
def library : G (Option Cell) := do
  if ← one 3 then return none
  let cs := [LibLoads.libA, LibLoads.libB, LibLoads.libC, Cov.data0].take (← nat 1 4)
  let mut d := simpleLibs (← coin) cs
  if ← one 6 then d := libDict cs fun c => { bits := #[true, true], refs := #[c] }
  return d

def stateInit : G Cell := do
  let fpl ← if ← one 4 then pure (some (← oneOf #[0, 1, 8, 30, 31])) else pure none
  let special ← if ← one 4 then pure (some (← coin, ← coin)) else pure none
  let code ← if ← one 5 then pure none else pure (some (← oneOf #[Cov.accept, Cov.acceptC7]))
  let data ← if ← one 5 then pure none else pure (some (← smallCell))
  let lib ← library
  return Cov.stateInitX code data fpl special lib

/-- `init` and `body`: what does not fit goes into a reference. -/
def initBody (w : W) : G Cell := do
  let mut w := w
  if ← one 3 then
    let si ← stateInit
    if (← coin) && w.bits.size + si.bits.size < 1000 && w.refs.size + si.refs.size ≤ 3 then
      w := ((w.bool true).bool false).slice (Slice.ofCell si)
    else w := ((w.bool true).bool true).ref si
  else w := w.bool false
  let n ← oneOf #[0, 0, 32, 100, 300, 600, 1000]
  if (← one 3) || w.bits.size + n + 1 > 1023 then
    let c ← smallCell
    let b ← bits (Nat.min n 1000)
    if w.refs.size < 4 then w := (w.bool true).ref (Cell.mkOrdinary b (if ← one 3 then #[c] else #[]))
    else w := w.bool false
  else w := (w.bool false).bitStr (← bits n)
  return w.cell

/-- An outbound message as a contract proposes it. -/
def relaxed : G Cell := do
  if ← one 6 then
    let n ← oneOf #[0, 7, 256, 511]
    let ext := #[false, true] ++ natToBits n 9 ++ (← bits n)
    let dst ← if ← one 4 then address else pure ext
    let src ← if ← one 3 then address else pure #[false, false]
    return ← initBody (((((({} : W).uint 3 2).bitStr src).bitStr dst).uint 0 64).uint 0 32)
  let src ← match ← nat 0 9 with
    | 0 => address
    | 1 | 2 => pure (Cov.stdA 0 myAddr)
    | _ => pure #[false, false]
  let w : W := ((((({} : W).bool false).bool (← coin)).bool (← coin)).bool (← one 5)).bitStr src
  let w := ((w.bitStr (← address)).bitStr (← grams)).maybeRef (← extra)
  let flags ← oneOf #[0, 0, 0, 1, 2, 3, 4, 255, 2 ^ 64]
  let fl ← if ← one 4 then grams else pure (Cov.gramsBits flags)
  let w := w.bitStr fl
  let fwd ← if ← one 4 then grams else pure (Cov.gramsBits 0)
  let w := ((w.bitStr fwd).uint (← oneOf #[0, 5, 2 ^ 64 - 1]) 64).uint 0 32
  initBody w

def mode : G Nat := do
  if ← one 6 then return ← nat 0 255
  oneOf #[0, 0, 1, 1, 2, 3, 3, 16, 17, 18, 19, 32, 64, 65, 66, 67, 80, 96, 128, 128, 129, 130, 144, 146, 160, 162, 176, 178, 192]

/-- An action (without its reference to the list before it). -/
def action : G (BitString × Array Cell) := do
  match ← nat 0 9 with
  | 0 | 1 =>
    let cur ← extra
    let m ← if ← one 5 then nat 0 255 else nat 0 19
    return (natToBits 0x36e6b809 32 ++ natToBits m 8 ++ (← grams) ++ #[cur.isSome], cur.toArray)
  | 2 =>
    let m ← oneOf #[0, 1, 2, 2, 1, 3, 16, 17, 18, 19, 127]
    if ← coin then return (natToBits 0x26fa1dd4 32 ++ natToBits m 7 ++ #[true], #[← oneOf #[LibLoads.libA, LibLoads.libC, ← smallCell]])
    let c ← oneOf #[LibLoads.libA, LibLoads.libB, LibLoads.libC]
    return (natToBits 0x26fa1dd4 32 ++ natToBits m 7 ++ #[false] ++ bytesToBits c.hashBytes, #[])
  | 3 => return (natToBits 0xad4de08e 32, #[← oneOf #[Cov.accept, ← smallCell]])
  | _ => return (natToBits 0x0ec3c86d 32 ++ natToBits (← mode) 8, #[← relaxed])

def actions : G Cell := do
  let mut c := Cell.empty
  for _ in [0:← oneOf #[0, 1, 1, 1, 2, 2, 3, 4, 6]] do
    let (b, r) ← action
    c := Cell.mkOrdinary b (#[c] ++ r)
  return c

/-- The contract: maybe `ACCEPT`, new data, `c5` as it is, messages sent by `SENDMSG`, an exception after `COMMIT`. -/
def contract : G Cell := do
  let acts ← actions
  let mut is : List Instr := []
  if !(← one 6) then is := is ++ [.tonEnvOp .accept]
  if ← one 3 then is := is ++ [.pushRef (← smallCell), .popCtr 4]
  is := is ++ setC5 acts
  -- `SENDMSG`: the fee it computes goes into the data
  if ← one 4 then
    for _ in [0:← nat 1 3] do
      let m ← relaxed
      let md ← mode
      let feeOnly := if ← one 4 then 1024 else 0
      is := is ++ [.pushRef m, .pushInt (.num (Int.ofNat (md + feeOnly))), .tonEnvOp .sendMsg, .newc, .stIntFixed true false false 256, .endc, .popCtr 4]
  if ← one 6 then is := is ++ [.pushInt (.num 1), .pushInt (.num (← oneOf #[0, 2, 3, 4, 15])), .tonEnvOp .rawReserve]
  if ← one 12 then is := is ++ [.tonEnvOp .commit, .throw 55]
  if ← one 12 then is := is ++ [.pushInt (.num (← oneOf #[500, 1000, 5000, 100000])), .tonEnvOp .setGasLimit]
  return asm is

/-- Parameter 43 of any version, each field the usual one or small enough to be reached exactly by the transactions here. -/
def sizeLimits : G Cell := do
  let field (usual : Nat) (small : Array Nat) : G Nat := do if ← one 2 then return usual else oneOf small
  let cells := #[0, 1, 2, 3, 4, 5, 6, 8]
  let tag ← nat 1 3
  let mut w := Configs.limitsV1 (({} : W).uint tag 8) (← field (2 ^ 21) #[0, 32, 33, 100, 300, 400, 500, 700, 1023, 1500]) (← field (2 ^ 13) cells)
    (← field 1000 cells) (← field 512 #[0, 1, 2, 3]) (← field 65535 #[0, 64, 100, 300, 600]) (← field 512 #[0, 1, 2])
  if tag ≥ 2 then
    let loads ← nat 0 5
    let v2 := Configs.limitsV2 w (← field (2 ^ 16) (cells ++ #[10, 12])) (← field (2 ^ 11) (cells ++ #[10, 12])) (← field 256 #[0, 1, 2]) 256
      (← field 2 #[0, 1, 3]) (← field 8 #[0, 1, 30, 31]) (← field 26 cells)
    w := if loads < 4 then { v2 with bits := v2.bits.pop ++ #[true] ++ natToBits loads 32 } else v2
  if tag = 3 then w := (w.uint (← field (2 ^ 21) #[0, 300, 600, 900, 1300]) 32).uint (← field (2 ^ 13) cells) 32
  return w.cell

private def oddPrice : G Nat := oneOf #[0, 1, 65535, 65536, 26214400, 655360000, 2 ^ 40, 2 ^ 48, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1]

/-- Gas prices (parameters 20, 21): the limits near what the contracts here use, the due limits near the debts, a flat price. -/
def gasPrices : G Cell := do
  let price ← if ← one 3 then oddPrice else oneOf #[65536, 26214400, 655360000]
  let limit : G Nat := do if ← one 2 then return 1000000 else oneOf #[0, 1, 26, 100, 500, 1000, 3000, 10000, 2 ^ 63, 2 ^ 64 - 1]
  let due : G Nat := oneOf #[0, 1, 6999, 7000, 7001, 100000000, 1000000000, 2 ^ 64 - 1]
  let flat ← if ← one 3 then pure (some (← oneOf #[0, 1, 100, 1000, 10000, 2 ^ 64 - 1], ← oneOf #[0, 1, 40000, 1000000, 2 ^ 64 - 1])) else pure none
  return Configs.gasExt price (← limit) (← limit) (← oneOf #[0, 1, 26, 100, 500, 1000, 10000]) 10000000 (← due) (← due) flat

/-- Forwarding prices (parameters 24, 25). -/
def fwdPrices : G Cell := do
  let price : G Nat := do if ← one 3 then oddPrice else oneOf #[0, 1, 400000, 26214400]
  return Configs.msgPrices (← price) (← price) (← price) (← oneOf #[0, 1, 98304, 2 ^ 32 - 1]) (← oneOf #[0, 1, 21845, 65535]) 21845

/-- Storage prices (parameter 18) with entries about the time the account was paid until and the time of the transaction. -/
def storage : G Cell := do
  let mut es : List (Nat × Nat × Nat × Nat × Nat) := []
  let price : G Nat := oneOf #[0, 1, 500, 65536, 2 ^ 32, 2 ^ 63]
  for _ in [0:← nat 1 4] do
    es := es ++ [(← oneOf #[0, 1, 1690000200, 1699900200, 1700000100, 1700000199, 1700000200, 1700000201, 2 ^ 32 - 1], ← price, ← price, ← price, ← price)]
  return Configs.storagePrices es

/-- The configuration of version `v`: a variant of the prices and limits, workchains, suspended addresses, the blackhole. -/
def config (cfg0 : Cell) (v : Nat) : G Cell := do
  let vs := (configVariants cfg0 v).toArray.map (·.2)
  let mut c := withVersion cfg0 v 46
  if ← one 2 then c ← oneOf vs
  if ← one 8 then c := Cov.limitsSmall c
  if ← one 10 then c := Cov.limitsTotal c
  if ← one 10 then c := Cov.limitsNoPublicLibs c
  if ← one 5 then c := withParam c 43 (← sizeLimits)
  if ← one 6 then c := withParam c 21 (← gasPrices)
  if ← one 10 then c := withParam c 20 (← gasPrices)
  if ← one 6 then c := withParam c 25 (← fwdPrices)
  if ← one 10 then c := withParam c 24 (← fwdPrices)
  if ← one 8 then c := withParam c 18 (← storage)
  if ← one 5 then c := Cov.withClosedWorkchain c 1
  if ← one 5 then c := Cov.withWorkchain c 5 true
  if ← one 6 then
    -- a workchain with addresses of 64 to 1023 bits
    let (mn, mx, st) ← oneOf #[(64, 1023, 1), (100, 300, 100), (256, 256, 0), (255, 257, 1), (64, 511, 64)]
    let fmt := ((((({} : W).uint 0 4).uint mn 12).uint mx 12).uint st 12).uint 1 32
    let head := ((((((({} : W).uint 0xa6 8).uint 0 32).uint 0 8).uint 0 8).uint 60 8).uint 0 1).uint 3 2
    c := Cov.withWorkchainDescr c (← oneOf #[1, 5]) ((head.uint 0 13).bits ++ Array.replicate 544 true ++ fmt.bits)
  if ← one 6 then c := Cov.withSuspended c [(0, other), (0, myAddr), (-1, other)] (← oneOf #[1700000199, 1700000200, 1700000201, 1800000000])
  if ← one 6 then c := withBlackhole c (← oneOf #[myAddr, other])
  return c

/-- One random transaction. -/
def randCase (cfg0 : Cell) (i : Nat) : G TxCase := do
  let v ← nat 0 16
  let cfg ← config cfg0 v
  let code ← contract
  let data ← if ← one 3 then smallCell else pure Cov.data0
  let wc : Int := if ← one 5 then -1 else 0
  let kind ← nat 0 13
  let accLib ← library
  let special ← if ← one 4 then pure (some (← coin, ← coin)) else pure none
  let fpl ← if ← one 6 then pure (some (← oneOf #[0, 1, 8, 30, 31])) else pure none
  let si := Cov.stateInitX (some code) (some data) fpl special accLib
  let siAddr := bytesToBits si.hashBytes
  let (addr, st, init) :=
    if kind ≤ 7 then (myAddr, AccState.active code data, none)
    else if kind = 8 then (siAddr, AccState.uninit, some si)
    else if kind = 9 then (siAddr, AccState.none, some si)
    else if kind = 10 then (siAddr, AccState.frozen siAddr, some si)
    else if kind = 11 then (siAddr, AccState.active code data, some si)
    else if kind = 12 then (myAddr, AccState.frozen (natToBits 99 256), none)
    else (myAddr, AccState.uninit, none)
  -- another `StateInit`, or another address
  let init ← if ← one 8 then pure (some (← stateInit)) else pure init
  let none? := kind = 9
  let bal ← amount
  let due ← oneOf #[0, 0, 0, 0, 7000, 2000000000, 2 ^ 119]
  let paidAgo ← oneOf #[0, 0, 1, 100, 100000, 10000000, 1700000200]
  let accX ← oneOf #[none, none, extra2, extra3]
  let acc := mkAccount wc addr st (if none? then 0 else bal) (1700000200 - paidAgo) (if none? then 0 else due)
    (if none? then 0 else 1000) (if none? then none else accX) (library := accLib) (special := special)
  let body ← bits (← oneOf #[0, 32, 33, 100, 300])
  let mkind ← nat 0 9
  let value ← amount
  let bounce ← coin
  let bounced ← one 8
  let flags ← oneOf #[0, 0, 0, 1, 2, 3, 4, 255]
  let msgX ← extra
  let src ← oneOf #[((0 : Int), Cov.src0), (0, Cov.src0), (-1, Cov.src0), (0, myAddr)]
  let msg := if mkind ≤ 1 then extMsg wc addr init body
    else intMsg wc addr value bounce init body (extraFlags := flags) (extra := msgX) (bounced := bounced) (src := src)
  let lt ← oneOf #[3000000, 3000000, 0, 1000000000]
  let c : TxCase :=
    { name := s!"wide/{i}/v{v}/k{kind}", config := cfg, account := acc, msg, now := 1700000200, lt,
      seed := ← bits 256, libs := if ← one 4 then globalLibsOf [LibLoads.libA, LibLoads.libC] else none }
  let c := if mkind = 9 && kind ≤ 7 then { c with tickTock := some (bal % 2 = 0) } else c
  if ← one 3 then return ← fun rng => Mutate.mutateCase c i rng
  return c

/-- `count` random transactions; those with a cell that C++ cannot read are left out. -/
def wideCases (cfg0 : Cell) (count seed : Nat) : Array TxCase := Id.run do
  let mut rng := mkStdGen seed
  let mut out := #[]
  for i in [0:count] do
    let (c, r) := (randCase cfg0 i).run rng
    rng := r
    let ok (x : Cell) : Bool := x.depthLe Cell.maxDepth && Mutate.sendable x
    if ok c.account && ok c.msg && ok c.config && c.libs.all ok then out := out.push c
  return out

/-- `--wide`. -/
def runWide (cfg0 : Cell) (count seed : Nat) : IO UInt32 := runBatches "wide" (wideCases cfg0) count seed

end Tests.Tx.Wide
