import Tests.Tx.Gen
import TvmLean.Proofs.Pipe.Check
import TvmLean.Proofs.Tx.Inputs

/-!
# Concrete transactions for the rules of the pipeline

`runCase` is one transaction of the model up to its action phase, by the functions `Tx.emulate` is made of, in the same order;
`checkCase` compares it with `Tx.emulate` itself. What a rule speaks of comes from it: the environment is `Tx.msgEnv`, the function of the
inputs that `obeys` of a checked module names, the data and the actions those the run commits, the messages those of the
transaction.
-/

namespace Pipe

open TvmLean TvmLean.Tx TvmLean.Pipe

/-- The account and the network of the runs. -/
structure World where
  cfgCell : Cell
  cfg : Config
  libs : Option Cell
  wc : Int
  addr : BitString
  now : Nat

/-- A state of the account: its data and balance. -/
structure State where
  data : Cell
  balance : Nat
  deriving Inhabited

inductive Msg where
  | internal (src : Int × BitString) (value : Nat) (bounce bounced : Bool) (body : Cell)
  | external (body : Cell)
  | tick (tock : Bool)
  deriving Inhabited

/-- The message cell: the body in a reference if it is not small. -/
def Msg.cell (w : World) : Msg → Cell
  | .internal src value bounce bounced body =>
    let m := Tests.Tx.intMsg w.wc w.addr value bounce none #[] (src := src) (bounced := bounced)
    -- without the bit of the body
    let head : BitString := m.bits.extract 0 (m.bits.size - 1)
    if body.bits.size ≤ 256 && body.refs.size ≤ 2 then Cell.mkOrdinary (head.push false ++ body.bits) (m.refs ++ body.refs)
    else Cell.mkOrdinary (head.push true) (m.refs.push body)
  | .external body =>
    let m := Tests.Tx.extMsg w.wc w.addr none #[]
    let head : BitString := m.bits.extract 0 (m.bits.size - 1)
    if m.bits.size + body.bits.size ≤ 1023 then Cell.mkOrdinary (head.push false ++ body.bits) (m.refs ++ body.refs)
    else Cell.mkOrdinary (head.push true) (m.refs.push body)
  | .tick _ => Cell.empty

/-- What a transaction does. -/
structure Ran where
  env : Env
  exit : Int
  accepted : Bool
  /-- a run that commits: the data and the actions -/
  committed : Option (Cell × Cell) := none
  /-- and its actions are carried out -/
  done : Bool := false
  outs : List OutMsg := []
  fees : Nat := 0
  /-- why there is no transaction, or no committed run -/
  why : String := ""

def Ran.data (r : Ran) (old : Cell) : Cell := if r.done then (r.committed.map (·.1)).getD old else old

/-- The message sent, as the rules speak of it. -/
def readOut (m : Cell) : Option OutMsg := do
  let p ← parseRelaxedMsg m validateMaxCells
  let (_, info, _) ← readHeader m <|> (some (true, { src := #[], dest := #[] }, Slice.ofCell m))
  match p.info with
  | .int ihr bounce _ _ dest value .. =>
    some { external := false, ihrDisabled := ihr, bounce, src := info.src, dest, value, createdLt := info.createdLt, createdAt := info.createdAt, init := p.init, body := p.body }
  | .ext _ dest => some { external := true, src := info.src, dest, createdLt := 0, createdAt := 0, init := p.init, body := p.body }

def World.account (w : World) (code : Cell) (s : State) : Cell :=
  Tests.Tx.mkAccount w.wc w.addr (.active code s.data) s.balance w.now 0 1000000

/-- The transaction before its compute phase, and what this one needs: `Tx.emulate`, `Tx.emulateTickTock`. -/
def prepare (w : World) (sa : Cell) (m : Msg) : Except String (Tx × GasPrices × SizeLimits × Env) := do
  let msg := m.cell w
  let addrBits := (Account.mkAddr w.wc none w.addr).bits
  let kind : TxKind := match m with | .tick true => .tock | .tick false => .tick | _ => .ord
  let (t, pricing, sl, gas, fwd) ← newTx w.cfg sa msg kind w.wc w.addr addrBits 0 w.now w.libs
  let env ← match (match m with | .tick tock => tickTockEnv w.cfgCell sa tock w.now 0 .null | _ => msgEnv w.cfgCell sa msg w.now 0 .null) with
    | some e => pure e
    | none => throw "no environment"
  if kind != .ord then
    let some t := t.storagePhaseRun pricing gas false | throw "storage phase"
    return (t, gas, sl, env)
  let t ← match t.unpackInputMsg sl fwd with
    | none => throw "the message is refused"
    | some r => r
  let external := match m with | .external _ => true | _ => false
  let credit (t : Tx) : Except String Tx := if external then .ok t else do
    let some t ← t.creditPhaseRun | throw "credit phase"
    return t
  if t.bounceEnabled then
    let some t := t.storagePhaseRun pricing gas false | throw "storage phase"
    return (← credit t, gas, sl, env)
  else
    let some t := (← credit t).storagePhaseRun pricing gas (!external) | throw "storage phase"
    return (t, gas, sl, env)

/-- One transaction of the account with the code `code`. -/
def runCase (w : World) (code : Cell) (s : State) (m : Msg) : Except String Ran := do
  let (t, gas, sl, env) ← prepare w (w.account code s) m
  let some t ← t.computePhaseRun gas sl Tests.Tx.seed | throw "compute phase"
  let cp := t.computePhase
  let r : Ran := { env, exit := cp.exitCode, accepted := cp.accepted, fees := cp.gasFees }
  if !cp.success then return { r with why := if cp.skipReason != 0 then "the compute phase is skipped" else if cp.accepted then "the run fails" else "not accepted" }
  let (some c4, some c5) := (cp.newData, cp.actions) | throw "no data committed"
  let r := { r with committed := some (c4, c5) }
  let some t ← t.actionPhaseRun sl | throw "action phase"
  if !(t.actionPhase.map (·.success)).getD false then return { r with why := "the action phase fails" }
  return { r with done := true, outs := t.outMsgs.toList.filterMap readOut }

/-- The transaction of `emulate`: whether it gives the account the data `runCase` says. -/
def checkCase (w : World) (code : Cell) (s : State) (m : Msg) : Bool :=
  let sa := w.account code s
  let o := match m with
    | .tick tock => emulateTickTock w.cfgCell sa tock w.now 0 Tests.Tx.seed w.libs
    | _ => emulate w.cfgCell sa (m.cell w) w.now 0 Tests.Tx.seed w.libs
  match runCase w code s m, o with
  | .ok r, .ok tx acc =>
    let data := (Account.load acc w.wc w.addr false).bind (·.data)
    -- the number of messages, but for a bounce
    let n := (Reader.run (do let _ ← Reader.bits 4; let _ ← Reader.bits 256; let _ ← Reader.uint 64; let _ ← Reader.bits 256; let _ ← Reader.uint 64; let _ ← Reader.uint 32; Reader.uint 15) tx)
    (data == some (r.data s.data) || data.isNone) && (n == some r.outs.length || (!r.done && r.outs.isEmpty))
  | .ok r, .externalNotAccepted _ => !r.accepted
  | .error _, .ok .. => false
  | _, _ => true

/-! ## Where the runs come -/

/-- A place in a cell of code: the bits of the cell (a hash of them), and the bit. -/
abbrev Spot := UInt64 × Nat × Nat

def spotOf (s : Slice) : Spot := (hash (s.cell.bits, s.cell.refs.size), s.cell.bits.size, s.bitPos)

/-- The places a run comes to. -/
def trace (w : World) (code : Cell) (s : State) (m : Msg) (acc : Std.HashSet Spot) : Std.HashSet Spot := Id.run do
  let .ok (t, gas, sl, _) := prepare w (w.account code s) m | return acc
  let .ok (some done) := t.computePhaseRun gas sl Tests.Tx.seed | return acc
  let cp := done.computePhase
  let t := if t.gv ≥ 10 then { t with myAddr := t.myAddrExact } else t
  let stack : Stack :=
    if t.kind != .ord then
      #[.int (.num (Int.ofNat t.balance)), .int (.num (bitsToIntSignedTwos t.account.addr)), .int (.num (if t.kind == .tock then -1 else 0)), .int (.num (-2))]
    else computePhaseStack (Int.ofNat t.balance) (Int.ofNat t.msgBalanceRemaining) t.inMsg t.inMsgBody t.inMsgExtern
  let libs : Array Cell := (if t.gv < 15 then #[t.inMsgLibrary, t.newLibrary].filterMap id else #[]) ++ t.globalLibs.toArray
  let st0 := computePhaseInit (convertCodeCell code t.gv libs) (t.newData.getD Cell.empty) stack #[t.c7 Tests.Tx.seed]
    (int64OfUInt64 cp.gasLimit) (int64OfUInt64 cp.gasMax) (int64OfUInt64 cp.gasCredit) t.gv
  let mut st : VmState := { st0 with libraries := libs, maxDataDepth := sl.maxVmDataDepth, maxLibraryLoads := sl.maxTransactionLibraryLoads }
  let mut acc := acc
  for _ in [0:cp.vmSteps + 4] do
    match st.cc with
    | .ordinary c .. => acc := acc.insert (spotOf c)
    | _ => pure ()
    match st.step with
    | .continue st' => st := st'
    | .halt _ _ => return acc
  return acc

end Pipe
