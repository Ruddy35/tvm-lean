import Tests.Tx.Coverage

/-!
# Transactions the C++ emulator aborts on

`libemulator` throws an exception nothing catches, and the process aborts. The model answers `unsupported` (as for the other
aborts of C++, `docs/model-changes.md`); `tvm-lean-tx-test` checks both sides (`txoracle.py --isolate`, `abortCases`).
-/

namespace Tests.Tx

open TvmLean TvmLean.Tx

/-- Transactions at the limit of 1024 on the depth of a cell: (name, whether C++ aborts, the case). The transaction holds the
message two cells down, the shard account the account one down; `CellBuilder::finalize` throws `CellWriteError` on a cell
deeper than 1024 (transaction.cpp:3620, 3772, 3818; emulator-extern.cpp:207). The data and the outbound messages of a
contract are at most `max_vm_data_depth` deep (parameter 43), 1024 here. -/
def deepCases (x : Cov.Ctx) : Array (Bool × TxCase) := Id.run do
  let mut out : Array (Bool × TxCase) := #[]
  let dest := Cov.stdA 0 Cov.a1
  for d in [1021, 1022, 1023, 1024] do
    let msg (bounce : Bool) := Cov.intMsgX dest 100000000 (bounce := bounce) (bodyRef := some (Cov.chain (d - 1)))
    out := out.push (d > 1022, x.case s!"deep/msg{d}" (Cov.active Cov.accept) (msg false))
    out := out.push (d > 1022, x.case s!"deep/msg{d}/bounce" (Cov.active (asm [.throw 5])) (msg true))
    out := out.push (d > 1022, x.case s!"deep/msg{d}/none" (mkAccount 0 Cov.a1 .none 0 0 0 0) (msg false))
  let cfg := withParam x.cfg 43 (Configs.limitsV1 (({} : W).uint 1 8) (2 ^ 21) (2 ^ 13) 1000 1024 65535 512).cell
  let grow (n : Nat) : List Instr :=
    [.tonEnvOp .accept, .pushCtr 4, .pushInt (.num (Int.ofNat n)), .pushRefCont (asm [.newc, .stref, .endc]), .contExt (.repeat false)]
  let acc (code : List Instr) := mkAccount 0 Cov.a1 (.active (asm code) (Cov.chain 1000)) 5000000000 1700000000 0 1000
  let msg := Cov.intMsgX dest 1000000000
  for n in [20, 21, 22, 23] do
    -- data of depth 1000 + n: the account is one deeper
    out := out.push (n > 22, x.case s!"deep/data{1000 + n}" (acc (grow n ++ [.popCtr 4])) msg cfg)
    -- an outbound message of depth 1001 + n, under the dictionary's leaf, the messages' cell and the transaction
    let send : List Instr := [.pushRefSlice (Cell.mkOrdinary ((relaxedInt 0 other 1000).bits.pop ++ #[true]) #[]), .newc,
      .stSlice false false, .stref, .endc, .pushInt (.num 1), .tonEnvOp .sendRawMsg]
    -- (n = 23: `c5` is too deep, the VM ends with cell_ov)
    out := out.push (n = 21 || n = 22, x.case s!"deep/out{1001 + n}" (acc (grow n ++ send)) msg cfg)
  return out

/-- Parameter 31 malformed and an account of the masterchain: (whether C++ aborts, the case). The lookup of the address there throws
(emulator-extern.cpp:169, 263), but an account whose generated record cannot be unpacked is an error before it (149, 247). That
unpacking only skips: it allows data after the record and takes any tag of `StorageExtraInfo` but `000` for `001`. -/
def badSpecialCases (x : Cov.Ctx) : Array (Bool × TxCase) := Id.run do
  let mut out : Array (Bool × TxCase) := #[]
  let cfg := withParam x.cfg 31 (Cell.mkOrdinary #[true] #[Cell.empty])
  let act (h : Option BitString) := mkAccount (-1) Cov.a1 (.active Cov.accept Cov.data0) 1000000000 1700000000 0 1000 (dictHash := h)
  let uninit := mkAccount (-1) Cov.a1 .uninit 1000000000 1700000000 0 1000
  let change (acc : Cell) (f : BitString → BitString) : Cell :=
    let a := acc.refs[0]!
    Cell.mkOrdinary acc.bits #[Cell.mkOrdinary (f a.bits) a.refs]
  -- the tag of `StorageExtraInfo` made `010`: after `account$1`, the address and two `VarUInteger 7`
  let retag (b : BitString) : BitString :=
    let skip (p : Nat) := p + 3 + 8 * bitsToNat (b.extract p (p + 3))
    let t := skip (skip 268)
    ((b.set! t false).set! (t + 1) true).set! (t + 2) false
  let accs : List (String × Bool × Cell) :=
    [("whole", true, act none), ("cut", false, change (act none) (·.pop)), ("tail", true, change (act none) (·.push true)),
      ("uninit-cut", false, change uninit (·.pop)), ("tag", true, change (act (some Cov.a1)) retag),
      ("tag-short", false, change (act none) retag)]
  for (name, aborts, acc) in accs do
    out := out.push (aborts, x.case s!"special31/{name}" acc (intMsg (-1) Cov.a1 100000000 true none #[]) cfg)
    out := out.push (aborts, x.case s!"special31/{name}/ext" acc (extMsg (-1) Cov.a1 none #[]) cfg)
    out := out.push (aborts, x.tt s!"special31/{name}/tick" acc (config := cfg))
  return out

/-- A message whose root is a special cell. `transaction_emulator_emulate_transaction` reads it with
`vm::load_cell_slice` (emulator/emulator-extern.cpp:117), outside any `try`, and that throws
`vm::VmError` on a special cell (crypto/vm/cells/CellSlice.cpp:1099-1139: a library cell without a
VM state, a pruned branch, any other special cell; the transaction itself would throw in
`unpack_input_msg`, crypto/block/transaction.cpp:887): the emulator process aborts (`terminate
called after throwing an instance of 'vm::VmError'`, exit by SIGABRT, for a library cell and a Merkle
proof as the message, to an account or to none). The cases: a library cell and a Merkle proof of
level 0 as the message, to an active account and to none (the address then comes from the message);
an internal message flagged special (no cell C++ holds is like it: C++ refuses the root for its flag,
`is_special`, whatever its bits). The shard account and the account in it are read the same way (124, 131; of a
tick-tock transaction 236, 243): a library cell or a Merkle proof there. Each must be `unsupported` with the reason of
`emulate`. So must a reserve from the original balance after a message with an amount of a currency that is not one. -/
def abortCases (cfg0 : Cell) (versions : List Nat) : Array TxCase := Id.run do
  let mut out : Array TxCase := #[]
  for v in versions do
    let x : Cov.Ctx := { v, cfg := withVersion cfg0 v 46, cfgAddr := Cov.a1 }
    let msgs : List (String × Cell) :=
      [("library", libraryCellOf Cov.data1),
       ("merkle-proof", Cov.merkleProofOf (Cell.mkOrdinary #[] #[Cov.prunedOf Cov.data1])),
       ("flagged", { Cov.intMsgX (Cov.stdA 0 Cov.a1) 100000000 with special := true })]
    for (mname, m) in msgs do
      let c := x.case s!"special-msg/{mname}" (Cov.active Cov.accept) m
      out := out.push { c with name := s!"v{v}/abort/special-msg/{mname}" }
      let c := x.case s!"special-msg/{mname}/none" (mkAccount 0 Cov.a1 .none 0 0 0 0) m
      out := out.push { c with name := s!"v{v}/abort/special-msg/{mname}/none" }
      let act := Cov.active Cov.accept
      let accs := [("shard", m), ("account", Cell.mkOrdinary act.bits #[m])]
      for (aname, a) in accs do
        let msg := Cov.intMsgX (Cov.stdA 0 Cov.a1) 100000000
        out := out.push { x.case "" a msg with name := s!"v{v}/abort/special-{aname}/{mname}" }
        out := out.push { x.tt "" a with name := s!"v{v}/abort/special-{aname}/{mname}/tick" }
    -- the configuration is decoded before the other inputs are read from their bags of cells: parameter 31 without its reference,
    -- and a message, a shard account of level 1
    let cfg31 := withParam x.cfg 31 (Cell.mkOrdinary #[true] #[])
    let level1 := Cell.mkOrdinary #[] #[Cov.prunedOf Cov.data1]
    out := out.push { x.case "" (Cov.active Cov.accept) level1 cfg31 with name := s!"v{v}/abort/config-first/message" }
    out := out.push { x.case "" level1 (Cov.intMsgX (Cov.stdA 0 Cov.a1) 100000000) cfg31 with name := s!"v{v}/abort/config-first/account" }
    out := out.push { x.tt "" level1 (config := cfg31) with name := s!"v{v}/abort/config-first/tick" }
    -- a bounce whose fee (a price of 2^63) does not serialize, of a message with a malformed dictionary of currencies: the currencies
    -- are taken from the balance first (3466)
    let dear := withParam x.cfg 25 (Configs.msgPrices (2 ^ 63) 0 0 0 0 0)
    let badExtra := Cell.mkOrdinary (#[false, false, true, true] ++ natToBits 7 20) #[]
    out := out.push { x.case "" (Cov.active (asm [.tonEnvOp .accept, .throw 5]))
      (intMsg 0 Cov.a1 100000000 true none #[] (extra := some badExtra)) dear with name := s!"v{v}/abort/bounce-extra" }
    for (aborts, c) in deepCases x ++ badSpecialCases x do
      if aborts then out := out.push { c with name := s!"v{v}/abort/{(c.name.splitOn "cov/")[1]!}" }
    -- from version 10 a reserve with mode 4 reads the grams of `original_balance`, null if the message has an amount of a
    -- currency that `block::tlb` does not take: zero, or with a leading zero byte (transaction.cpp:3191, 3197)
    if v ≥ 10 then
      for (aname, raw) in [("zero", amt 0), ("padded", natToBits 2 5 ++ natToBits 5 16)] do
        for m in [4, 5, 6, 12, 13, 14] do
          let acc := mkAccount 0 Cov.a1 (.active (asm ([.tonEnvOp .accept] ++ setC5 (Cov.actReserve m 1000))) Cov.data0) 1000000000 1700000000 0 1000
          let msg := intMsg 0 Cov.a1 100000000 false none #[] (extra := extraOf [(7, amt 5), (9, raw)])
          out := out.push { x.case "" acc msg with name := s!"v{v}/abort/reserve-{aname}/mode{m}" }
  return out

/-- The cases of `deepCases` and `badSpecialCases` C++ runs. -/
def deepBelow (cfg0 : Cell) (versions : List Nat) : Array TxCase :=
  versions.toArray.flatMap fun v =>
    let x : Cov.Ctx := { v, cfg := withVersion cfg0 v 46, cfgAddr := Cov.a1 }
    (deepCases x ++ badSpecialCases x).filterMap fun (aborts, c) => if aborts then none else some c

/-- The answer of the model to a case the emulator aborts on: `unsupported`, with a reason that says
so. -/
def abortCheck (c : TxCase) : Option String :=
  match c.emulate with
  | .unsupported w => if w.endsWith "(C++ aborts)" then none else some s!"unsupported for another reason: {w}"
  | .ok _ _ => some "the model ran the transaction"
  | .failed r => some s!"the model failed ({r})"
  | .externalNotAccepted e => some s!"the model did not accept the message ({e})"

end Tests.Tx
