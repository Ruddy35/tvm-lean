import Tests.Harness.Registry
import Tests.Harness.Gen.Control
import Tests.Harness.Gen.VmCore

/-!
Oracle cases for the differences found by reading the model next to C++ (`docs/audit/reading.md`,
`docs/model-changes.md`): inputs no generator produced.

* `exc-chain`: the handler `c2` is a loop continuation (`c0 PUSH; c2 POP` in a loop) whose body or
  condition expects more arguments than an exception leaves: the jump `run_inner` makes to it fails
  after its first continuation, and the VM ends with stk_und ("exception while handling exception",
  vm.cpp:495-501; from version 9 `jump_to` checks every continuation, vm.h:394-399). In every version:
  a chain of loops that pops more conditions than the exception leaves (`nestedConditions`).
* `gas-before-v4`: before version 4 `consume_gas` only subtracts, and the `gas.check()` that ends the step
  finds a negative gas after the jump of the instruction was made (vm.cpp:483-485): the stack gas of a
  closure, or an exception the jump raises, is charged first. The limits sweep over the point where the
  instruction itself runs out. `THROW*` charge the exception with `consume_gas_chk` in every version
  (vm.cpp:389, 399).
* `flat-gas-prices`: `gas_prices#dd` inside `gas_flat_pfx#d1` does not parse (`do_get_gas_limits_prices`,
  mc-config.cpp:795-806): cell_und.
* `lost-libraries`: a child VM that runs out of gas paying its free gas in `RUNVM` with isolated gas ends
  without its libraries, and so does its parent (vm.cpp:733-749, 776-777): a library cell is not found
  after it, before version 10.
* `digits`: `AND`, `OR`, `XOR` of numbers whose result needs one more digit of base 2^52 than the operand
  on the top of the stack, which has more digits than the other: NaN (`log_op_any`, bigint.hpp:938-941).
* `long-tuple`: tuples of more than 255 entries.
* `deep-delete`: a dictionary delete writes the nodes of its path anew, a library cell among them as the content
  of its library: the new root may be deeper than 1024, `CellBuilder::finalize` fails (cell_ov), the cells up to
  the one that fails charged (`dict_lookup_delete`, dict.cpp:1160-1186).
-/

namespace Tests.Gen.Reading

open TvmLean

private def iv (n : Int) : Value := .int (.num n)
private def pi (n : Int) : Instr := .pushInt (.num n)
private def codeOf : Array Instr → Cell := Tests.Gen.Control.codeOf
private def k (body : Array Instr) : Instr := .pushCont (Slice.ofCell (codeOf body))

private def mk (suite name : String) (prog : Array Instr) (limit : Int := 100000) (stack : Array Value := #[]) :
    OracleCase :=
  { name := s!"oracle/reading/{name}", instr := { name := suite }, codeCell? := some (codeOf prog),
    initStack := stack, gasLimits := { gasLimit := limit, gasMax := limit, gasCredit := 0 } }

/-- What raises the exception: an error of an instruction, or a throwing instruction. -/
private def fails : Array (String × Array Instr) :=
  #[("type-chk", #[.newc, .inc]), ("throw", #[.throw 77]), ("throwarg", #[pi 1, .throwArg 77]),
    ("throwany", #[pi 5, .throwAny false false false]), ("throw0", #[.throw 0])]

/-- `c2 := c0` in a loop, then a failure. -/
private def selfHandler (fail : Array Instr) : Instr := k (#[.pushCtr 0, .popCtr 2] ++ fail)

/-- The loop `suite` with four values on the stack, the continuations expecting `n` arguments; its body
(or condition) makes the loop continuation the exception handler and fails. -/
private def excChain (suite : String) (loop : Array Instr → Int → Array Instr) : Array OracleCase := Id.run do
  let mut out : Array OracleCase := #[]
  for (fl, f) in fails do
    for n in (#[-1, 1, 2, 3, 4] : Array Int) do
      out := out.push (mk suite s!"exc-chain/{fl}/nargs{n}" (#[pi 1, pi 2, pi 3, pi 4] ++ loop f n) 5000)
  return out

/-- A handler whose chain pops three conditions, in every version: `UNTILEND` in `K` makes the loop
`c2` whose end is the loop `UNTIL` made, whose body is the loop of the first `UNTILEND`. An exception
leaves two values, `0` and its code: the first loop pops the code and ends, the second pops `0` and
goes to its body, the third finds no condition. -/
private def nestedConditions (suite : String) : Array OracleCase :=
  fails.map fun (fl, f) =>
    let loopEnd : Instr := .contExt (.untilEnd false)
    let onK := k (#[.pushCtr 0, .popCtr 0, loopEnd, .pushCtr 0, .popCtr 2] ++ f)
    mk suite s!"exc-chain/nested-conditions/{fl}"
      #[onK, .popCtr 0, loopEnd, .pushCtr 0, pi (-1), .xchg0 1, .until] 5000

private def closure (body : Instr) (n : Int) : Array Instr := #[body, .setContArgs 0 n]

/-- Before version 4 the gas is found negative only after the jump: the limits `lo ..< lo + cnt`. -/
private def sweep (suite name : String) (prog : Array Instr) (lo cnt : Nat) : Array OracleCase :=
  (Array.range cnt).map fun j => mk suite s!"gas-before-v4/{name}/limit{lo + j}" prog (Int.ofNat (lo + j))

private def deep (n : Nat) : Array Instr := Array.replicate n (pi 7)

private def gasPricesCell (flat ext : Bool) (tail : Nat) : Cell :=
  let pfx : BitString := if flat then natToBits 0xd1 8 ++ natToBits 100 64 ++ natToBits 40000 64 else #[]
  let fields : List Nat := if ext then [26214400, 1000000, 2000000, 10000, 10000000, 100000000, 1000000000]
    else [26214400, 1000000, 10000, 10000000, 100000000, 1000000000]
  Cell.mkOrdinary (pfx ++ natToBits (if ext then 0xde else 0xdd) 8 ++
    fields.foldl (fun b x => b ++ natToBits x 64) #[] ++ Array.replicate tail true) #[]

private def gasPriceCases (suite : String) (op : Instr) : Array OracleCase := Id.run do
  let mut out : Array OracleCase := #[]
  for flat in [false, true] do
    for ext in [false, true] do
      for tail in [0, 3] do
        for mc in [false, true] do
          let entry : Value := .slice (Slice.ofCell (gasPricesCell flat ext tail))
          let unpacked : Array Value := (Array.replicate 7 Value.null).set! (if mc then 2 else 3) entry
          let params : Array Value := (Array.replicate 18 Value.null).set! 14 (.tuple unpacked)
          out := out.push
            { name := s!"oracle/reading/flat-gas-prices/flat-{flat}/ext-{ext}/tail{tail}/mc-{mc}",
              instr := { name := suite }, program := #[op], initC7 := #[.tuple params],
              initStack := #[iv 300, iv (if mc then -1 else 0)] }
  return out

/-- `CHKSIGNU` (4000 of free gas), a child of 1000 gas whose own `RUNVM` with isolated gas pays it and runs
out, then a library cell loaded. -/
private def lostLibraries (suite : String) : Array OracleCase := Id.run do
  let lib := Cell.mkOrdinary (natToBits 0xabcd 16) #[]
  let sig := Cell.mkOrdinary (Array.replicate 512 false) #[]
  let sl (c : Cell) : Instr := .pushSliceConst (Slice.ofCell c)
  let mut out : Array OracleCase := #[]
  for inner in [128, 0, 128 + 4 + 32] do
    for limit in ([1000, 5000] : List Int) do
      let data : Array Instr := if inner &&& 4 = 4 then #[.newc, .endc] else #[]
      let child := codeOf (#[pi 0, sl Cell.empty] ++ data ++ #[.contExt (.runvm inner)])
      out := out.push
        { name := s!"oracle/reading/lost-libraries/inner{inner}/limit{limit}", instr := { name := suite },
          codeCell? := some (codeOf #[.cryptoOp .chkSignU, .pop 0, pi 0, sl child, pi limit,
            .contExt (.runvm 8), .xchg0 3, .ctos]),
          initStack := #[.cell (Tests.Gen.VmCore.libCell lib), iv 0, .slice (Slice.ofCell sig), iv 5],
          initLibraries := #[Tests.Gen.VmCore.libCollection #[lib]] }
  return out

/-- Pairs around the largest numbers of 1 to 4 digits (`2^(52 n - 1)`), the shorter one below. -/
private def digitPairs : Array (Int × Int) := Id.run do
  let mut out : Array (Int × Int) := #[]
  for n in [1, 2, 3, 4] do
    let edge : Int := 2 ^ (52 * n - 1)
    for y in [edge - 1, edge, edge + 1, -edge - 1, -edge, -edge + 1, -(2 ^ 51 * ((2 ^ (52 * n) - 1) / (2 ^ 52 - 1))),
        (2 ^ 51 - 1) * ((2 ^ (52 * n) - 1) / (2 ^ 52 - 1))] do
      for x in ([-1, -2, -2 ^ 51, 0, 1, 2 ^ 51 - 1, -(2 ^ 103), 2 ^ 103 - 1] : List Int) do
        out := out.push (x, y)
  return out

private def digits (suite : String) (op : Instr) : Array OracleCase :=
  (Array.range digitPairs.size).flatMap fun j =>
    let (x, y) := digitPairs[j]!
    #[(s!"pair{j}", x, y), (s!"pair{j}-swapped", y, x)].map fun (n, a, b) =>
      { name := s!"oracle/reading/digits/{n}", instr := { name := suite }, program := #[op],
        initStack := #[iv a, iv b] }

/-- Tuples of 255 entries and more: only an initial stack or `c7` has more than 255 (the TVM makes none),
and an instruction that takes a tuple of at most 255 (`pop_tuple_range(255)`) refuses it, `QTLEN` does
not (tupleops.cpp:273-279). -/
private def longTuples (suite : String) (op : TupleInstr) : Array OracleCase :=
  #[0, 1, 254, 255, 256, 300].map fun n =>
    { name := s!"oracle/reading/long-tuple/size{n}", instr := { name := suite }, program := #[.tupleOp op],
      initStack := #[.tuple ((Array.range n).map fun j => iv (Int.ofNat j))] }

/-- A dictionary of `n`-bit keys, `n` forks above a leaf that is a library cell and its sibling, the key
deleted (all zeros, all ones with `max`): the library is 1023 deep, the deepest a library collection holds, so
the new root is `1022 + n` deep. `pfx`: a prefix-code dictionary. -/
private def deepDict (pfx max : Bool) (n : Nat) : Cell × Cell :=
  let deep := (List.range 1022).foldl (fun c _ => Cell.mkOrdinary #[] #[c]) (Cell.mkOrdinary #[true] #[])
  let leaf (label : BitString) (refs : Array Cell) : Cell :=
    Cell.mkOrdinary (label ++ if pfx then #[false] else #[]) refs
  let fork (a b : Cell) : Cell :=
    Cell.mkOrdinary (#[false, false] ++ if pfx then #[true] else #[]) (if max then #[b, a] else #[a, b])
  -- the label `0^j` of a leaf with `j` bits of the key left
  let zeros (j : Nat) : BitString :=
    #[false] ++ Array.replicate j true ++ #[false] ++ Array.replicate j false
  let lib := leaf #[false, false] #[deep]
  let low := fork (leaf #[false, false] #[Cell.empty]) (Tests.Gen.VmCore.libCell lib)
  ((List.range (n - 1)).foldl (fun c j => fork c (leaf (zeros (j + 1)) #[Cell.empty])) low, lib)

private def deepDeletes (suite : String) (op : Instr) (stack : Nat → Array Value) (pfx max : Bool := false) :
    Array OracleCase :=
  #[1, 2, 3, 4].map fun n =>
    let (d, lib) := deepDict pfx max n
    { name := s!"oracle/reading/deep-delete/forks{n}", instr := { name := suite }, program := #[op],
      initStack := stack n ++ #[.cell d, iv (Int.ofNat n)],
      initLibraries := #[Tests.Gen.VmCore.libCollection #[lib]] }

/-- The cases of the suite named `suite`. -/
def casesFor (suite : String) : Array OracleCase :=
  match suite with
  | "REPEAT" => excChain suite fun f n => closure (selfHandler f) n ++ #[.contExt (.repeat false)]
  | "AGAIN" => excChain suite fun f n => closure (selfHandler f) n ++ #[.contExt (.again false)]
  | "UNTIL" => excChain suite (fun f n => closure (selfHandler f) n ++ #[.until]) ++ nestedConditions suite ++
      sweep suite "nargs" (#[pi 1] ++ closure (k #[pi 0]) 3 ++ #[.until]) 60 60 ++
      sweep suite "deep" (deep 40 ++ #[k #[pi 0], .setContArgs 15 (-1), .until]) 760 70 ++
      -- the implicit `RET` of the body to the loop, with no condition or a wrong one
      sweep suite "ret-no-condition" #[k #[], .until] 30 60 ++
      sweep suite "ret-null-condition" #[k #[.pushNull], .until] 40 70
  | "WHILE" =>
      excChain suite (fun f n => closure (selfHandler f) n ++ #[k #[pi (-1)], .while_]) ++
      (excChain suite fun f n => #[k #[pi (-1)]] ++ closure (selfHandler f) n ++ #[.while_]).map
        (fun c => { c with name := c.name ++ "/body" }) ++
      sweep suite "nargs" (#[pi 1] ++ closure (k #[pi 0]) 3 ++ #[k #[], .while_]) 70 60 ++
      sweep suite "ret-no-condition" #[k #[], k #[], .while_] 40 70
  | "TRY" => sweep suite "nargs" (#[pi 1] ++ closure (k #[pi 0]) 3 ++ #[k #[], .try_]) 70 60
  | "IFNOTJMP" => sweep suite "nargs" (#[pi 0] ++ closure (k #[pi 0]) 3 ++ #[.ifnotjmp]) 60 60
  | "JMPX" => sweep suite "nargs" (closure (k #[pi 0]) 3 ++ #[.jmpx]) 40 70
  | "THROW" =>
      sweep suite "handler-nargs" (closure (k #[pi 0]) 3 ++ #[.popCtr 2, .throw 77]) 60 170
  | "THROWARG" =>
      sweep suite "handler-nargs" (closure (k #[pi 0]) 3 ++ #[.popCtr 2, pi 5, .throwArg 77]) 80 170
  | "RUNVM" => lostLibraries suite
  | "GETGASFEE" => gasPriceCases suite (.tonEnvOp .getGasFee)
  | "GETGASFEESIMPLE" => gasPriceCases suite (.tonEnvOp .getGasFeeSimple)
  | "INDEX" => longTuples suite (.index 0) ++ (longTuples suite (.index 15)).map (fun c => { c with name := c.name ++ "/15" })
  | "QTLEN" => longTuples suite .qtlen
  | "TLEN" => longTuples suite .tlen
  | "ISTUPLE" => longTuples suite .isTuple
  | "LAST" => longTuples suite .last
  | "AND" => digits suite .and_
  | "OR" => digits suite .or
  | "XOR" => digits suite .xor
  | "QAND" => digits suite (.contExt .qand)
  | "QOR" => digits suite (.contExt .qor)
  | "QXOR" => digits suite (.contExt .qxor)
  | "DICTUDEL" => deepDeletes suite (.dictExt (.del true true)) fun _ => #[iv 0]
  | "DICTUDELGET" => deepDeletes suite (.dictExt (.mutGet true true false .del)) fun _ => #[iv 0]
  | "DICTUREMMIN" => deepDeletes suite (.dictGetMinMax 22) fun _ => #[]
  | "DICTUREMMAX" => deepDeletes suite (.dictGetMinMax 30) (fun _ => #[]) (max := true)
  | "DICTUSETGETOPTREF" => deepDeletes suite (.dictExt (.setGetOptRef true true)) fun _ => #[.null, iv 0]
  | "PFXDICTDEL" => deepDeletes suite (.dictExt .pfxDel)
      (fun n => #[.slice (Slice.ofCell (Cell.mkOrdinary (Array.replicate n false) #[]))]) (pfx := true)
  | _ => #[]

end Tests.Gen.Reading
