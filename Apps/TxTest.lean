import Tests.Tx.Real
import Tests.Tx.Coverage
import Tests.Tx.Aborts
import Tests.Tx.Mutate
import Tests.Tx.Replay

/-!
`tvm-lean-tx-test`: whole ordinary transactions of the model against the C++ transaction emulator
(`tools/txoracle/txoracle.py`, `libemulator.so` of `TVMLEAN_TON_BUILD` or `TVMLEAN_EMULATOR_LIB`).
For each case the transaction and the new account must have the same hashes, or both sides fail the
same way. The cases are those of `Tests.Tx.cases`, the real contracts of `Tests.Tx.realCases`
(`tools/txoracle/contracts.txt`) and the branches of `Tests.Tx.coverageCases`; the cases the emulator
aborts on (`Tests.Tx.abortCases`) run in processes of C++ that may die. Options: `--versions a,b,...` (default 0..16), `--filter
<substring>`; `--fuzz <n>` `--seed <s>`: `n` random cases (versions, accounts, contracts with
actions, messages) instead; `--mutate <n>` `--seed <s>`: `n` of the cases with random changes in their cells
(`Tests.Tx.mutatedCases`), each run of C++ in a process that may die: where it does the model must say so
(`unsupported`, "(C++ aborts)"). With `--base DIR FILE` the cases changed are those of `FILE`, transactions of the mainnet
(`tools/replay/cpp.py`; `DIR/cells`: the configurations and libraries).
-/

open TvmLean TvmLean.Tx Tests.Tx

def hexOf (c : Cell) : String :=
  match stdBocSerialize c with
  | .ok b => String.join (b.toList.map fun x =>
      let s := (Nat.toDigits 16 x.toNat).asString
      if s.length = 1 then "0" ++ s else s)
  | .error _ => "?"

/-- What is wrong with the model's outcome, given the answer of C++. -/
def verdictOf (model : Outcome) (ans : TxAnswer) : Option String :=
  match model, ans with
  | .unsupported w, .aborted => if w.endsWith "(C++ aborts)" then none else some s!"unsupported: {w}, C++ aborted"
  | .ok _ _, .aborted => some "[abort] C++ aborted, model ok"
  | .failed r, .aborted => some s!"[abort] C++ aborted, model failed ({r})"
  | .externalNotAccepted e, .aborted => some s!"[abort] C++ aborted, model not accepted ({e})"
  | .unsupported w, _ => some s!"unsupported: {w}"
  | .ok tx acc, .ok tx' acc' =>
      if tx.hashBytes != tx'.hashBytes then some s!"FAIL transaction differs\n  C++   {hexOf tx'}\n  model {hexOf tx}"
      else if acc.hashBytes != acc'.hashBytes then some s!"FAIL account differs\n  C++   {hexOf acc'}\n  model {hexOf acc}"
      else none
  | .externalNotAccepted e, .externalNotAccepted e' =>
      if e == e' then none else some s!"FAIL not accepted with {e}, C++ {e'}"
  | .failed _, .error _ => none
  | .ok _ _, .error e => some s!"FAIL model ok, C++ error: {e}"
  | .failed r, _ => some s!"FAIL model failed ({r}), C++ succeeded"
  | .externalNotAccepted e, _ => some s!"FAIL model: not accepted ({e})"
  | .ok _ _, .externalNotAccepted e => some s!"FAIL C++: not accepted ({e})"

/-- The inputs of a case, to run it again: hexadecimal bags of cells. -/
def caseInputs (c : TxCase) : String :=
  s!"account={cellB64 c.account} msg={cellB64 c.msg} lt={c.lt} now={c.now}" ++
    (match c.libs with | some l => s!" libs={cellB64 l}" | none => "")

/-- `--mutate`: batches of changed cases of `base`, each batch with its own seed. -/
def runMutated (base : Array TxCase) (count seed : Nat) : IO UInt32 := do
  let batch := 500
  let mut bad := 0
  let mut aborted := 0
  let mut same := 0
  let mut kinds : Std.HashMap String Nat := {}
  for b in [0:(count + batch - 1) / batch] do
    let cs := Mutate.mutatedCases base (Nat.min batch (count - b * batch)) (seed + b)
    let answers ← runOracle cs (isolate := true)
    for (c, ans) in cs.zip answers do
      let kind := match ans with
        | .ok _ _ => "ok" | .externalNotAccepted _ => "not-accepted" | .error _ => "error" | .aborted => "aborted"
      kinds := kinds.insert kind ((kinds.getD kind 0) + 1)
      match verdictOf c.emulate ans with
      | none => same := same + 1
      | some v =>
          if v.startsWith "FAIL" then bad := bad + 1 else aborted := aborted + 1
          IO.println s!"[{if v.startsWith "FAIL" then "FAIL" else "note"}] seed={seed + b} {c.name}: {v}\n  {caseInputs c}"
    (← IO.getStdout).flush
  IO.println s!"C++ outcomes: {kinds.toList}"
  IO.println s!"tx mutated: cases={count} same={same} notes={aborted} failures={bad}"
  return if bad = 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  let mutating := args.contains "--mutate"
  let baseFile := (args.dropWhile (· != "--base")).drop 1
  let args := args.map fun a => if a == "--mutate" then "--fuzz" else a
  let rec opt : List String → List Nat × String × Nat × Nat → List Nat × String × Nat × Nat
    | "--versions" :: v :: rest, (_, f, n, sd) => opt rest ((v.splitOn ",").filterMap String.toNat?, f, n, sd)
    | "--filter" :: f :: rest, (vs, _, n, sd) => opt rest (vs, f, n, sd)
    | "--fuzz" :: n :: rest, (vs, f, _, sd) => opt rest (vs, f, n.toNat!, sd)
    | "--seed" :: sd :: rest, (vs, f, n, _) => opt rest (vs, f, n, sd.toNat!)
    | _ :: rest, acc => opt rest acc
    | [], acc => acc
  let (versions, filter, fuzzCount, fuzzSeed) := opt args ((List.range 17), "", 0, 20261020)
  let cfgFile := "tools/txoracle/testnet-config.b64"
  let cfg ← match stdBocDeserialize (base64Decode (← IO.FS.readFile cfgFile).trim) with
    | .ok c => pure c
    | .error _ => throw (IO.userError s!"cannot read {cfgFile}")
  -- a contract that does not assemble would run as empty code on both sides
  if !programsAssemble.isEmpty then
    for e in programsAssemble do IO.eprintln s!"[asm] {e}"
    IO.Process.exit 1
  let real ← match realCases (← loadContracts) cfg versions with
    | .ok r => pure r
    | .error e => throw (IO.userError e)
  if mutating then
    if let dir :: file :: _ := baseFile then
      return ← runMutated (← Replay.loadCases dir file) fuzzCount fuzzSeed
    let base := cases cfg versions ++ real ++ coverageCases cfg versions
    return ← runMutated (base.filter fun c => filter.isEmpty || (c.name.splitOn filter).length > 1) fuzzCount fuzzSeed
  let base := if fuzzCount > 0 then fuzzCases cfg fuzzCount fuzzSeed else cases cfg versions ++ real ++ coverageCases cfg versions
  let all := base.filter (fun c => filter.isEmpty || (c.name.splitOn filter).length > 1)
  -- a cell that does not serialize (more than 1023 bits, ...) is a broken case, not a result
  let broken := all.filter fun c => cellB64 c.account == "" || cellB64 c.msg == ""
  if !broken.isEmpty then
    for c in broken do IO.eprintln s!"[broken case] {c.name}"
    IO.Process.exit 1
  let answers ← runOracle all
  let mut failures := 0
  let mut unsupported : Array String := #[]
  let mut same := 0
  let mut kinds : Std.HashMap String Nat := {}
  for (c, ans) in all.zip answers do
    let verdict := verdictOf c.emulate ans
    let kind := match ans with
      | .ok _ _ => "ok" | .externalNotAccepted _ => "not-accepted" | .error _ => "error" | .aborted => "aborted"
    kinds := kinds.insert kind ((kinds.getD kind 0) + 1)
    match verdict with
    | none => same := same + 1
    | some v =>
        if v.startsWith "unsupported" then unsupported := unsupported.push s!"{c.name}: {v}"
        else
          failures := failures + 1
          IO.println s!"[FAIL] {c.name}: {v}"
  for u in unsupported do IO.println s!"[unsupported] {u}"
  IO.println s!"C++ outcomes: {kinds.toList}"
  IO.println s!"tx: cases={all.size} same={same} unsupported={unsupported.size} failures={failures}"
  -- the cases the emulator aborts on (`Tests.Tx.abortCases`): the oracle in processes that may die
  let aborts := if fuzzCount > 0 then #[] else
    (abortCases cfg versions).filter (fun c => filter.isEmpty || (c.name.splitOn filter).length > 1)
  let mut abortFailures : Nat := 0
  let answers : Array TxAnswer ← if aborts.isEmpty then pure #[] else runOracle aborts (isolate := true)
  for (c, ans) in aborts.zip answers do
    -- a cell flagged special whose bits are not those of a special cell cannot be sent to C++
    let cpp? := match ans with
      | .aborted => none
      | .error e => if (c.name.splitOn "flagged").length > 1 then none else some s!"C++ does not abort: {e}"
      | _ => some "C++ does not abort"
    if let some v := (abortCheck c).orElse fun _ => cpp? then
      abortFailures := abortFailures + 1
      IO.println s!"[FAIL] {c.name}: {v}"
  IO.println s!"tx (C++ aborts): cases={aborts.size} failures={abortFailures}"
  return if failures = 0 && abortFailures = 0 then 0 else 1
