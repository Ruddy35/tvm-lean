import Tests.Tx.Mutate

/-!
# The model's outcome of a transaction against the answer of C++
-/

namespace Tests.Tx

open TvmLean TvmLean.Tx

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
  | .unsupported w, .ok _ _ => some s!"FAIL unsupported: {w}, C++ ok"
  | .unsupported w, .externalNotAccepted e => some s!"FAIL unsupported: {w}, C++ not accepted ({e})"
  | .unsupported w, .error e => some s!"unsupported: {w}, C++ error: {e}"
  | .ok tx acc, .ok tx' acc' =>
      if tx.hashBytes != tx'.hashBytes then some s!"FAIL transaction differs\n  C++   {hexOf tx'}\n  model {hexOf tx}"
      else if acc.hashBytes != acc'.hashBytes then some s!"FAIL account differs\n  C++   {hexOf acc'}\n  model {hexOf acc}"
      else none
  | .externalNotAccepted e, .externalNotAccepted e' =>
      if e == e' then none else some s!"FAIL not accepted with {e}, C++ {e'}"
  | .failed _, .error _ => none
  | .ok _ _, .error e => some s!"FAIL model ok, C++ error: {e}"
  | .failed r, _ => some s!"FAIL model failed ({r}), C++ succeeded"
  | .externalNotAccepted e, .error e' => some s!"FAIL model: not accepted ({e}), C++ error: {e'}"
  | .externalNotAccepted e, .ok _ _ => some s!"FAIL model: not accepted ({e}), C++ ok"
  | .ok _ _, .externalNotAccepted e => some s!"FAIL C++: not accepted ({e})"

/-- The inputs of a case, to run it again: hexadecimal bags of cells. -/
def caseInputs (c : TxCase) : String :=
  s!"account={cellB64 c.account} msg={cellB64 c.msg} lt={c.lt} now={c.now}" ++
    (match c.libs with | some l => s!" libs={cellB64 l}" | none => "")

/-- `count` cases that `gen n seed` makes (`n` of them), in batches, each batch with its own seed; C++ runs each in a process
that may die. Prints the differences, writes their requests (for `txoracle.py`) into the directory `TVMLEAN_DUMP` if it is
set; 1 if there are any. -/
def runBatches (what : String) (gen : Nat → Nat → Array TxCase) (count seed : Nat) : IO UInt32 := do
  let dump? ← IO.getEnv "TVMLEAN_DUMP"
  let batch := 500
  let mut bad := 0
  let mut aborted := 0
  let mut same := 0
  let mut kinds : Std.HashMap String Nat := {}
  for b in [0:(count + batch - 1) / batch] do
    let cs := gen (Nat.min batch (count - b * batch)) (seed + b)
    let answers ← runOracle cs (isolate := true)
    for (c, ans) in cs.zip answers do
      let kind := match ans with
        | .ok _ _ => "ok" | .externalNotAccepted _ => "not-accepted" | .error e => "error: " ++ (e.take 70) | .aborted => "aborted"
      kinds := kinds.insert kind ((kinds.getD kind 0) + 1)
      match verdictOf c.emulate ans with
      | none => same := same + 1
      | some v =>
          if v.startsWith "FAIL" then bad := bad + 1 else aborted := aborted + 1
          if let some dir := dump? then IO.FS.writeFile s!"{dir}/{seed + b}-{c.name.replace "/" "-"}.json" (requestLine c ++ "\n")
          IO.println s!"[{if v.startsWith "FAIL" then "FAIL" else "note"}] seed={seed + b} {c.name}: {v}\n  {caseInputs c}"
    (← IO.getStdout).flush
  IO.println s!"C++ outcomes: {kinds.toList}"
  IO.println s!"tx {what}: cases={count} same={same} notes={aborted} failures={bad}"
  return if bad = 0 then 0 else 1

/-- `--reversion`: cases of `base` under other global versions. -/
def runReversioned (base : Array TxCase) (count seed : Nat) : IO UInt32 :=
  runBatches "reversioned" (Mutate.reversionedCases base) count seed

/-- `--mutate`: changed cases of `base`. -/
def runMutated (base : Array TxCase) (count seed : Nat) : IO UInt32 :=
  runBatches "mutated" (Mutate.mutatedCases base) count seed

end Tests.Tx
