import Tests.Harness.Registry
import TvmLean.Validation.Canon.Result
import TvmLean.Validation.Oracle.Report
import TvmLean.Validation.Oracle.Runner
import TvmLean.Validation.Oracle.Batch

open TvmLean

namespace Tests

structure OracleRunResult where
  caseName : String
  instr : InstrId
  ok : Bool
  comparison? : Option OracleComparison := none
  error? : Option String := none
  deriving Repr

private def assembleCaseCode (c : OracleCase) : Except String Cell := do
  match c.codeCell? with
  | some codeCell => pure codeCell
  | none =>
      match assembleCp0 c.program.toList with
      | .ok cell => pure cell
      | .error e => throw s!"assembleCp0 failed: {reprStr e}"

private def toBocHex (c : Cell) : Except String String := do
  let bytes ←
    match stdBocSerialize c with
    | .ok b => pure b
    | .error e => throw s!"stdBocSerialize failed: {reprStr e}"
  pure (TvmLeanOracleValidate.bytesToHex bytes)

private def valueToToken (v : Value) : Except String String := do
  match v with
  | .int (.num n) => pure (toString n)
  | .int .nan => throw "cannot encode NaN directly in oracle stack token stream"
  | .null => pure "N"
  | .nullCell => throw "cannot encode a cell entry without a cell in oracle stack token stream"
  | .cell c =>
      let hex ← toBocHex c
      pure s!"CB:{hex}"
  | .slice s =>
      -- Oracle CLI accepts only full-cell slice tokens; encode the remaining view as a standalone cell.
      let hex ← toBocHex s.toCellRemaining
      pure s!"SB:{hex}"
  | .builder b =>
      if b.bits.isEmpty && b.refs.isEmpty then
        pure "B"
      else
        let hex ← toBocHex b.finalize
        pure s!"BB:{hex}"
  | .tuple t =>
      if t.isEmpty then
        pure "T"
      else
        throw "non-empty tuples are encoded by valueToTokens"
  | .cont (.quit 0) => pure "K"
  | .cont _ => throw "only quit(0) continuations are supported in oracle stack token stream"

/-- Tokens of one value. A non-empty tuple is its elements' tokens followed by `TUP:<n>`, which the
fift side (`push-token`) turns into `n tuple`; nested tuples follow from the recursion. Fift's
`tuple` takes at most 255 values (`interpret_make_tuple`, fift/words.cpp:1254-1265): a longer tuple
is its first 255 elements and `TUP:255`, then each further element's tokens and `TPUSH` (fift's `,`,
`interpret_tuple_push`). -/
private def valueToTokens (v : Value) : Except String (List String) := do
  match v with
  | .tuple t =>
      if t.isEmpty then
        pure ["T"]
      else
        let mut out : List String := []
        for _hx : x in t.extract 0 255 do
          out := out ++ (← valueToTokens x)
        out := out ++ [s!"TUP:{min t.size 255}"]
        for _hx : x in t.extract 255 t.size do
          out := out ++ (← valueToTokens x) ++ ["TPUSH"]
        pure out
  | _ => pure [← valueToToken v]
termination_by sizeOf v
decreasing_by
  all_goals
    have hmem : x ∈ t := by
      obtain ⟨k, hk, rfl⟩ := Array.mem_extract_iff_getElem.mp _hx
      exact Array.getElem_mem (by omega)
    have h1 := Array.sizeOf_lt_of_mem hmem
    simp_wf
    omega

/-- Whether the oracle can be given `v` on the initial stack: NaN (pushed by the prelude of the code,
`injectNaNPrelude`), or a value with tokens. -/
def oracleStackValueEncodable (v : Value) : Bool :=
  match v with
  | .int .nan => true
  | _ => match valueToTokens v with
    | .ok _ => true
    | .error _ => false

private def stackToTokens (stack : Array Value) : Except String (List String) := do
  let mut out : List String := []
  for v in stack do
    out := out ++ (← valueToTokens v)
  pure out

private def replaceNaNWithPlaceholders (stack : Array Value) : Array Value × Array Nat :=
  Id.run do
    let mut out := stack
    let mut nanIdxs : Array Nat := #[]
    for i in [0:stack.size] do
      match out[i]? with
      | some (.int .nan) =>
          out := out.set! i (.int (.num 0))
          nanIdxs := nanIdxs.push i
      | _ =>
          pure ()
    (out, nanIdxs)

private def injectNaNPrelude (code : Cell) (stack : Array Value) : Except String (Cell × Array Value) := do
  let (stack', nanIdxs) := replaceNaNWithPlaceholders stack
  if nanIdxs.isEmpty then
    return (code, stack')
  let mut prelude : Array Instr := #[]
  for idx in nanIdxs do
    let xchgArg : Nat := stack'.size - idx
    prelude := prelude ++ #[.pushInt .nan, .xchg0 xchgArg, .blkdrop 1]
  let preludeCell ←
    match assembleCp0 prelude.toList with
    | .ok c => pure c
    | .error e => throw s!"assembleCp0 failed while building NaN prelude: {reprStr e}"
  let code' : Cell := Cell.mkOrdinary (preludeCell.bits ++ code.bits) (preludeCell.refs ++ code.refs)
  pure (code', stack')

private def applyInitCregs (regs : Regs) (init : OracleInitCregs) : Regs :=
  { c0 := init.c0.getD regs.c0
    c1 := init.c1.getD regs.c1
    c2 := init.c2.getD regs.c2
    c3 := init.c3.getD regs.c3
    c4 := init.c4.getD regs.c4
    c5 := init.c5.getD regs.c5
    c7 := regs.c7 }

private def oracleSeedState (code : Cell) (initStack : Array Value) : VmState :=
  match TvmLeanOracleValidate.runLean code initStack 0 with
  | .halt _ st => st
  | .continue st => st

private def leanInitState (code : Cell) (c : OracleCase) : VmState :=
  let seed := oracleSeedState code c.initStack
  let regs0 := applyInitCregs seed.regs c.initCregs
  let regs :=
    if c.initC7.isEmpty then
      regs0
    else
      { regs0 with c7 := c.initC7 }
  { seed with
    stack := c.initStack
    regs := regs
    libraries := c.initLibraries
    gas := GasLimits.ofLimits c.gasLimits.gasLimit c.gasLimits.gasMax c.gasLimits.gasCredit }

private def runLeanCase (code : Cell) (c : OracleCase) : StepResult :=
  VmState.run c.fuel (leanInitState code c)

/-- The state the Lean model runs the case `c` from in `runOracleCase`: its code with the NaN
prelude, its stack, registers, `c7`, libraries and gas limits, at the process's global version. For
generators that derive cases from a case's run on the model (`Tests.Gen.GasSweep`). -/
def oracleLeanInitState (c : OracleCase) : Except String VmState := do
  let code0 ← assembleCaseCode c
  let (code, initStack) ← injectNaNPrelude code0 c.initStack
  pure (leanInitState code { c with initStack := initStack })

private def leanCanonResult (res : StepResult) : Except String CanonResult := do
  match res with
  | .halt exitCode stF =>
      let (c4Out, c5Out) := TvmLeanOracleValidate.leanOutCells stF
      pure (CanonResult.ofLeanState (~~~ exitCode) stF.gas.gasConsumed c4Out c5Out stF.stack)
  | .continue _ =>
      throw "Lean execution did not halt within fuel"

private def oracleCanonResult (out : TvmLeanOracleValidate.OracleOut) : CanonResult :=
  CanonResult.ofOracleRaw out.exitRaw out.gasUsed out.c4Hash out.c5Hash out.stackTop

/-- What `runOracleCase` hands to Fift `runvmx` for the case `c`: the code cell (with the NaN
prelude, if any), the stack tokens (and the `c7` tokens with `SETC7`) and the gas limit. For
tools that rerun a case on C++ elsewhere (`tools/klee`: `--dump-cases`). -/
def oracleCaseInvocation (c : OracleCase) : Except String (Cell × List String × Int) := do
  let code0 ← assembleCaseCode c
  let (code, initStack) ← injectNaNPrelude code0 c.initStack
  let toks ← stackToTokens initStack
  let toks ←
    if c.initC7.isEmpty then pure toks
    else pure (toks ++ (← valueToTokens (.tuple c.initC7)) ++ ["SETC7"])
  pure (code, toks, c.gasLimits.gasLimit + c.gasLimits.gasCredit)

/-- Hex of the standard BOC of `c`, as the oracle gets it. -/
def cellBocHex (c : Cell) : Except String String :=
  toBocHex c

/-- The line of a case's result in the record of `recordOracleResults`. A few generated case names
hold the `repr` of a value, line breaks included: they are written as `\n`. -/
private def oracleRecordLine (r : OracleRunResult) : String :=
  let res :=
    match r.comparison? with
    | some cmp =>
        let o := cmp.oracle
        "\t".intercalate ([toString o.exitRaw, toString o.gasUsed, o.c4Hash, o.c5Hash,
          toString o.stackTop.size] ++ o.stackTop.toList)
    | none => "ERROR\t" ++ ((r.error?.getD "").splitOn "\n").headD ""
  s!"{r.instr.name}\t{r.caseName.replace "\n" "\\n"}\t{res}\n"

/-- With env `TVMLEAN_ORACLE_RECORD=<file>`: appends to the file a line per result of `rs`, in
order: the case's instruction and name, then the C++ result the comparison saw (exit code, gas, `c4`
and `c5` hashes, stack depth, the stack from the top: the oracle's lines, none with a line break),
or `ERROR` and the first line of the error for a case without one (it failed before or in the C++
run). The lines of a call are written at once;
with `--jobs 1` the file follows the run case by case. For checking that a change in how C++ is run
leaves every result as it was. -/
def recordOracleResults (rs : Array OracleRunResult) : IO Unit := do
  let some path ← IO.getEnv "TVMLEAN_ORACLE_RECORD" | pure ()
  let h ← IO.FS.Handle.mk path .append
  h.putStr (String.join (rs.map oracleRecordLine).toList)
  h.flush

/-- A case `runOracleCase` has run on the Lean model: the run of `runvmx` it makes and the model's
result. -/
private structure PreparedCase where
  inv : TvmLeanOracleValidate.OracleInvocation
  leanCanon : CanonResult

/-- `runOracleCase` up to the C++ run: the case's code with the NaN prelude, its stack and `c7` as
oracle tokens, its run on the Lean model; or the failure of one of them. -/
private def prepareOracleCase (c : OracleCase) : Except OracleRunResult PreparedCase := do
  let fail (e : String) : OracleRunResult :=
    { caseName := c.name, instr := c.instr, ok := false, error? := some e }
  let codeCell0 ← (assembleCaseCode c).mapError fail
  let (codeCell, initStack) ← (injectNaNPrelude codeCell0 c.initStack).mapError fail
  let stackTokens ← (stackToTokens initStack).mapError fail
  -- a case's own c7 is passed after the stack: its tokens, then SETC7 (fift uses it instead of default-c7)
  let stackTokens ←
    if c.initC7.isEmpty then
      pure stackTokens
    else
      pure (stackTokens ++ (← (valueToTokens (.tuple c.initC7)).mapError fail) ++ ["SETC7"])
  let leanCase : OracleCase := { c with initStack := initStack }
  let leanCanon ← (leanCanonResult (runLeanCase codeCell leanCase)).mapError fail
  pure
    { inv :=
        { code := codeCell
          stackArgs := stackTokens
          libraries := c.initLibraries
          gasLimit := c.gasLimits.gasLimit + c.gasLimits.gasCredit }
      leanCanon }

/-- `runOracleCase` after the C++ run: the comparison of the model's result with C++'s, or the
failure of the C++ run. -/
private def finishOracleCase (c : OracleCase) (p : PreparedCase)
    (oracleRes : Except IO.Error TvmLeanOracleValidate.OracleOut) : OracleRunResult :=
  match oracleRes with
  | .error e =>
      { caseName := c.name, instr := c.instr, ok := false, error? := some s!"oracle run failed: {e.toString}" }
  | .ok oracleOut =>
      let cmp := compareCanonResults p.leanCanon (oracleCanonResult oracleOut)
      if cmp.ok then
        { caseName := c.name, instr := c.instr, ok := true, comparison? := some cmp }
      else
        let msg :=
          match cmp.mismatch? with
          | some mismatch => mismatch.message
          | none => "oracle comparison failed"
        { caseName := c.name
          instr := c.instr
          ok := false
          comparison? := some cmp
          error? := some msg }

/--
  Executes a single case on Lean and on Fift `runvmx` (a `fift` process of its own), then compares
  full canonical results (and records the result: `recordOracleResults`).
-/
def runOracleCase (c : OracleCase) : IO OracleRunResult := do
  let r ←
    match prepareOracleCase c with
    | .error r => pure r
    | .ok p => pure (finishOracleCase c p (← TvmLeanOracleValidate.runOracleAlone p.inv))
  recordOracleResults #[r]
  pure r

/-- `runOracleCase` of every case of `cs`, in order. The C++ runs go through
`TvmLeanOracleValidate.runOracleMany`: many cases to a `fift` process, each result the one of a
process of its own. With `TVMLEAN_ORACLE_BATCH=0`: `runOracleCase`, a process per case. -/
def runOracleCases (cs : Array OracleCase) : IO (Array OracleRunResult) := do
  if (← TvmLeanOracleValidate.oracleBatchSize) ≤ 1 then
    return (← cs.mapM runOracleCase)
  let prepared := cs.map fun c => (c, prepareOracleCase c)
  let invs := prepared.filterMap fun (_, p) => p.toOption.map (·.inv)
  let outs ← TvmLeanOracleValidate.runOracleMany invs
  let mut rs : Array OracleRunResult := Array.mkEmpty cs.size
  let mut k : Nat := 0
  for (c, p) in prepared do
    match p with
    | .error r => rs := rs.push r
    | .ok p =>
        rs := rs.push (finishOracleCase c p (outs[k]?.getD (.error (IO.userError "oracle batch: no result"))))
        k := k + 1
  recordOracleResults rs
  pure rs

end Tests
