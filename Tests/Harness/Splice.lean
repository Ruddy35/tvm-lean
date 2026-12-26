import Tests.Harness.Registry
import Tests.Harness.OracleHarness
import Tests.Harness.FuzzHarness
import Tests.Harness.Gen.DictShape
import Tests.Harness.Gen.Digits

/-!
# Oracle cases put together from others

The cases of the suites run an instruction alone or a small program around it. `spliceCases` joins the code of one to four of
them, drawn at random from all suites, into one program on their stacks together: every instruction then runs in the state the
others left (registers, gas already spent, loaded cells, libraries, exceptions under a handler). The joined code is put as it
is, or in `TRY`, a loop or a called reference, and that in `RUNVM` with a random mode or in two of them; a few bits of the code are flipped, a few values of the stack moved,
and the gas limit cut, in some of the cases. In half of the cases each piece gets a stack of its own: the code drops what the
one before it left, pushes the values of its case and runs it under a handler, so that it does what its case is about in the
state (registers, gas, loaded cells and libraries) all the others left. Model and C++ must agree on all of them.
-/

namespace Tests.Splice

open TvmLean

def pickFrom (xs : Array α) (d : α) (rng : StdGen) : α × StdGen :=
  let (i, rng) := randNat rng 0 (xs.size - 1)
  (xs[i]?.getD d, rng)

def instrBits (is : List Instr) : BitString × Array Cell :=
  is.foldl (fun acc i => match encodeCp0Code i with
    | .ok (b, r) => (acc.1 ++ b, acc.2 ++ r)
    | .error _ => acc) (#[], #[])

/-- The pieces one after another: in one cell while they fit, the rest in the last reference, to which the code jumps
at its end. -/
def chainCode : List Cell → Cell
  | [] => Cell.empty
  | [c] => c
  | c :: rest =>
    let r := chainCode rest
    if !c.special && !r.special && c.bits.size + r.bits.size ≤ 1023 && c.refs.size + r.refs.size ≤ 4 then
      Cell.mkOrdinary (c.bits ++ r.bits) (c.refs ++ r.refs)
    else if c.special || c.refs.size ≥ 4 then
      -- no room for the reference: the piece is called
      let (b, rs) := instrBits [.pushRefCont c, .execute]
      Cell.mkOrdinary b (rs ++ #[r])
    else Cell.mkOrdinary c.bits (c.refs.push r)

/-- Code pieces that push `v`; `none` for a value code cannot make (a continuation). -/
private def pushValue : Nat → Value → Option (List Cell)
  | 0, _ => none
  | fuel + 1, v =>
    let one (is : List Instr) : Option (List Cell) := let (b, r) := instrBits is; some [Cell.mkOrdinary b r]
    match v with
    | .null => one [.pushNull]
    | .int .nan => one [.pushInt (.num 0), .pushInt (.num 0), .divMod 1 0 false true]
    | .int n => one [.pushInt n]
    | .cell c => one [.pushRef c]
    | .slice s => one [.pushRefSlice s.toCellRemaining]
    | .builder b => one ([.pushRefSlice (Cell.mkOrdinary b.bits b.refs), .newc] ++ [.stSlice false false])
    | .tuple vs => do
      if vs.size > 15 then none
      let ps ← vs.toList.mapM (pushValue fuel)
      return ps.flatten ++ (← one [.tupleOp (.mktuple vs.size)])
    | _ => none

/-- The pieces, each on the stack of its own case and under a handler that does nothing. -/
def separate (pieces : List (Cell × Array Value)) : Option (List Cell) := do
  let mk (is : List Instr) : Cell := let (b, r) := instrBits is; Cell.mkOrdinary b r
  let parts ← pieces.mapM fun (code, stack) => do
    let ps ← stack.toList.mapM (pushValue 5)
    return [mk [.depth, .dropX]] ++ ps.flatten ++ [mk [.pushRefCont code, .pushRefCont (mk []), .try_]]
  return parts.flatten

/-- `code` in a construct that runs it. -/
def wrap (code : Cell) (k : Nat) : Cell :=
  let mk (is : List Instr) : Cell := let (b, r) := instrBits is; Cell.mkOrdinary b r
  let handler := mk [.pushInt (.num 77)]
  match k with
  | 0 => mk [.pushRefCont code, .pushRefCont handler, .try_]
  | 1 => mk [.pushRefCont code, .execute, .depth]
  | 2 => mk [.pushInt (.num 2), .pushRefCont code, .contExt (.repeat false)]
  | 3 => mk [.pushRefCont code, .pushRefCont handler, .tryArgs 2 1, .depth]
  | 4 => mk [.pushRefCont code, .contExt (.atexit), .pushInt (.num 1)]
  | _ => code

/-- `code` in a child VM (`RUNVM`, from version 4) on the whole stack, with a random mode: the data, `c7`, the limits and the number
of values returned are there as far as the mode asks for them. -/
def inRunvm (code : Cell) (rng0 : StdGen) : Cell × StdGen := Id.run do
  let mut rng := rng0
  let (mode, r) := randNat rng 0 511
  let (ret, r) := randNat r 0 5
  let limit (rng : StdGen) : Nat × StdGen :=
    let (k, r) := randNat rng 0 3
    if k = 0 then randNat r 1 1500 else if k = 1 then randNat r 1500 20000 else (1000000, r)
  let (gas, r) := limit r
  let (gasMax, r) := limit r
  let (x, r) := randBool r
  rng := r
  let int (n : Nat) : Instr := .pushInt (.num (Int.ofNat n))
  let has (b : Nat) (i : Instr) : List Instr := if mode &&& b != 0 then [i] else []
  let is := [Instr.depth, .pushRefSlice code] ++ has 256 (int ret) ++ has 4 (.pushCtr 4) ++ has 16 (.pushCtr 7) ++ has 8 (int gas) ++
    has 64 (int gasMax) ++ (if x then [int mode, .contExt .runvmx] else [.contExt (.runvm mode)])
  let (b, refs) := instrBits is
  return (Cell.mkOrdinary b refs, rng)

/-- `inRunvm` for three cases in ten, one of them a child of a child. -/
def maybeInRunvm (code : Cell) (rng0 : StdGen) : Cell × String × StdGen :=
  let (k, rng) := randNat rng0 0 9
  if k > 2 then (code, "", rng) else
    let (c, rng) := inRunvm code rng
    if k > 0 then (c, "/runvm", rng) else
      let (c, rng) := inRunvm c rng
      (c, "/runvm2", rng)

def flipBits (c : Cell) (n : Nat) (rng : StdGen) : Cell × StdGen := Id.run do
  let mut c := c
  let mut rng := rng
  for _ in [0:n] do
    if c.bits.size > 0 && !c.special then
      let (i, r) := randNat rng 0 (c.bits.size - 1)
      rng := r
      c := Cell.mkOrdinary (c.bits.set! i (!c.bits[i]!)) c.refs
  return (c, rng)

/-- One joined case from the pool. -/
def splice (pool : Array (OracleCase × Cell)) (i : Nat) (rng0 : StdGen) : Option OracleCase × StdGen := Id.run do
  let mut rng := rng0
  let (n, r) := pickFrom #[1, 2, 2, 3, 3, 4] 2 rng
  rng := r
  let mut codes : List Cell := []
  let mut stack : Array Value := #[]
  let mut libs : Array Cell := #[]
  let mut regs : OracleInitCregs := {}
  let mut c7 : Array Value := #[]
  let mut names : List String := []
  let mut own : List (Cell × Array Value) := []
  let mut fuel := 0
  for _ in [0:n] do
    let (k, r) := randNat rng 0 (pool.size - 1)
    rng := r
    if let some (c, code) := pool[k]? then
      let (flips, r) := pickFrom #[0, 0, 0, 0, 0, 1, 1, 2] 0 rng
      let (code, r) := flipBits code flips r
      rng := r
      codes := codes ++ [code]
      own := own ++ [(code, c.initStack)]
      -- the first piece finds its stack on top
      stack := c.initStack ++ stack
      libs := libs ++ c.initLibraries
      if !c.initC7.isEmpty then c7 := c.initC7
      regs := c.initCregs
      fuel := Nat.max fuel c.fuel
      names := names ++ [s!"{c.instr.name}/{c.name}"]
  if n > 1 then regs := {}
  let (w, r) := pickFrom #[0, 1, 2, 3, 4, 9, 9, 9, 9, 9] 9 rng
  rng := r
  let (sep, r) := randBool rng
  rng := r
  if sep then
    if let some ps := separate own then
      codes := ps
      stack := #[]
  let (code, child, r) := maybeInRunvm (wrap (chainCode codes) w) rng
  rng := r
  -- a value moved, doubled or dropped
  let (s, r) := randNat rng 0 9
  rng := r
  if s ≤ 2 && stack.size > 0 then
    let (a, r) := randNat rng 0 (stack.size - 1)
    let (b, r) := randNat r 0 (stack.size - 1)
    rng := r
    let va := stack[a]!
    let vb := stack[b]!
    stack := if s = 0 then (stack.set! a vb).set! b va else if s = 1 then stack.push va else stack.set! a vb
  let (g, r) := randNat rng 0 9
  let (lim, r) := if g ≤ 6 then (100000, r) else if g ≤ 8 then randNat r 20 1500 else randNat r 1 100
  rng := r
  if stack.size > 200 || libs.size > 8 || stack.any (fun v => match v with | .cont _ | .nullCell => true | _ => false) then
    return (none, rng)
  return (some { name := s!"splice/{i}/{if sep then "own" else "one"}/w{w}{child}/" ++ String.intercalate " + " names, instr := { name := "SPLICE" }, codeCell? := some code,
                 initStack := stack, initCregs := regs, initC7 := c7, initLibraries := libs,
                 gasLimits := { gasLimit := Int.ofNat lim, gasMax := Int.ofNat lim, gasCredit := 0 }, fuel }, rng)

private def describe (c : OracleCase) : String :=
  let code := match (c.codeCell?.map cellBocHex) with | some (.ok h) => h | _ => "?"
  let stack := match oracleCaseInvocation c with | .ok (_, args, _) => String.intercalate " " args | .error e => s!"({e})"
  s!"  gas={c.gasLimits.gasLimit} libs={c.initLibraries.size} code={code}\n  stack={stack}"

/-- The cases with their code. -/
def poolOf (cases : Array OracleCase) : Array (OracleCase × Cell) :=
  cases.filterMap fun c =>
    match c.codeCell? with
    | some cc => some (c, cc)
    | none => match assembleCp0 c.program.toList with | .ok cc => some (c, cc) | .error _ => none

/-- Runs the cases on the model and C++, prints those on which they differ; adds to the numbers of cases run, skipped, failed. -/
def report (seed : Nat) (cs : Array OracleCase) (sum : Nat × Nat × Nat) : IO (Nat × Nat × Nat) := do
  let mut (ran, skipped, bad) := sum
  let rs ← runOracleCases cs
  for (c, r) in cs.zip rs do
    if r.ok then ran := ran + 1
    else if r.comparison?.isNone then
      skipped := skipped + 1
      if skipped ≤ 5 then IO.println s!"[skipped] seed={seed} {c.instr.name}/{c.name}: {(r.error?.getD "").take 160}"
    else
      ran := ran + 1
      bad := bad + 1
      IO.println s!"[FAIL] seed={seed} {c.instr.name}/{c.name}: {r.error?.getD ""}\n{describe c}"
  (← IO.getStdout).flush
  return (ran, skipped, bad)

/-- `count` joined cases (seed `seed`) of the pool, in batches; prints those on which the model and C++ differ, and returns
their number. -/
def run (cases : Array OracleCase) (count seed : Nat) : IO Nat := do
  let pool := poolOf cases
  let batch := 2000
  let mut sum := (0, 0, 0)
  for b in [0:(count + batch - 1) / batch] do
    let mut rng := mkStdGen (seed + b)
    let mut cs : Array OracleCase := #[]
    for i in [0:Nat.min batch (count - b * batch)] do
      let (c?, r) := splice pool i rng
      rng := r
      if let some c := c? then cs := cs.push c
    sum ← report (seed + b) cs sum
  IO.println s!"spliced: cases={sum.1} skipped={sum.2.1} failures={sum.2.2}"
  return sum.2.2

/-- The cases `casesOf` makes for every suite, in batches over the suites; `what` for the summary. -/
def runGenerated (what : String) (suites : Array InstrSuite) (seed : Nat) (casesOf : InstrSuite → Array OracleCase) : IO Nat := do
  let mut sum := (0, 0, 0)
  let mut cs : Array OracleCase := #[]
  for s in suites do
    cs := cs ++ casesOf s
    if cs.size ≥ 2000 then
      sum ← report seed cs sum
      cs := #[]
  if !cs.isEmpty then sum ← report seed cs sum
  IO.println s!"spliced: {what}, cases={sum.1} skipped={sum.2.1} failures={sum.2.2}"
  return sum.2.2

end Tests.Splice
