import Apps.Pipe.Mutants
import TvmLean.Validation.Oracle.Runner

/-!
# `tvm-lean-pipe`: what the gates of the pipeline ask of concrete transactions

    tvm-lean-pipe JOB.json OUT.json

Run by tools/pipeline/gates.py. The job has the code, the states of the account, the messages, the rules as data (`TvmLean.Pipe.Rule`); a rule
is decided by `Rule.check` and `Rule.speaks` (TvmLean/Proofs/Pipe/Check.lean), whose `false` and `true` are proved to mean what they say.

* `runs`: each message on its state: what the transaction does, which rules speak of it, which it breaks; and, if asked, what each rule says
  of the same transaction with another outcome (`stub`: the outcome of a code that may do anything);
* `places`, `reached`: the instructions of the code, and those a run came to;
* `mutants`: every broken copy of the code, with the messages on which it does something else, what, and which rules it breaks there;
* with `"what": "dis"`: the instructions only.
-/

open Lean TvmLean TvmLean.Tx TvmLean.Pipe Pipe

/-! ## Input -/

def cellOfB64 (s : String) : Except String Cell := do
  match stdBocDeserialize (Tests.Tx.base64Decode s) with
  | .ok c => .ok c
  | .error _ => .error "a bag of cells that cannot be read"

def getCell (j : Json) (k : String) : Except String Cell := do cellOfB64 (← j.getObjValAs? String k)

def adrOf (s : String) : Except String (Int × BitString) := do
  let [w, h] := s.splitOn ":" | throw s!"an address: {s}"
  let some w := w.toInt? | throw s!"an address: {s}"
  let n := h.toList.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10)) 0
  return (w, natToBits n 256)

def msgOf (j : Json) : Except String Msg := do
  match ← j.getObjValAs? String "kind" with
  | "internal" =>
    let src ← adrOf (← j.getObjValAs? String "from")
    let value ← j.getObjValAs? Nat "value"
    let bounce ← j.getObjValAs? Bool "bounce"
    let bounced ← j.getObjValAs? Bool "bounced"
    return .internal src value bounce bounced (← getCell j "body")
  | "external" => return .external (← getCell j "body")
  | "tick" => return .tick false
  | "tock" => return .tick true
  | k => throw s!"a message of the kind {k}"

/-! ## Output -/

def hexOfBits (b : BitString) : String :=
  let n := bitsToNat (b ++ Array.replicate ((4 - b.size % 4) % 4) false)
  let d := Nat.toDigits 16 n
  String.mk (List.replicate ((b.size + 3) / 4 - d.length) '0' ++ (if b.isEmpty then [] else d))

/-- An address as people write it, or its bits. -/
def adrShown (b : BitString) : String :=
  if b.size == 267 && b.extract 0 3 == #[true, false, false] then s!"{bitsToIntSignedTwos (b.extract 3 11)}:{hexOfBits (b.extract 11 267)}"
  else if b == #[false, false] then "none" else s!"bits:{b.size}:{hexOfBits b}"

def shown : Val → Json
  | .num n => toJson n
  | .int x => toJson x
  | .addr a => adrShown a.bits
  | .optAddr (some a) => adrShown a.bits
  | .optAddr none => "none"
  | .cell c => s!"cell {(hexOfBits (natToBits (bytesToNatBE c.hashBytes) 256)).take 12}"
  | .dict none => "empty"
  | .dict (some c) => s!"dictionary {(hexOfBits (natToBits (bytesToNatBE c.hashBytes) 256)).take 12}"

def outShown (o : OutMsg) : Json := Json.mkObj [("to", adrShown o.dest), ("value", o.value.grams), ("bounce", o.bounce), ("external", o.external),
  ("op", hexOfBits ((if o.body.readBits 1 == #[true] then Slice.ofCell o.body.cell.refs[o.body.refPos]! else o.body.advanceBits 1).readBits 32))]

/-! ## The outcomes of a code that may do anything -/

/-- The cell of a part with these values, and what the cell `c` has after them. -/
def writePart (p : TvmLean.Pipe.Part) (vs : List Val) (c : Cell) : Option Cell := do
  let fs ← fields p.tys vs
  let (_, b, r) ← readTys p.tys c.bits c.refs
  let bits := Layout.bitsOf fs ++ b
  let refs := Layout.refsOf fs ++ r
  if bits.size > 1023 || refs.size > 4 then none else some (Cell.mkOrdinary bits refs)

/-- The data with the value of the field `i` replaced: its cell written again, and the cells that refer to it. -/
partial def writeField (shape : Shape) (data : Cell) (vs : List Val) (i : Nat) (v : Val) : Option Cell := Id.run do
  let vs := vs.set i v
  let mut first := 0
  for p in shape do
    let n := p.tys.length
    if first ≤ i && i < first + n then
      match p.slot with
      | none => return writePart p ((vs.drop first).take n) data
      | some j =>
        let some (.cell c) := vs[j]? | return none
        let some c := writePart p ((vs.drop first).take n) c | return none
        return writeField shape data vs j (.cell c)
    first := first + n
  return none

def strangerWc : Int := 0
def strangerHash : Nat := 0xe5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5

/-- Other values of a field. -/
def others : Ty → Val → List (String × Val)
  | .uint n, .num x => (if x + 1 < 2 ^ n then [("+1", .num (x + 1))] else []) ++ (if 0 < x then [("-1", .num (x - 1)), ("0", .num 0)] else []) ++
      (if x + 1 < 2 ^ n then [("max", .num (2 ^ n - 1))] else [])
  | .coins, .num x => [("+1", .num (x + 1))] ++ (if 0 < x then [("-1", .num (x - 1)), ("0", .num 0)] else []) ++ [("max", .num (2 ^ 120 - 1))]
  | .int n, .int x => [("0", .int 0), ("-1", .int (-1)), ("max", .int (2 ^ (n - 1) - 1))].filter fun (_, v) => v != .int x
  | .addr, .addr _ => [("stranger", .addr ⟨strangerWc, strangerHash⟩)]
  | .optAddr, .optAddr a => [("stranger", .optAddr (some ⟨strangerWc, strangerHash⟩))] ++ (if a.isSome then [("none", .optAddr none)] else [])
  | .cell, .cell _ => [("other", .cell (Cell.mkOrdinary (natToBits 0x5eed5eed 32) #[]))]
  | .dict _, .dict r => if r.isSome then [("empty", .dict none)] else []
  | _, _ => []

/-- An action list that sends so many messages, whatever they are, with a `SETCODE` before them or not. -/
def actsOf (n : Nat) (installs : Bool := false) : Cell :=
  (List.range n).foldl (fun prev _ => Cell.mkOrdinary (natToBits 0x0ec3c86d 32 ++ natToBits 0 8) #[prev, Cell.empty])
    (if installs then Cell.mkOrdinary (natToBits 0xad4de08e 32) #[Cell.empty, Cell.empty] else Cell.empty)

/-- The outcomes near one: what is other, as the part of the outcome and how; the data, the messages, the actions. -/
def near (shape : Shape) (e : Env) (new : Cell) (outs : List OutMsg) : List (String × String × Cell × List OutMsg × Cell) := Id.run do
  let stranger : Layout.Addr := ⟨strangerWc, strangerHash⟩
  let empty := Slice.ofCell (Cell.mkOrdinary #[false])
  let toStranger : OutMsg :=
    { external := false, src := e.myAddr.bits, dest := stranger.bits, value := { grams := e.balance }, createdLt := 0, createdAt := e.now, init := empty, body := empty }
  let same := actsOf outs.length
  let mut r := [("sent", "one more message", new, outs ++ [toStranger], actsOf (outs.length + 1)), ("code", "installed", new, outs, actsOf outs.length true)]
  if let some vs := shape.read new then
    for (t, i) in (shape.flatMap (·.tys)).zipIdx do
      for (how, v) in others t (vs.getD i default) do
        if let some c := writeField shape new vs i v then
          r := (s!"field {i}", how, c, outs, same) :: r
  for (o, k) in outs.zipIdx do
    let put (o : OutMsg) := outs.set k o
    r := (s!"out {k} sent", "not sent", new, outs.eraseIdx k, actsOf (outs.length - 1)) :: r
    r := (s!"out {k} to", "stranger", new, put { o with dest := stranger.bits }, same) :: r
    if !o.external then
      r := (s!"out {k} sent", "twice", new, outs ++ [o], actsOf (outs.length + 1)) :: r
      if o.value.grams != e.balance then r := (s!"out {k} value", "all the balance", new, put { o with value := { grams := e.balance } }, same) :: r
      r := (s!"out {k} value", "+1", new, put { o with value := { grams := o.value.grams + 1 } }, same) :: r
      if 0 < o.value.grams then r := (s!"out {k} value", "-1", new, put { o with value := { grams := o.value.grams - 1 } }, same) :: r
      r := (s!"out {k} bounce", "turned", new, put { o with bounce := !o.bounce }, same) :: r
  return r

/-! ## The gates -/

structure Job where
  world : World
  code : Cell
  states : Array State
  cases : Array (Nat × Msg)
  always : Always
  rules : Array Rule
  /-- how many of the rules, the first, are asked about other outcomes and about the broken copies -/
  main : Nat
  stub : Bool
  mutants : Bool
  /-- the data after each run too -/
  full : Bool
  /-- other outcomes of a case, somebody's: the data after it, the messages (to, value, whether it bounces) -/
  outcomes : Array (Nat × Cell × List (BitString × Nat × Bool))

def Job.parse (j : Json) : IO (Except String Job) := do
  let r : Except String Job := do
    let cfg0 ← getCell j "config"
    let cfgCell := match j.getObjValAs? Nat "gv" with
      | .ok v => Tests.Tx.withVersion cfg0 v 0x2ee
      | .error _ => cfg0
    let some cfg := Config.decode cfgCell | throw "the configuration"
    let (wc, addr) ← adrOf (← j.getObjValAs? String "address")
    let libs ← match j.getObjVal? "libs" with
      | .ok (.str s) => some <$> cellOfB64 s
      | _ => pure none
    let states ← (← j.getObjValAs? (Array Json) "states").mapM fun s => do return { data := ← getCell s "data", balance := ← s.getObjValAs? Nat "balance" }
    let cases ← (← j.getObjValAs? (Array Json) "cases").mapM fun c => do return (← c.getObjValAs? Nat "state", ← msgOf c)
    let rules ← j.getObjValAs? (Array Rule) "rules"
    let outcomes ← ((j.getObjValAs? (Array Json) "outcomes").toOption.getD #[]).mapM fun o => do
      let outs ← (← o.getObjValAs? (Array Json) "outs").mapM fun m => do
        let (w, h) ← adrOf (← m.getObjValAs? String "to")
        return ((Layout.Addr.mk w (bitsToNat h)).bits, ← m.getObjValAs? Nat "value", ← m.getObjValAs? Bool "bounce")
      return (← o.getObjValAs? Nat "case", ← getCell o "data", outs.toList)
    return { world := { cfgCell, cfg, libs, wc, addr, now := ← j.getObjValAs? Nat "now" }, code := ← getCell j "code", states, cases,
             always := ← j.getObjValAs? Always "always", rules, main := (j.getObjValAs? Nat "main").toOption.getD rules.size,
             stub := (j.getObjValAs? Bool "stub").toOption.getD false, mutants := (j.getObjValAs? Bool "mutants").toOption.getD false,
             full := (j.getObjValAs? Bool "full").toOption.getD false, outcomes }
  return r

/-- The rules with these numbers that the outcome breaks. -/
def Job.breaks (j : Job) (n : Nat) (e : Env) (old new acts : Cell) (outs : List OutMsg) : Array Nat :=
  (Array.range n).filter fun i => !(j.rules[i]!.check e old new acts outs)

def Job.state (j : Job) (c : Nat × Msg) : State := j.states[c.1]!

def Job.runJson (j : Job) (c : Nat × Msg) (r : Except String Ran) : Json := Id.run do
  let s := j.state c
  match r with
  | .error w => return Json.mkObj [("effect", "none"), ("why", w), ("speaks", toJson (#[] : Array Nat)), ("broken", toJson (#[] : Array Nat))]
  | .ok r =>
    let (new, acts) := r.committed.getD (s.data, Cell.empty)
    let mut o : List (String × Json) := [("effect", if r.done then "done" else if r.committed.isSome then "committed" else "none"), ("exit", toJson r.exit), ("accepted", r.accepted),
      ("why", r.why), ("sender", adrShown r.env.sender), ("balance", r.env.balance), ("value", r.env.value), ("fees", r.fees),
      ("same", checkCase j.world j.code s c.2)]
    if r.committed.isSome then
      o := o ++ [("speaks", toJson ((Array.range j.rules.size).filter fun i => j.rules[i]!.speaks r.env s.data new acts r.outs)),
        ("broken", toJson (j.breaks j.rules.size r.env s.data new acts r.outs)), ("always", j.always.check new)]
      let vs := fun d => toJson (((j.always.shape.read d).map (·.map shown)).getD [])
      o := o ++ [("outs", toJson (r.outs.map outShown)), ("changed", new != s.data), ("news", vs new)]
      if j.full then o := o ++ [("data", toJson (Tests.Tx.cellB64 (r.data s.data)))]
    else o := o ++ [("speaks", toJson (#[] : Array Nat)), ("broken", toJson (#[] : Array Nat))]
    if j.stub then
      let (new, outs) := if r.done then (new, r.outs) else (s.data, [])
      o := o ++ [("near", Json.arr ((near j.always.shape r.env new outs).toArray.map fun (part, how, new, outs, acts) =>
        Json.mkObj [("part", part), ("how", how), ("always", j.always.check new), ("broken", toJson (j.breaks j.main r.env s.data new acts outs))]))]
    return Json.mkObj o

/-- What the rules say of an outcome somebody made up, of the transaction of a case. -/
def Job.outcomeJson (j : Job) (o : Nat × Cell × List (BitString × Nat × Bool)) : Json := Id.run do
  let c := j.cases[o.1]!
  let s := j.state c
  let .ok r := runCase j.world j.code s c.2 | return Json.mkObj [("why", "no transaction")]
  let empty := Slice.ofCell (Cell.mkOrdinary #[false])
  let outs : List OutMsg := o.2.2.map fun (dest, value, bounce) =>
    { external := false, src := r.env.myAddr.bits, dest, value := { grams := value }, bounce, createdLt := 0, createdAt := r.env.now, init := empty, body := empty }
  return Json.mkObj [("broken", toJson (j.breaks j.rules.size r.env s.data o.2.1 (actsOf outs.length) outs)), ("always", j.always.check o.2.1), ("balance", r.env.balance)]

/-- What a copy does otherwise than the code: nothing (`none`), or `stops` (it does nothing where the code does something), `money` and `data`. -/
def differs (s : State) (a b : Except String Ran) : Option (List String) :=
  let done : Except String Ran → Bool := fun | .ok r => r.done | _ => false
  let data : Except String Ran → Cell := fun | .ok r => r.data s.data | _ => s.data
  let outs : Except String Ran → List OutMsg := fun | .ok r => if r.done then r.outs else [] | _ => []
  let fees : Except String Ran → Nat := fun | .ok r => r.fees | _ => 0
  let slack := (fees a - fees b) + (fees b - fees a)
  let near (x y : OutMsg) := x.dest == y.dest && x.external == y.external && x.value.grams ≤ y.value.grams + slack && y.value.grams ≤ x.value.grams + slack
  let rest (x y : OutMsg) := x.bounce == y.bounce && x.body.readBits 1023 == y.body.readBits 1023
  let oa := outs a
  let ob := outs b
  let money := !(oa.length == ob.length && (oa.zip ob).all fun (x, y) => near x y)
  let words := !money && !((oa.zip ob).all fun (x, y) => rest x y)
  let sets := data a != data b
  if !(money || words || sets) then none
  else if done a && !done b then some ["stops"]
  else some ((if money then ["money"] else []) ++ (if sets then ["data"] else []) ++ (if words then ["words"] else []))

def Job.mutantJson (j : Job) (ways : Array (Std.HashSet Spot)) (base : Array (Except String Ran)) (m : Mutant) : Json := Id.run do
  let code := m.code j.code
  let come := ways.any (·.contains m.place.spot)
  let mut diffs : Array Json := #[]
  if come then
    for ((c, a), k) in (j.cases.zip base).zipIdx do
      -- (a run that does not come to the place is the same run)
      unless ways[k]!.contains m.place.spot do continue
      let s := j.state c
      let b := runCase j.world code s c.2
      let some how := differs s a b | continue
      let mut o : List (String × Json) := [("run", k), ("how", toJson how)]
      if let .ok r := b then
        let (new, acts) := r.committed.getD (s.data, Cell.empty)
        if r.committed.isSome then
          o := o ++ [("broken", toJson (j.breaks j.main r.env s.data new acts r.outs)), ("always", j.always.check new),
            ("outs", toJson (r.outs.map outShown)), ("news", toJson (((j.always.shape.read new).map (·.map shown)).getD []))]
      diffs := diffs.push (Json.mkObj o)
  return Json.mkObj [("path", toJson m.place.path), ("bit", m.place.bit), ("instr", saidInstr m.place.instr), ("kind", m.kind), ("bits", hexOfBits m.bits),
    ("reached", come), ("diffs", Json.arr diffs)]

def placeJson (reached : Option (Std.HashSet Spot)) (p : _root_.Pipe.Place) : Json :=
  Json.mkObj ([("path", toJson p.path), ("bit", toJson p.bit), ("len", toJson p.len), ("instr", toJson (saidInstr p.instr))] ++
    (match p.proc with | some k => [("proc", toJson k)] | none => []) ++ (match reached with | some r => [("reached", toJson (r.contains p.spot))] | none => []))

/-- `f` of every element, some at once. -/
def parMap {α β : Type} [Inhabited β] (xs : Array α) (f : α → β) : Array β :=
  (xs.map fun x => Task.spawn fun _ => f x).map (·.get)

def main (args : List String) : IO UInt32 := do
  let [inp, out] := args | IO.eprintln "tvm-lean-pipe JOB.json OUT.json"; return 2
  let j ← match Json.parse (← IO.FS.readFile inp) with
    | .ok j => pure j
    | .error e => IO.eprintln s!"the job: {e}"; return 2
  let write (r : List (String × Json)) : IO UInt32 := do IO.FS.writeFile out (Json.mkObj r).compress; return 0
  if (j.getObjValAs? String "what").toOption == some "dis" then
    match getCell j "code" with
    | .error e => IO.eprintln s!"the code: {e}"; return 2
    | .ok code =>
      let w := places code
      return ← write [("places", Json.arr (w.places.map (placeJson none))), ("holes", toJson w.holes)]
  match ← Job.parse j with
  | .error e => IO.eprintln s!"the job: {e}"; return 2
  | .ok j =>
    unless j.rules.all (·.ok) && (j.always.shape.fine 0 && j.always.cond.okFor true) do
      IO.eprintln "the job: a rule that cannot be decided"; return 2
    let runs := parMap j.cases fun c => runCase j.world j.code (j.state c) c.2
    let shownRuns := parMap (j.cases.zip runs) fun (c, r) => j.runJson c r
    let ways := parMap j.cases fun c => trace j.world j.code (j.state c) c.2 {}
    let reached := ways.foldl (fun acc s => s.fold (·.insert ·) acc) {}
    let (w, ms) := mutants j.code
    let ms := if j.mutants then parMap ms (j.mutantJson ways runs) else #[]
    write [("runs", Json.arr shownRuns), ("outcomes", Json.arr (j.outcomes.map j.outcomeJson)), ("places", Json.arr (w.places.map (placeJson (some reached)))), ("holes", toJson w.holes), ("mutants", Json.arr ms),
      ("states", Json.arr (j.states.map fun s => Json.mkObj [("always", j.always.check s.data), ("fields", toJson (((j.always.shape.read s.data).map (·.map shown)).getD []))]))]
