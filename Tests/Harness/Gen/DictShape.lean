import Tests.Harness.Registry
import Tests.Harness.Gen.Dict

/-!
# Dictionaries read with a key length they were not built for

A contract may give a dictionary instruction any `n`. The cases of the suites build a dictionary for the `n` they read it with,
so a node whose label takes all the bits left though it is a fork, a leaf above them, a key that ends inside the tree did not occur
(`docs/audit/reading.md`, finding 19). Here the trees are drawn at random without regard to `n`: at every node the label is empty,
short, one bit less than what is left, all of it or a bit more, written for the bits left; what follows is a value (bits or one
reference), a fork, or a fork with a bit too many or a reference too few; in a prefix dictionary after a constructor bit, right or
wrong. In a quarter of the trees one node is then damaged (cut inside its label, a bit or a reference less). Each tree is read with the `n` it was written for and with others (0, 1, one less, one more, twice), by every instruction
of the dictionary suites, with keys that follow the paths of the tree: to a leaf, to a fork, past them, off them.

The stack below the dictionary is that of a case of the suite, so no instruction is listed here by its operands.
-/

namespace Tests.Gen.DictShape

open TvmLean

private abbrev G := StateM StdGen

private def nat (lo hi : Nat) : G Nat := fun rng => randNat rng lo hi
private def bits (n : Nat) : G BitString := do
  let mut out : BitString := #[]
  for _ in [0:n] do out := out.push ((← nat 0 1) == 1)
  return out

/-- A tree with `rem` bits of the key left, `depth` forks deep at most, and the paths to its nodes (each with its label). -/
private def tree (pfx : Bool) : Nat → Nat → G (Cell × Array BitString)
  | 0, _ => return (Cell.mkOrdinary #[false, false, true] #[], #[#[]])
  | depth + 1, rem => do
    let k ← nat 0 9
    let len := if k ≤ 2 then 0 else if k ≤ 4 then rem else if k = 5 then rem - 1 else if k = 6 then Nat.min rem 1
      else if k = 7 && depth % 2 = 0 then rem + 1 else rem / 2
    let l ← if (← nat 0 3) = 0 then pure (Array.replicate len true) else bits len
    let head := dictLabelEncode l len rem
    let kind ← nat 0 11
    let fork := kind ≤ 6 && depth > 0
    let wrong ← nat 0 9
    let ctor : BitString := if pfx then #[if wrong = 0 then !fork else fork] else #[]
    if fork then
      let (a, pa) ← tree pfx depth (rem - len - 1)
      let (b, pb) ← tree pfx depth (rem - len - 1)
      let extra : BitString := if kind = 0 then #[true] else #[]
      let refs := if kind = 1 then #[a] else #[a, b]
      return (Cell.mkOrdinary (head ++ ctor ++ extra) refs,
        #[l] ++ pa.map (fun p => l ++ #[false] ++ p) ++ pb.map (fun p => l ++ #[true] ++ p))
    if kind % 3 = 0 then return (Cell.mkOrdinary (head ++ ctor) #[Cell.mkOrdinary (natToBits 0x71 8) #[]], #[l])
    return (Cell.mkOrdinary (head ++ ctor ++ natToBits 0x7172 16) #[], #[l])

/-- A node of the tree, at random, cut short inside its label or after it, with a bit changed, or without one of its references. -/
private def damage : Nat → Cell → G Cell
  | 0, c => return c
  | depth + 1, c => do
    if c.refs.size > 0 && (← nat 0 2) > 0 then
      let i ← nat 0 (c.refs.size - 1)
      return Cell.mkOrdinary c.bits (c.refs.set! i (← damage depth c.refs[i]!))
    match ← nat 0 5 with
    | 0 => return Cell.mkOrdinary c.bits c.refs.pop
    | 1 => if c.bits.isEmpty then return c else
      let i ← nat 0 (c.bits.size - 1)
      return Cell.mkOrdinary (c.bits.set! i (!c.bits[i]!)) c.refs
    | _ => return Cell.mkOrdinary (c.bits.extract 0 (← nat 0 c.bits.size)) c.refs

/-- A tree, the `n` it is read with and a key. -/
private structure Shape where
  dict : Cell
  n : Nat
  key : BitString

private def shapes (pfx : Bool) (count seed : Nat) : Array Shape := Id.run do
  let mut rng := mkStdGen seed
  let mut out := #[]
  for i in [0:count] do
    let step : G Shape := do
      let n0 := #[1, 2, 3, 4, 5, 8][i % 6]!
      let (d, paths) ← tree pfx 4 n0
      let n := #[n0, n0, n0 - 1, n0 + 1, 2 * n0, 0, 1][(← nat 0 6)]!
      let p := paths[(← nat 0 (paths.size - 1))]!
      -- the key: the path, cut or filled to `n` bits (a prefix dictionary takes a shorter or longer one)
      let more ← bits (n + 2)
      let key := (p ++ more).extract 0 n
      let key ← match ← nat 0 9 with
        | 0 => pure (if key.isEmpty then key else key.set! (key.size - 1) (!key.back!))
        | 1 | 2 | 3 => pure (if pfx then p else key)
        | 4 => pure (key ++ #[true])
        | 5 => pure (key.extract 0 (n - 1))
        | _ => pure key
      let d ← if (← nat 0 3) = 0 then damage 4 d else pure d
      return { dict := d, n, key }
    let (s, r) := step.run rng
    rng := r
    out := out.push s
  return out

/-- The key as the integer an instruction with integer keys takes. -/
private def asInt (signed : Bool) (k : BitString) : Int :=
  if signed && k.size > 0 && k[0]! then Int.ofNat (bitsToNat k) - 2 ^ k.size else Int.ofNat (bitsToNat k)

private def iv (n : Nat) : Value := .int (.num (Int.ofNat n))

/-- A case of the suite whose stack ends in a dictionary and a key length. -/
private def endsInDict (c : OracleCase) : Bool :=
  let n := c.initStack.size
  c.codeCell?.isNone && c.program.size == 1 && c.initC7.isEmpty && n ≥ 2 &&
    (match c.initStack[n - 1]? with | some (Value.int (IntVal.num k)) => decide (0 < k) | _ => false) &&
    (match c.initStack[n - 2]? with | some (Value.cell _) => true | _ => false)

/-- `base` with the dictionary, the length and the key of `s` (`at` is where the key lies, if there is one; the minimum and the
maximum take no key: what lies there is no key then, and stays). -/
private def withShape (base : OracleCase) (isSub signed isInt : Bool) (i : Nat) (s : Shape) : OracleCase :=
  let n := base.initStack.size
  let st := (base.initStack.set! (n - 1) (iv s.n)).set! (n - 2) (Value.cell s.dict)
  let st := if isSub && n ≥ 3 then st.set! (n - 3) (iv (s.key.size - (if i % 3 = 0 then 1 else 0))) else st
  let below := if isSub then 4 else 3
  let st := if n < below then st else
    match st[n - below]! with
    | .slice _ => st.set! (n - below) (Value.slice (Slice.ofCell (Cell.mkOrdinary s.key #[])))
    | .int (.num _) => if isInt then st.set! (n - below) (Value.int (.num (asInt signed s.key))) else st
    | _ => st
  { base with name := s!"oracle/shape{i}", initStack := st, gasLimits := {} }

private def switchCase (i : Nat) (s : Shape) : OracleCase :=
  { name := s!"oracle/shape{i}", instr := { name := "PFXDICTSWITCH" },
    initStack := #[Value.slice (Slice.ofCell (Cell.mkOrdinary s.key #[]))],
    codeCell? := some (Cell.mkOrdinary (natToBits ((0x3d2b <<< 10) + s.n) 24) #[s.dict]) }

/-- The cases of the suite: the stack of one of its own cases that ends in a dictionary and a key length, with the dictionary, the
length and the key (and the length of a prefix, `SUBDICT*`) of each of `count` shapes. (`tvm-lean-tests --shape N/S`: any number, any seed.) -/
def casesOf (suite : String) (own : Array OracleCase) (count : Nat := 100) (seed : Nat := 19) : Array OracleCase :=
  let isPfx := suite.startsWith "PFXDICT"
  let isSub := suite.startsWith "SUBDICT"
  if !(isPfx || isSub || suite.startsWith "DICT") then #[]
  else if suite == "PFXDICTSWITCH" then (shapes true count (seed + 1)).mapIdx switchCase
  else
    let name := if isSub then suite.drop 3 else suite
    let signed := name.startsWith "DICTI"
    match own.find? endsInDict with
    | none => #[]
    | some base => (shapes isPfx count (if isPfx then seed + 1 else seed)).mapIdx (withShape base isSub signed (!isPfx && (signed || name.startsWith "DICTU")))

end Tests.Gen.DictShape
