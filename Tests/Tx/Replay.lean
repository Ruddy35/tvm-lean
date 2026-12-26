import Tests.Tx.Oracle

/-!
# Transactions of the mainnet as cases

The cases that `tools/replay/cpp.py` writes (one JSON object per line, the format described in `Apps/Replay.lean`), read for
`tvm-lean-replay` and, as a base to change, for `tvm-lean-tx-test --mutate`.
-/

open TvmLean TvmLean.Tx Tests.Tx

namespace Tests.Tx.Replay

def hexDigits : Array Char := "0123456789abcdef".toList.toArray

def hexBytes (b : Array UInt8) : String :=
  String.mk (b.toList.flatMap fun x => [hexDigits[x.toNat / 16]!, hexDigits[x.toNat % 16]!])

def hexValue (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

/-- The bits of a hexadecimal string. -/
def hexBits (s : String) : BitString :=
  s.toList.toArray.flatMap fun c => natToBits (hexValue c) 4

def base64Value (c : UInt8) : UInt32 :=
  let c := c.toUInt32
  if 65 ≤ c && c ≤ 90 then c - 65 else if 97 ≤ c && c ≤ 122 then c - 71 else if 48 ≤ c && c ≤ 57 then c + 4
  else if c == 43 then 62 else 63

/-- `Tests.Tx.base64Decode` for long strings. -/
def base64Bytes (s : String) : ByteArray := Id.run do
  let b := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity (b.size / 4 * 3)
  let mut acc : UInt32 := 0
  let mut bits : UInt32 := 0
  for c in b do
    if c != 61 then
      acc := (acc <<< 6) ||| base64Value c
      bits := bits + 6
      if bits ≥ 8 then
        bits := bits - 8
        out := out.push (acc >>> bits).toUInt8
        acc := acc &&& ((1 <<< bits) - 1)
  return out

def readCell (what : String) (b : ByteArray) : IO Cell :=
  match stdBocDeserialize b with
  | .ok c => pure c
  | .error e => throw (IO.userError s!"{what}: {repr e}")

/-- `StackEntry::deserialize` (crypto/vm/stack.cpp:835-918) of the entries the previous blocks have: integers, null and
tuples. `fuel` bounds the depth. -/
def stackEntry : Nat → Cell → Option Value
  | 0, _ => none
  | fuel + 1, c => do
      let s := Slice.ofCell c
      let nat (off n : Nat) : Nat := bitsToNat (c.bits.extract off (off + n))
      if !s.haveBits 8 then none
      match nat 0 8 with
      | 0 => some .null
      | 1 => if c.bits.size != 72 then none else some (.int (.num (bitsToIntSignedTwos (c.bits.extract 8 72))))
      | 2 => if c.bits.size != 272 then none else some (.int (.num (bitsToIntSignedTwos (c.bits.extract 15 272))))
      | 7 => if c.bits.size != 24 then none else (elements fuel (nat 8 16) c.refs).map .tuple
      | _ => none
where
  /-- `VmTuple n`: the last element is the last reference, the others are under the first. -/
  elements : Nat → Nat → Array Cell → Option (Array Value)
    | 0, _, _ => none
    | _, 0, _ => some #[]
    | fuel + 1, 1, refs => do return #[← stackEntry fuel (← refs[0]?)]
    | fuel + 1, 2, refs => do return #[← stackEntry fuel (← refs[0]?), ← stackEntry fuel (← refs[1]?)]
    | fuel + 1, n + 1, refs => do return (← elements fuel n (← refs[0]?).refs).push (← stackEntry fuel (← refs[1]?))

/-- A case and the hash of the chain's transaction. -/
structure Case where
  id : String
  config : String
  libs : Option String
  prevBlocks : Option String
  account : Cell
  msg : Cell
  kind : String
  now : Nat
  lt : Nat
  seed : BitString
  txHash : String
  newHash : String

def Case.ofJson (j : Lean.Json) : IO Case := do
  let get {α} [Lean.FromJson α] (k : String) : IO α := IO.ofExcept (j.getObjValAs? α k)
  let kind ← get (α := String) "kind"
  return {
    id := ← get "id", config := ← get "config", libs := (j.getObjValAs? String "libs").toOption
    prevBlocks := (j.getObjValAs? String "prev_blocks").toOption
    account := ← readCell "account" (base64Bytes (← get "account"))
    msg := ← if kind == "ord" then do readCell "message" (base64Bytes (← get "msg")) else pure Cell.empty
    kind, now := ← get "utime", lt := ← get "lt", seed := hexBits (← get "seed"), txHash := ← get "tx_hash"
    newHash := ← get "new_hash" }

def Case.run (c : Case) (config : Cell) (libs : Option Cell) (prevBlocks : Value) : Outcome :=
  if c.kind == "ord" then emulate config c.account c.msg c.now c.lt c.seed libs prevBlocks
  else emulateTickTock config c.account (c.kind == "tock") c.now c.lt c.seed libs prevBlocks

/-- The cases of the file `file` of the data directory `dir` as cases of the transaction oracle (which has no previous
blocks). -/
def loadCases (dir file : String) : IO (Array TxCase) := do
  let mut cells : Std.HashMap String Cell := {}
  let mut out : Array TxCase := #[]
  for line in (← IO.FS.readFile file).splitOn "\n" do
    if line.isEmpty then continue
    let c ← Case.ofJson (← IO.ofExcept (Lean.Json.parse line))
    for name in c.config :: c.libs.toList do
      if !cells.contains name then
        cells := cells.insert name (← readCell name (← IO.FS.readBinFile s!"{dir}/cells/{name}.boc"))
    out := out.push {
      name := s!"chain/{c.id}", config := cells[c.config]!, account := c.account, msg := c.msg, now := c.now, lt := c.lt
      seed := c.seed, tickTock := if c.kind == "ord" then none else some (c.kind == "tock"), libs := c.libs.bind (cells[·]?) }
  return out

end Tests.Tx.Replay
