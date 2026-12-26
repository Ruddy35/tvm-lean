import Tests.Harness.Registry
import Tests.Harness.Gen.VmCore

/-!
# Library collections with a library cell inside

Before version 4 `VmState::load_library` looks a library up with the VM's own interface (vm.cpp:657-661): a node of the collection
that is a library cell is itself followed, looked up and charged; from version 4 the lookup fails there. The collection here is a
fork: on the side of the library wanted the node is a library cell, on the other side lies the node's own library; `nested-deep`: the
node's library has a library cell in turn. (On the same side, with library cells on both sides, or with the root a library cell, C++
would look for it for ever: its stack overflows and the process dies.)
-/

namespace Tests.Gen.LibraryNodes

open TvmLean

private def hashBits (c : Cell) : BitString := (Cell.hashBytes c).flatMap fun b => natToBits b.toNat 8

/-- A leaf of a collection with `key` left and the root `c`. -/
private def leaf (key : BitString) (c : Cell) : Cell := Cell.mkOrdinary (dictLabelEncode key key.size key.size) #[c]

/-- A collection of two libraries `a`, `b`, below `k` bits of their hashes, which are equal. -/
private def two (k : Nat) (a b : Cell) : Cell :=
  let ha := hashBits a
  let hb := hashBits b
  let common := ((List.range 256).find? fun i => ha[i]! != hb[i]!).getD 255
  let (l, r) := if ha[common]! then (b, a) else (a, b)
  let sub (c : Cell) := leaf ((hashBits c).extract (common + 1) 256) c
  Cell.mkOrdinary (dictLabelEncode (ha.extract k common) (common - k) (256 - k)) #[sub l, sub r]

/-- The library wanted, its leaf below the first bit of its hash and the leaf's hash with the other first bit: by trial. -/
private def found : Option (Cell × Cell) :=
  (List.range 64).findSome? fun i =>
    let c := Cell.mkOrdinary (natToBits (0xb000 + i) 16) #[]
    let h := hashBits c
    let l := leaf (h.extract 1 256) c
    if !h[0]! && (hashBits l)[0]! then some (c, l) else none

/-- The library wanted, its leaf below the first two bits of its hash, and a fork with the library cell of this leaf, both with
the other first bit in their hashes: by trial. -/
private def foundDeep : Option (Cell × Cell × Cell) :=
  (List.range 128).findSome? fun i =>
    let c := Cell.mkOrdinary (natToBits (0xb100 + i) 16) #[]
    let h := hashBits c
    let m := leaf (h.extract 2 256) c
    let other := leaf (h.extract 2 256) (Cell.mkOrdinary #[true] #[])
    let lm := Tests.Gen.VmCore.libCell m
    let l := Cell.mkOrdinary #[false, false] (if h[1]! then #[other, lm] else #[lm, other])
    if !h[0]! && (hashBits m)[0]! && (hashBits l)[0]! then some (c, m, l) else none

/-- The programs on a library cell of the library wanted. -/
def casesFor (suite : String) : Array OracleCase :=
  let progs : Array (Array Instr) := match suite with
    | "CTOS" => #[#[.ctos], #[.push 0, .ctos, .pop 0, .ctos]]
    | "XCTOS" => #[#[.xctos]]
    | "XLOAD" => #[#[.cellExt (.xload false)]]
    | "XLOADQ" => #[#[.cellExt (.xload true)]]
    | _ => #[]
  if progs.isEmpty then #[] else
  match found with
  | none => #[]
  | some (c, l) =>
    let lib := Tests.Gen.VmCore.libCell
    let h := hashBits l
    let node (a b : Cell) : Cell := Cell.mkOrdinary #[false, false] #[a, b]
    let own := leaf (h.extract 1 256) l
    let other := leaf ((h.set! 200 (!h[200]!)).extract 1 256) l
    let colls : Array (String × Cell) :=
      #[("plain", node l own), ("nested", node (lib l) own), ("nested-missing", node (lib l) other)]
    let deep : Array (String × Cell × Cell) := match foundDeep with
      | some (c, m, l) => #[("nested-deep", c, node (lib l) (two 1 l m))]
      | none => #[]
    let all : Array (String × Cell × Cell) := colls.map (fun (n : String × Cell) => (n.1, c, n.2)) ++ deep
    all.flatMap fun (cn, c, coll) => progs.mapIdx fun i p =>
      { name := s!"oracle/library-node/{cn}/{i}", instr := { name := suite }, program := p, initStack := #[.cell (lib c)],
        initLibraries := #[coll] }

end Tests.Gen.LibraryNodes
