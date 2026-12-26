import Tests.Harness.Registry
import Tests.Harness.Gen.Control

/-!
Oracle cases on cells that are graphs, not trees: 500 cells, each referencing the one below four times (4^500 cells as a
tree), and a dictionary of 256-bit (or 500-bit) keys all of whose keys have the same value (each fork references the same
subtree twice). C++ keeps the hash, the depth and the level of a cell in the cell, so an instruction visits such data in no
time, and contracts keep it (`docs/audit/replay.md`); the model computes them, and must not walk the tree
(`TvmLean/Model/Cell/{LevelInfo,Shared}.lean`). Every instruction that looks at a whole cell or at a dictionary is here: a
walk over the tree would not end.
-/

namespace Tests.Gen.SharedCells

open TvmLean

private def iv (n : Int) : Value := .int (.num n)
private def codeOf : Array Instr → Cell := Tests.Gen.Control.codeOf

/-- `n` cells, each referencing the one below `r` times. -/
def graph (n : Nat) (r : Nat := 4) : Cell :=
  (List.range n).foldl (fun c i => Cell.mkOrdinary (natToBits i 16) (Array.replicate r c)) (Cell.mkOrdinary #[true] #[])

/-- The dictionary of `n`-bit keys with the value `val` at every key: `n` forks with empty labels. -/
def fullDict (n : Nat) (val : BitString := natToBits 0xa5 8) (refs : Array Cell := #[]) : Cell :=
  (List.range n).foldl (fun c _ => Cell.mkOrdinary #[false, false] #[c, c]) (Cell.mkOrdinary (#[false, false] ++ val) refs)

private def mk (suite name : String) (prog : Array Instr) (stack : Array Value) : OracleCase :=
  { name := s!"oracle/shared-cells/{name}", instr := { name := suite }, codeCell? := some (codeOf prog), initStack := stack }

private def g : Cell := graph 500
private def cl : Value := .cell g
private def sl : Value := .slice (Slice.ofCell g)
private def bld : Value := .builder { bits := #[], refs := #[] }
private def dict : Value := .cell (fullDict 256)
private def dictRef : Value := .cell (fullDict 256 #[] #[Cell.empty])
private def key : Value := iv 0x123456789
private def sliceOf (bits : BitString) : Value := .slice (Slice.ofCell (Cell.mkOrdinary bits #[]))
private def store (op : Instr) : Array Instr := #[.stref, op]

/-- The cases of the suite named `suite`. -/
def casesFor (suite : String) : Array OracleCase :=
  let one (name : String) (prog : Array Instr) (stack : Array Value) := #[mk suite name prog stack]
  -- a key of 256 bits in the dictionary, one as a slice in the dictionary of 500-bit keys
  let d (op : Instr) (pre : Array Value := #[]) := one "dict" #[op] (pre ++ #[dict, iv 256])
  let dr (op : Instr) (pre : Array Value := #[]) := one "dict-ref" #[op] (pre ++ #[dictRef, iv 256])
  let ds (op : Instr) (pre : Array Value := #[]) := one "dict-500" #[op] (pre ++ #[.cell (fullDict 500), iv 500])
  let k500 := sliceOf (Array.replicate 500 true)
  match suite with
  | "HASHCU" => one "hash" #[.cryptoOp .hashCU] #[cl]
  | "HASHSU" => one "hash" #[.cryptoOp .hashSU] #[sl]
  | "HASHBU" => one "hash" (store (.cellExt .hashbu)) #[cl, bld]
  | "BTOS" => one "btos" (store (.cellExt .btos)) #[cl, bld]
  | "CDEPTH" => one "depth" #[.cdepth] #[cl]
  | "SDEPTH" => one "depth" #[.cellOp .sdepth] #[sl]
  | "BDEPTH" => one "depth" (store (.cellOp .bdepth)) #[cl, bld]
  | "CLEVEL" => one "level" #[.cellOp .clevel] #[cl]
  | "CDEPTHI" => one "depth" #[.cellOp (.cdepthI 2)] #[cl]
  | "CHASHI" => one "hash" #[.cellOp (.chashI 2)] #[cl]
  | "CTOS" => one "load" #[.ctos, .ldref] #[cl]
  | "XCTOS" => one "load" #[.xctos] #[cl]
  | "XLOAD" => one "load" #[.cellExt (.xload false)] #[cl]
  | "CDATASIZE" => one "size" #[.cellExt (.cdataSize false)] #[cl, iv 1000] ++ one "bound" #[.cellExt (.cdataSize false)] #[cl, iv 300]
  | "CDATASIZEQ" => one "size" #[.cellExt (.cdataSize true)] #[cl, iv 1000] ++ one "bound" #[.cellExt (.cdataSize true)] #[cl, iv 300]
  | "SDATASIZE" => one "size" #[.cellExt (.sdataSize false)] #[sl, iv 1000] ++ one "bound" #[.cellExt (.sdataSize false)] #[sl, iv 300]
  | "SDATASIZEQ" => one "size" #[.cellExt (.sdataSize true)] #[sl, iv 1000] ++ one "bound" #[.cellExt (.sdataSize true)] #[sl, iv 300]
  | "ENDC" => one "endc" (store .endc) #[cl, bld] ++ one "twice" #[.push2 0 1, .stref, .stref, .endc] #[bld, cl] ++
      one "deep" (store .endc) #[.cell (graph 1024 2), bld]
  | "ENDCST" => one "endcst" #[.xchg0 1, .stref, .newc, .xchg0 1, .endcst, .endc] #[bld, cl]
  | "STBREF" => one "stbref" #[.xchg0 1, .stref, .newc, .stbRef false false, .endc] #[bld, cl]
  | "POPCTR" => one "c4" #[.popCtr 4] #[cl] ++ one "c5" #[.popCtr 5] #[.cell (graph 512 3)] ++
      one "c4-deep" #[.popCtr 4] #[.cell (graph 513 3)]
  | "COMMIT" => one "commit" #[.popCtr 4, .tonEnvOp .commit, .throw 77] #[cl]
  | "SENDRAWMSG" => one "send" #[.tonEnvOp .sendRawMsg] #[cl, iv 0]
  | "SETCODE" => one "setcode" #[.tonEnvOp .setCode] #[cl]
  | "DICTUGET" => d (.dictGet true true false) #[key]
  | "DICTUGETREF" => dr (.dictGet true true true) #[key]
  | "DICTGET" => ds (.dictGet false false false) #[k500]
  | "DICTUSET" => d (.dictSet true true false .set) #[sl, key]
  | "DICTUREPLACE" => d (.dictSet true true false .replace) #[sl, key]
  | "DICTUADD" => d (.dictSet true true false .add) #[sl, key]
  | "DICTUSETREF" => d (.dictSet true true true .set) #[cl, key]
  | "DICTSET" => ds (.dictSet false false false .set) #[sl, k500]
  | "DICTUSETB" => d (.dictSetB true true .set) #[bld, key]
  | "DICTUSETGET" => d (.dictExt (.mutGet true true false .set)) #[sl, key]
  | "DICTUDEL" => d (.dictExt (.del true true)) #[key]
  | "DICTUDELGET" => d (.dictExt (.mutGet true true false .del)) #[key]
  | "DICTDEL" => ds (.dictExt (.del false false)) #[k500]
  | "DICTUGETOPTREF" => dr (.dictExt (.getOptRef true true)) #[key]
  | "DICTUSETGETOPTREF" => dr (.dictExt (.setGetOptRef true true)) #[cl, key] ++
      (dr (.dictExt (.setGetOptRef true true)) #[.null, key]).map fun c => { c with name := c.name ++ "/delete" }
  | "DICTUGETNEXT" => d (.dictGetNear 12) #[key]
  | "DICTUGETPREV" => d (.dictGetNear 14) #[key]
  | "DICTUMIN" => d (.dictGetMinMax 6)
  | "DICTUREMMIN" => d (.dictGetMinMax 22)
  | "DICTUREMMAX" => d (.dictGetMinMax 30)
  | "SUBDICTGET" => ds (.dictExt (.subdictGet false false false)) #[k500, iv 100]
  | "SUBDICTRPGET" => ds (.dictExt (.subdictGet false false true)) #[k500, iv 100]
  | _ => #[]

end Tests.Gen.SharedCells
