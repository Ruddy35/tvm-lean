import TvmLean.Proofs.Check.CodeValue

/-!
# The position of a run in the code

Where a step of a run is, for the reports of the paths not proved: the cell of the code (the constant of
its root and the references from there), the bit and the instruction. The body of a `PUSHCONT` is a cell the
decoder makes (`Cell.mkOrdinary` of the bits read there, `Exec.pushContExpr?`): its place is that of these bits
in the cell of the code. A goal of a run notes the place of its last step in its tag (`posTag`), which the goals a
step leaves inherit, and `describePos` puts in words.
-/

namespace TvmLean.Check

open Lean Meta Elab Tactic

/-- A cell of the code: `C.refs[i]!.refs[j]!...` (the constant `C`, the path `[i, j, ...]`), from the bit `bit` and
the reference `refs` on (not 0 for the body of a `PUSHCONT`). -/
structure CodeCell where
  root : Name
  path : List Nat := []
  bit : Nat := 0
  refs : Nat := 0

/-- The value of a numeral. -/
def nat? (e : Expr) : MetaM (Option Nat) := do
  if let some n := e.rawNatLit? <|> e.nat? then return some n
  let i ← whnfR e
  return i.rawNatLit? <|> i.nat?

/-- The cell of the code that the term `e` is (at most `depth` references and continuations deep). -/
def codeCell? (e : Expr) : (depth : Nat := 64) → MetaM (Option CodeCell)
  | 0 => pure none
  | depth + 1 => do
    if let .const n _ := e then return some { root := n }
    if e.isAppOfArity ``getElem! 8 then
      let some k ← nat? (e.getArg! 7) | return none
      let xs := e.getArg! 6
      unless xs.isAppOfArity ``Cell.refs 1 do return none
      let some c ← codeCell? xs.appArg! depth | return none
      return some { root := c.root, path := c.path ++ [c.refs + k] }
    if e.isAppOfArity ``Cell.mkOrdinary 2 then
      let bits := e.getArg! 0
      unless bits.isAppOfArity ``Slice.readBits 2 do return none
      let s := bits.getArg! 0
      unless s.isAppOfArity ``Slice.mk 3 do return none
      let some c ← codeCell? (s.getArg! 0) depth | return none
      let some b ← nat? (s.getArg! 1) | return none
      let some r ← nat? (s.getArg! 2) | return none
      return some { c with bit := c.bit + b, refs := c.refs + r }
    return none

/-! ## The place in words -/

/-- The tag of a goal that notes the place of its step: the cell `root.refs[..]!…`, the bit, the reference, the
instruction there in words. -/
def posTag (root : String) (path : List Nat) (bit refs : Nat) (instr : String) : Name :=
  Name.mkStr (Name.mkStr .anonymous "vmpos")
    s!"{root}|{",".intercalate (path.map toString)}|{bit}|{refs}|{instr.replace "|" "/"}"

/-- The instruction at the slice `sl` of the code, described. -/
def instrAt (sl : Slice) : String :=
  if sl.bitsRemaining == 0 then
    if sl.refsRemaining == 0 then "the implicit RET at the end of the cell" else "the implicit JMPREF"
  else
    match decodeCp0WithBits sl with
    | .ok (i, _, _) => toString i
    | .error _ => "(no instruction decodes there)"

/-- The tag (`posTag`) of the place of the code whose cell is the term `cellE` and whose value is `sl`. -/
def placeTag (cellE : Expr) (sl : Slice) : MetaM Name := do
  match ← codeCell? cellE with
  | some c => return posTag (toString c.root) c.path (c.bit + sl.bitPos) (c.refs + sl.refPos) (instrAt sl)
  | none => return posTag "_" [] sl.bitPos sl.refPos (instrAt sl)

/-- The tags of the places of the code met, by the code (a closed slice). -/
initialize placeTags : IO.Ref (Std.HashMap Expr Name) ← IO.mkRef {}

/-- The tag of the place the run in the goal type `t` stands at, if its state and code are written out. -/
def runPlace? (t : Expr) : MetaM (Option Name) := do
  let some st := Exec.runState? t | return none
  let cc ← whnfCore (← whnfR (← mkAppM ``VmState.cc #[st]))
  unless cc.isAppOfArity ``Continuation.ordinary 4 do return none
  let code ← whnfR (cc.getArg! 0)
  -- (`Slice.mk cell bit refs`, or `Slice.ofCell cell` where nothing of the cell has run)
  unless (code.isAppOfArity ``Slice.mk 3 || code.isAppOfArity ``Slice.ofCell 1) && Exec.isClosed code do return none
  if let some tag := (← placeTags.get)[code]? then return some tag
  let tag ← placeTag (code.getArg! 0) (← codeValue code)
  placeTags.modify (·.insert code tag)
  return some tag

/-- Whether the tag notes a place (`posTag`). -/
def hasPlace (tag : Name) : Bool := tag.components.any (· == `vmpos)

/-- `check_mark_pos`: notes in the goal's tag the code position the run in the goal is about to
run (the current continuation's slice), for the report of a path that is not proved. -/
elab "check_mark_pos" : tactic => withMainContext do
  let g ← getMainGoal
  if let some tag ← runPlace? (← instantiateMVars (← g.getType)) then g.setTag tag

/-- The code position noted in a tag (`posTag`), described: the cell, the bit and the instruction
there. -/
def describePos (tag : Name) : MetaM String := do
  let comps := tag.components.filterMap fun c =>
    match c with
    | .str _ s => if s.contains '|' then some s else none
    | _ => none
  let some s := comps.getLast? | return "(unknown)"
  let [root, path, bit, _, instr] := s.splitOn "|" | return s
  if root == "_" then return s!"a continuation of the code (PUSHCONT), bit {bit}: {instr}"
  let refs := (path.splitOn ",").filter (· != "") |>.map fun k => s!".refs[{k}]!"
  return s!"cell {root}{String.join refs}, bit {bit}: {instr}"

end TvmLean.Check
