import TvmLean.Proofs.Exec.Tactic

/-!
# The value of a place of the code, evaluated once

A step asks for the instruction at a place of the code (`⟨code.refs[0]!.refs[1]!, 8, 0⟩`) several times: to choose its
rule, its lemma, for the reports. `Exec.evalSlice` compiles the term and evaluates it from nothing each time, the
constant `code` with it, the cells of the whole contract: half of the time of the steps of a large one (wallet v5r1).
`codeValue` evaluates a cell once and takes the cells under it from its value. The values only find what is proved
then, as those of `Exec.evalSlice`.
-/

namespace TvmLean.Check

open Lean Meta

/-- The values of closed terms of type `Cell`, each with the hash of the definitions it was evaluated with. -/
initialize cellValues : IO.Ref (Std.HashMap Expr (UInt64 × Cell)) ← IO.mkRef {}

/-- The hash of what the constants of `e` that are of no imported module are defined as: a definition of the file
being checked may change (in an editor), the value of a term that names it with it. -/
def defsHash (e : Expr) : MetaM UInt64 := do
  let env ← getEnv
  return e.getUsedConstants.foldl (init := 7) fun h c =>
    if (env.getModuleIdxFor? c).isSome then h
    else mixHash h (((env.find? c).bind (·.value?)).elim 0 (·.hash))

/-- The value of a closed term of type `Cell`, kept in `cellValues`; that of a reference of a cell from the cell's. -/
def cellValue (e : Expr) : (fuel : Nat := 1024) → MetaM Cell
  | 0 => Exec.evalCell e
  | fuel + 1 => do
    let k ← defsHash e
    if let some (k', v) := (← cellValues.get)[e]? then
      if k == k' then return v
    let v ← do
      if e.isAppOfArity ``GetElem?.getElem! 8 && (e.getArg! 6).isAppOfArity ``Cell.refs 1 then
        if let some i := (e.getArg! 7).nat? <|> (e.getArg! 7).rawNatLit? then
          let c ← cellValue (e.getArg! 6).appArg! fuel
          if let some r := c.refs[i]? then pure r else Exec.evalCell e
        else Exec.evalCell e
      else Exec.evalCell e
    cellValues.modify (·.insert e (k, v))
    return v

/-- The value of a closed term of type `Slice`, a place of the code. -/
def codeValue (e : Expr) : MetaM Slice := do
  let lit? (n : Expr) : Option Nat := n.nat? <|> n.rawNatLit?
  if e.isAppOfArity ``Slice.mk 3 then
    if let (some p, some r) := (lit? (e.getArg! 1), lit? (e.getArg! 2)) then
      return { cell := ← cellValue (e.getArg! 0), bitPos := p, refPos := r }
  if e.isAppOfArity ``Slice.ofCell 1 then return Slice.ofCell (← cellValue e.appArg!)
  Exec.evalSlice e

end TvmLean.Check
