import Lean

/-!
# Proofs kept in a cache beside the environment

A cache of the tactics (`IO.Ref`) outlives a state put back: the lemmas made since are gone from the environment,
and their names (`runs_ext._proof_1_202`) are given out again, to other lemmas. A proof kept in a cache is good only
if every lemma it names is still the one it was made with: there, with the same statement (a definition: with the
same value too).
-/

namespace TvmLean

open Lean

/-- The lemmas made while a module is elaborated that a kept proof names, with their statements; of a definition the
value too. -/
abbrev MadeLemmas := Array (Name × Expr × Option Expr)

/-- The statement of the constant `n`, and its value if it is a definition; the proof of a theorem is not waited for. -/
def madeOf? (env : Environment) (n : Name) : Option (Expr × Option Expr) := do
  let c ← env.findAsync? n
  let ty := (← env.findConstVal? n).type
  if c.kind == .defn then return (ty, (← env.find? n).value?) else return (ty, none)

/-- The lemmas of this module that the terms name (those of imported modules stay). -/
def madeLemmas (es : Array Expr) : CoreM MadeLemmas := do
  let env ← getEnv
  let mut out := #[]
  for e in es do
    for n in e.getUsedConstants do
      if (env.getModuleIdxFor? n).isSome || out.any (·.1 == n) then continue
      if let some (ty, v) := madeOf? env n then out := out.push (n, ty, v)
  return out

/-- Whether the environment has all of them, with these statements and values. -/
def MadeLemmas.still (ls : MadeLemmas) : CoreM Bool := do
  let env ← getEnv
  return ls.all fun (n, ty, v) => madeOf? env n == some (ty, v)

end TvmLean
