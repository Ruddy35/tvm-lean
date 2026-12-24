import TvmLean.Proofs.Check.Disch
import TvmLean.Proofs.Fast.MadeLemmas

/-!
# A read of a slice simplified once

The specification of `LDGRAMS` names the length and the amount read again and again: in its conditions, in the entries it
leaves, in where the slice goes on. Where the cell is known field by field, some of unknown length (the header of a message, an
order with optional parts), what such a read gives takes `simp` a second or more: every bit position before it is compared
with the ends of the fields. `readOnce` keeps the result by the term, with its proof, for the next `simp` of the step (each
step begins with none: `forgetReads`).
-/

namespace TvmLean.Check

open Lean Meta

/-- What the reads gave (`readOnce`), and those being simplified now. -/
initialize readCache : IO.Ref (Std.HashMap Expr (Simp.Result × MadeLemmas) × List Expr) ← IO.mkRef ({}, [])

/-- Nothing read yet: the start of a step. -/
def forgetReads : BaseIO Unit := readCache.set ({}, [])

/-- The number read from a slice, `bitsToNat (s.readBits n)`: simplified as any term, once. -/
simproc_decl readOnce (bitsToNat (Slice.readBits _ _)) := fun e => do
  if e.hasMVar || e.hasLooseBVars then return .continue
  let (known, busy) ← readCache.get
  if busy.contains e then return .continue
  if let some (r, needs) := known[e]? then
    -- (made in this context, with lemmas that are there still)
    let lctx ← getLCtx
    let vars := (collectFVars (collectFVars {} r.expr) (r.proof?.getD r.expr)).fvarIds
    if vars.all lctx.contains && (← needs.still) then
      return .done r
  readCache.modify fun (k, b) => (k, e :: b)
  let r ← try Simp.simp e
    catch ex =>
      readCache.modify fun (k, b) => (k, b.erase e)
      throw ex
  let r := { r with expr := ← instantiateMVars r.expr, proof? := ← r.proof?.mapM instantiateMVars }
  -- (one that is still a read may be known better after a case of the step)
  let left := (r.expr.find? (·.isAppOfArity ``Slice.readBits 2)).isSome
  let needs ← madeLemmas (#[r.expr] ++ r.proof?.toArray)
  readCache.modify fun (k, b) => (if left || r.expr.hasMVar || (r.proof?.any (·.hasMVar)) then k else k.insert e (r, needs), b.erase e)
  return .done r

end TvmLean.Check
