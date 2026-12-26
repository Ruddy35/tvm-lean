import TvmLean.Proofs.Engine.RulesStack

/-!
# The engine: `REVERSE`

`x REVERSE y` turns round the `x` values under the first `y`: `x / 2` exchanges.
-/

namespace TvmLean.Engine

open TvmLean Framed

/-- The exchanges `i ≤ k < i + m`. -/
def revOps (x y i m : Nat) : List StkOp := (List.range' i m).map fun k => .swap (x + y - 1 - k) (y + k)

/-- One exchange, as the handler makes it in a stack of `n` values. -/
def revStep (n x y : Nat) (a : Stack) (i : Nat) : Stack :=
  (a.set! (n - (x + y) + i) a[n - y - 1 - i]!).set! (n - y - 1 - i) a[n - (x + y) + i]!

theorem run_revOps (x y m i : Nat) (st : VmState) (h : i + m ≤ x / 2) (hs : x + y ≤ st.stack.size) :
    ExceptT.run (StkOp.all (revOps x y i m)) st = (.ok (), { st with stack := (List.range' i m).foldl (revStep st.stack.size x y) st.stack }) := by
  induction m generalizing i st with
  | zero => rfl
  | succ m ih =>
    have e1 : st.stack.size - 1 - (x + y - 1 - i) = st.stack.size - (x + y) + i := by omega
    have e2 : st.stack.size - 1 - (y + i) = st.stack.size - y - 1 - i := by omega
    simp only [revOps, List.range'_succ, List.map_cons, StkOp.all, StkOp.act, List.foldl_cons]
    rw [VM.run_bind, VM.run_swap, if_pos (by simp only [Nat.max_def]; split <;> omega), e1, e2]
    have := ih (i + 1) { st with stack := revStep st.stack.size x y st.stack i } (by omega) (by simpa [revStep] using hs)
    simp only [revOps] at this
    rw [show ({ st with stack := revStep st.stack.size x y st.stack i } : VmState).stack.size = st.stack.size by simp [revStep]] at this
    exact this

theorem reverse_rule (x y : Nat) : Rule (.reverse x y) (wStk (revOps x y 0 (x / 2))) := by
  refine stk_rule _ fun st => ?_
  vm_open
  rw [VM.run_ite]
  split
  · rename_i h
    left
    rw [run_revOps x y (x / 2) 0 st (by omega) h, VM.run_set]
    simp only [Std.Range.forIn_eq_forIn_range', Std.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, pure_bind, List.forIn_pure_yield_eq_foldl,
      bind_pure, Id.run_pure]
    rfl
  · exact Or.inr rfl

end TvmLean.Engine
