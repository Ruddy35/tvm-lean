import TvmLean.Proofs.Tx.Tactic
import TvmLean.Transaction.Action

/-!
# What a reserve leaves

A `RAWRESERVE` of the mode 0 or 2 that does not fail leaves of the balance no more than there was less its grams: what a message of the mode 128
after it carries (`Within`, TvmLean/Proofs/Tx/OutMsg.lean) rests on this.
-/

namespace TvmLean.Tx

open TvmLean.Proofs.TxTac

set_option maxHeartbeats 4000000 in
/-- **What a reserve leaves**: of the mode 0 or 2, when it does not fail, no more than there was less its grams. -/
theorem actionReserve_leaves (t₀ : Tx) (ap₀ : ActionPhase) (mode : Nat) (value : Currencies) (hm : mode = 0 ∨ mode = 2) :
    OKe (fun r : Int × ActionPhase => r.1 = 0 → r.2.remainingBalance ≤ ap₀.remainingBalance - value.grams) (t₀.actionReserve ap₀ mode value) := by
  rcases hm with rfl | rfl <;> unfold Tx.actionReserve <;> tx_vcg
  all_goals first
    | (intro h0; exact absurd h0 (by decide))
    | (intro _; tx_clear_values; simp_all [show ∀ a b : Nat, Nat.min a b = min a b from fun _ _ => rfl] <;> omega)

end TvmLean.Tx
