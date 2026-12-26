import TvmLean.Semantics

/-!
# Decidable equality for cells, slices and instructions

`Cell` is a nested inductive (`refs : Array Cell`), for which `deriving DecidableEq` is not
available; `cellDecEq` (`Model/Cell/LevelInfo.lean`) decides equality by structural mutual recursion over
`Cell`, `Array Cell`, `List Cell`, so that the kernel can evaluate it (`decide +kernel`). Everything else is derived.
-/

namespace TvmLean

instance : DecidableEq Cell := cellDecEq
deriving instance DecidableEq for Slice

instance : DecidableEq IntVal := by infer_instance
deriving instance DecidableEq for DictExtInstr
deriving instance DecidableEq for TupleInstr
deriving instance DecidableEq for CellInstr
deriving instance DecidableEq for CryptoExtInstr
deriving instance DecidableEq for CryptoInstr
deriving instance DecidableEq for TonEnvInstr
deriving instance DecidableEq for DebugInstr
deriving instance DecidableEq for ContExtInstr
deriving instance DecidableEq for ArithExtInstr
deriving instance DecidableEq for CellExtInstr
deriving instance DecidableEq for Instr

instance : DecidableEq Excno := by infer_instance

instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b =>
      if h : a = b then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error a, .error b =>
      if h : a = b then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok _, .error _ => isFalse (by intro e; cases e)
  | .error _, .ok _ => isFalse (by intro e; cases e)
end TvmLean
