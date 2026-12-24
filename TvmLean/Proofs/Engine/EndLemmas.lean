import TvmLean.Proofs.Engine.Contexts
import TvmLean.Proofs.Engine.RulesLast
import TvmLean.Proofs.Engine.RulesRest
import TvmLean.Proofs.Engine.RulesMsg

/-!
# The engine: the ends of the paths in the terms of `ran_case`

The rules name what an instruction makes (`storeMaybe`, `dictRef`, ...); the closers of the ends know the definitions. They
are unfolded by these equations, as rewrites: as a definitional equality the kernel would have to find it again by itself, and
evaluates the bits of the data to see which case a `match` is in.
-/

namespace TvmLean.Engine

open TvmLean Framed Check

theorem fits_def (n : Int) : Fits n = (-2 ^ 256 ≤ n ∧ n < 2 ^ 256) := by rw [Fits]
theorem dictRef_def (c : Cell) (p r : Nat) : dictRef c p r = if (Slice.readBits ⟨c, p, r⟩ 1)[0]! = true then some c.refs[r]! else none := by
  rw [dictRef]
theorem dictRefs_def (c : Cell) (p r : Nat) : dictRefs c p r = if (Slice.readBits ⟨c, p, r⟩ 1)[0]! = true then 1 else 0 := by rw [dictRefs]
theorem storeMaybe_some (b : Builder) (c : Cell) :
    storeMaybe b (some c) = { bits := (b.storeBits #[true]).bits, refs := (b.storeBits #[true]).refs.push c } := by
  rw [storeMaybe]; exact id rfl
theorem storeMaybe_none (b : Builder) : storeMaybe b none = b.storeBits #[false] := by rw [storeMaybe]; exact id rfl
theorem storeMaybe_ite (b : Builder) (p : Prop) [Decidable p] (x y : Option Cell) :
    storeMaybe b (if p then x else y) = if p then storeMaybe b x else storeMaybe b y := by split <;> exact id rfl
theorem storeSlice_def (b : Builder) (s : Slice) :
    storeSlice b s = { bits := b.bits ++ s.toCellRemaining.bits, refs := b.refs ++ s.toCellRemaining.refs } := by rw [storeSlice]
theorem room_def (b : Builder) (s : Slice) :
    Room b s = (b.canExtendBy s.toCellRemaining.bits.size s.toCellRemaining.refs.size = true) := by rw [Room]
theorem gramsLen_def (c : Cell) (p r : Nat) : gramsLen c p r = bitsToNat (Slice.readBits ⟨c, p, r⟩ 4) := by rw [gramsLen]
theorem bytesLen_def (n : Nat) : bytesLen n = (natLenBits n + 7) / 8 := by rw [bytesLen]
theorem twosBits_def (n : Int) (k : Nat) :
    Engine.twosBits n k = if n ≥ 0 then natToBits n.toNat (k + 1) else natToBits (1 <<< (k + 1) - (-n).toNat) (k + 1) := by
  rw [Engine.twosBits]
theorem trailing_def (c : Cell) (p : Nat) :
    trailing c p = countWhile (c.bits.size - p) (fun i => c.bits[c.bits.size - 1 - i]! == false) 0 := by rw [trailing]

theorem wfNone_def (n : Nat) : Dict.WF none n = True := eq_true (Dict.WF.empty n)

theorem atEnd_keeps {P : Option Cell → Prop} {gv lo : Nat} {libs : Array Cell} {mll : Option Nat} {ec : Int} {c4 c5 : Cell}
    (h : True → P (some c4) ∧ SafeActs c5) : AtEnd (keepsCtx P gv lo libs mll) ec c4 c5 := ⟨h trivial⟩
theorem atCom_keeps {P : Option Cell → Prop} {gv lo : Nat} {libs : Array Cell} {mll : Option Nat} {c4 c5 : Cell}
    (h : True → P (some c4) ∧ SafeActs c5) : AtCom (keepsCtx P gv lo libs mll) c4 c5 := ⟨h trivial⟩
theorem atEnd_keepsActs {P : Option Cell → Prop} {A : Cell → Cell → Prop} {gv lo : Nat} {libs : Array Cell} {mll : Option Nat} {ec : Int}
    {c4 c5 : Cell} (h : True → P (some c4) ∧ A c4 c5) : AtEnd (keepsActsCtx P A gv lo libs mll) ec c4 c5 := ⟨h trivial⟩
theorem atCom_keepsActs {P : Option Cell → Prop} {A : Cell → Cell → Prop} {gv lo : Nat} {libs : Array Cell} {mll : Option Nat}
    {c4 c5 : Cell} (h : True → P (some c4) ∧ A c4 c5) : AtCom (keepsActsCtx P A gv lo libs mll) c4 c5 := ⟨h trivial⟩

end TvmLean.Engine
