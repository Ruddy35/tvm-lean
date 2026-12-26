import TvmLean.Proofs.Engine.Siblings

/-!
# The engine: a message that goes back to whoever wrote

`answersBy`: a proof of `Tx.Answers e mode msg` from the pieces of the message (`headOf`): the destination written in it is the sender's address, as the run read it of the
message or has it from its parameters.
-/

namespace TvmLean.Engine

open Tx Check

/-- The address put after the parts `l` is what stands there. -/
theorem Rem.get_addr {new : Cell} {l : List Part} {X T : BitString} {s : Slice} {gv : Nat} (h : Rem new l (X ++ T)) (hs : s.skipMessageAddr gv = .ok (afterAddr s gv))
    (hX : X = s.cell.bits.extract s.bitPos (afterAddr s gv).bitPos) : (Place.mk l .msgAddr).get new = X := by
  obtain ⟨A, h1, h2⟩ := h
  have hz : msgAddrSize new A.size = X.size := size_cut hs (by rw [h1]; simp) (by rw [h1]; exact extract_mid ..) hX
  unfold AtBit at h2
  unfold Place.get
  simp only [h2, Part.size, hz]
  rw [h1]
  exact extract_mid ..

theorem answers_to {e : Env} {mode : Nat} {msg : Cell} {info : IntMsgInfo} {X T : BitString} {s : Slice} {gv : Nat}
    (h0 : msg.bits.extract 0 1 = #[false]) (hs : msg.bits.extract 4 6 = #[false, false]) (hd : ∃ r, Slice.skipMessageAddr ⟨msg, 6, 0⟩ 0 = .ok r)
    (h : Rem msg [.bits 6] (X ++ T)) (hsk : s.skipMessageAddr gv = .ok (afterAddr s gv)) (hX : X = s.cell.bits.extract s.bitPos (afterAddr s gv).bitPos)
    (hk : e.kind = .internal) (he : e.sender = info.src) (hy : X = info.src) : Answers e mode msg :=
  answers_of h0 hs hd hk (by rw [Rem.get_addr h hsk hX, hy, he])

open Lean Meta

/-- See the module docstring. -/
def answersBy (A : About) (mode msg : Expr) : MetaM (Option Expr) := do
  let some (_, info, _) := A.header? | return none
  unless (A.e.getArg! 0).isConstOf ``MsgKind.internal do return none
  let some H ← headOf A.header? msg | return none
  -- the bits written are those read of the sender's address
  let (``Cell.bits, #[c]) := H.dest.getAppFnArgs | return none
  let (``Slice.toCellRemaining, #[t]) := c.getAppFnArgs | return none
  let some (.sender pf) ← sideOf A (mkApp2 (mkConst ``Slice.readBits) t (mkApp (mkConst ``Slice.bitsRemaining) t)) | return none
  let hy ← mkEqTrans (mkApp (mkConst ``rest_read) t) pf
  let src := mkApp (mkConst ``IntMsgInfo.src) info
  let he := mkExpectedPropHint (← mkEqRefl src) (← mkEq (mkApp (mkConst ``Env.sender) A.e) src)
  let (s, gv, hsk, hX) := H.cut
  return some (mkAppN (mkConst ``answers_to) #[A.e, mode, msg, info, H.dest, H.rest, s, gv, H.internal, H.noSource, H.read, H.at6, hsk, hX, ← isInternal A.e, he, hy])

end TvmLean.Engine
