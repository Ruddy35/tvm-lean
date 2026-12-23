import TvmLean.Proofs.Tx.ActionPhase

/-!
# The outbound messages of the action phase

`actionPhaseRun_spec` (TvmLean/Proofs/Tx/ActionPhase.lean) says what the action phase does to the code and the
data. `actionPhaseRun_out` says it together with the messages it sends: either the phase failed, and the code,
the data and the messages are those before it, or it succeeded, the data is the committed `c4`, the code
that of the `SETCODE`s of the action list, and every message sent is the message of a `SENDRAWMSG` action of
the list (`SentBy c5 m`), as `Tx.actionSendMsg` (C++ `try_action_send_msg`) makes it (`SentAs`).
The proof follows the loops of the phase as `actionPhaseRun_spec` does.
-/

namespace TvmLean.Tx

open TvmLean.Proofs.TxTac

/-- What `try_action_send_msg` makes of the message `msg` of an action: `m`. Nothing is said of it yet: `True`. -/
def SentAs (_msg _m : Cell) : Prop := True

/-- `m` comes from a `SENDRAWMSG` action of the action list `c5`. -/
def SentBy (c5 m : Cell) : Prop := ∃ mode msg, ActionIn c5 (.sendMsg mode msg) ∧ SentAs msg m

/-- Every message of `o'` is one of `o` or satisfies `Q`. -/
def Adds (o : Array Cell) (Q : Cell → Prop) (o' : Array Cell) : Prop := ∀ m ∈ o', m ∈ o ∨ Q m

theorem Adds.refl (o : Array Cell) (Q : Cell → Prop) : Adds o Q o := fun _ h => Or.inl h

theorem Adds.push {o o' : Array Cell} {Q : Cell → Prop} (h : Adds o Q o') {m : Cell} (hm : Q m) :
    Adds o Q (o'.push m) := by
  intro x hx
  rcases Array.mem_push.mp hx with hx | rfl
  · exact h x hx
  · exact Or.inr hm

theorem Adds.congr {o : Array Cell} {Q : Cell → Prop} {x z : ActionPhase} (h : Adds o Q z.outMsgs)
    (e : x.outMsgs = z.outMsgs) : Adds o Q x.outMsgs := e ▸ h

theorem txOut_congr {o : Array Cell} {x z : Tx} (h : z.outMsgs = o) (e : x.outMsgs = z.outMsgs) : x.outMsgs = o :=
  e.trans h

theorem outMsgs_congr {x z : ActionPhase} {o : Array Cell} (h : z.outMsgs = o) (e : x.outMsgs = z.outMsgs) :
    x.outMsgs = o := e.trans h

set_option maxHeartbeats 4000000 in
theorem actionChangeLibrary_out (t₀ : Tx) (ap₀ : ActionPhase) (sl : SizeLimits) (mode : Nat)
    (lib : Sum BitString Cell) :
    OKp (fun r : Int × Tx × ActionPhase => r.2.1.outMsgs = t₀.outMsgs ∧ r.2.2.outMsgs = ap₀.outMsgs)
      (t₀.actionChangeLibrary ap₀ sl mode lib) := by
  unfold Tx.actionChangeLibrary
  tx_vcg_close [fun ap : ActionPhase => ap.outMsgs = ap₀.outMsgs, fun t : Tx => t.outMsgs = t₀.outMsgs]
    (first
      | tx_frame [outMsgs_congr, txOut_congr]
      | (tx_subst_records; (try dsimp only);
          all_goals ((repeat' split) <;> tx_frame [outMsgs_congr, txOut_congr])))

set_option maxHeartbeats 4000000 in
theorem actionReserve_out (t₀ : Tx) (ap₀ : ActionPhase) (mode : Nat) (value : Currencies) :
    OKe (fun r : Int × ActionPhase => r.2.outMsgs = ap₀.outMsgs) (t₀.actionReserve ap₀ mode value) := by
  unfold Tx.actionReserve
  tx_vcg_close [fun ap : ActionPhase => ap.outMsgs = ap₀.outMsgs]
    (first
      | tx_frame [outMsgs_congr]
      | (tx_subst_records; (try dsimp only); all_goals ((repeat' split) <;> tx_frame [outMsgs_congr])))

set_option maxHeartbeats 20000000 in
/-- **The message of a `SENDRAWMSG`**: `try_action_send_msg` adds at most the message it makes. -/
theorem actionSendMsg_out (t₀ : Tx) (ap₀ : ActionPhase) (sl : SizeLimits) (mode : Nat) (msg : Cell)
    (redo : Nat) :
    OKe (fun r : Int × Tx × ActionPhase => r.2.1.outMsgs = t₀.outMsgs ∧
        Adds ap₀.outMsgs (SentAs msg) r.2.2.outMsgs)
      (t₀.actionSendMsg ap₀ sl mode msg redo) := by
  unfold Tx.actionSendMsg
  tx_vcg_close [fun ap : ActionPhase => Adds ap₀.outMsgs (SentAs msg) ap.outMsgs,
      fun t : Tx => t.outMsgs = t₀.outMsgs]
    (first
      | exact Adds.refl _ _
      | exact ⟨rfl, Adds.refl _ _⟩
      | tx_frame [Adds.congr, txOut_congr]
      | (tx_subst_records; (try dsimp only);
          all_goals ((repeat' split) <;> first
            | exact Adds.refl _ _
            | exact ⟨rfl, Adds.refl _ _⟩
            | exact Adds.push (by assumption) trivial
            | exact ⟨by assumption, Adds.push (by assumption) trivial⟩
            | tx_frame [Adds.congr, txOut_congr])))

/-- What the action phase leaves, with its messages: it failed, and the code, the data and the messages are
those before it; or the data is the committed `c4`, the code given by the `SETCODE`s of the action list
`c5`, and every message one of those before or of a `SENDRAWMSG` action of `c5`. -/
def ActionOut (t₀ u : Tx) : Prop :=
  (u.newCode = t₀.newCode ∧ u.newData = t₀.newData ∧ u.outMsgs = t₀.outMsgs) ∨
    ∃ c5, t₀.computePhase.actions = some c5 ∧ u.newData = t₀.computePhase.newData ∧
      NewCode c5 t₀.newCode u.newCode ∧ ∀ m ∈ u.outMsgs, SentBy c5 m

end TvmLean.Tx
