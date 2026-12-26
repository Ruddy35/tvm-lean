import TvmLean.Proofs.Tx.Sent
import TvmLean.Proofs.Tx.Standard

/-!
# At most one message

`Sent e c5 o` (TvmLean/Proofs/Tx/OutMsg.lean) says which messages an action list sends, not how many: a rule on the amount of
each (`SendsWithin`) leaves open that ten of them carry ten times what came. `SendsOnce who`: not told by an authorised
message, the contract sends one message at most. With `SendsBack who` and `SendsWithin who`: whoever is not authorised gets
back at most what the message brought, in all.

An action list read as `emulate` reads it (`actionNode`), action by action (`OneSend.*`); `one_send_close` for a list whose
actions a run knows.
-/

namespace TvmLean.Tx

/-- The `i`-th action of the list, from its last one, sends a message. -/
def SendAt (actions : Cell) (i : Nat) : Prop :=
  (∀ j ≤ i, ¬Terminal (actionNode actions j)) ∧ ∃ m msg, parseOutAction (actionNode actions i) = some (.sendMsg m msg)

/-- The list sends no message. -/
def NoSend (actions : Cell) : Prop := ∀ i, ¬SendAt actions i

/-- The list sends one message at most. -/
def OneSend (actions : Cell) : Prop := ∀ i j, SendAt actions i → SendAt actions j → i = j

/-- **Not told by an authorised message, the contract sends one message at most.** -/
def SendsOnce (who : List Who) (e : Env) (old _new actions : Cell) : Prop := OneSend actions ∨ Authorised who e old

theorem SendAt.succ {x prev : Cell} (href : x.refs[0]! = prev) {k : Nat} (h : SendAt x (k + 1)) : SendAt prev k := by
  obtain ⟨hi, m, msg, hp⟩ := h
  rw [actionNode_succ_of_ref0 x prev href] at hp
  refine ⟨fun j hj => ?_, m, msg, hp⟩
  have := hi (j + 1) (by omega)
  rwa [actionNode_succ_of_ref0 x prev href] at this

theorem NoSend.empty : NoSend Cell.empty := fun _ h => h.1 0 (Nat.zero_le _) ⟨rfl, rfl⟩

theorem NoSend.one {x : Cell} (h : NoSend x) : OneSend x := fun i _ hi _ => (h i hi).elim

/-- An action that sends nothing, added to a list. -/
theorem NoSend.other {x prev : Cell} (h : NoSend prev) (href : x.refs[0]! = prev)
    (hx : ∀ mode msg, parseOutAction x ≠ some (.sendMsg mode msg)) : NoSend x := by
  intro i hi
  cases i with
  | zero => obtain ⟨_, m, msg, hp⟩ := hi; exact hx _ _ hp
  | succ k => exact h k (hi.succ href)

theorem OneSend.other {x prev : Cell} (h : OneSend prev) (href : x.refs[0]! = prev)
    (hx : ∀ mode msg, parseOutAction x ≠ some (.sendMsg mode msg)) : OneSend x := by
  intro i j hi hj
  cases i with
  | zero => obtain ⟨_, m, msg, hp⟩ := hi; exact (hx _ _ hp).elim
  | succ i =>
    cases j with
    | zero => obtain ⟨_, m, msg, hp⟩ := hj; exact (hx _ _ hp).elim
    | succ j => rw [h i j (hi.succ href) (hj.succ href)]

/-- A message added to a list that sends none. -/
theorem OneSend.send {prev : Cell} (m : Nat) (msg : Cell) (h : NoSend prev) :
    OneSend (TvmLean.OutAction.sendMsg m prev msg) := by
  intro i j hi hj
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact (h j (hj.succ rfl)).elim
  | succ i => exact (h i (hi.succ rfl)).elim

theorem NoSend.reserve {prev : Cell} (m x : Nat) (h : NoSend prev) : NoSend (TvmLean.OutAction.reserve m x prev) :=
  h.other rfl fun _ _ => parseOutAction_reserve_send m x prev _ _

theorem OneSend.reserve {prev : Cell} (m x : Nat) (h : OneSend prev) : OneSend (TvmLean.OutAction.reserve m x prev) :=
  h.other rfl fun _ _ => parseOutAction_reserve_send m x prev _ _

theorem NoSend.setCode {prev : Cell} (code : Cell) (h : NoSend prev) : NoSend (TvmLean.OutAction.setCode prev code) :=
  h.other rfl fun mode msg h => by rw [parseOutAction_setCode] at h; cases h

theorem OneSend.setCode {prev : Cell} (code : Cell) (h : OneSend prev) : OneSend (TvmLean.OutAction.setCode prev code) :=
  h.other rfl fun mode msg h => by rw [parseOutAction_setCode] at h; cases h

theorem parseOutAction_reserveExtra_send (m x : Nat) (prev extra : Cell) (mode : Nat) (msg : Cell) :
    parseOutAction (TvmLean.OutAction.reserveExtra m x prev extra) ≠ some (.sendMsg mode msg) := by
  intro h
  unfold parseOutAction at h
  simp only [Slice.ofCell] at h
  simp only [uint32_reserveExtra] at h
  simp [TvmLean.OutAction.reserveExtra, Cell.mkOrdinary, Slice.haveRefs, Option.bind_eq_some_iff] at h

theorem NoSend.reserveExtra {prev : Cell} (m x : Nat) (extra : Cell) (h : NoSend prev) :
    NoSend (TvmLean.OutAction.reserveExtra m x prev extra) :=
  h.other rfl fun _ _ => parseOutAction_reserveExtra_send m x prev extra _ _

theorem OneSend.reserveExtra {prev : Cell} (m x : Nat) (extra : Cell) (h : OneSend prev) :
    OneSend (TvmLean.OutAction.reserveExtra m x prev extra) :=
  h.other rfl fun _ _ => parseOutAction_reserveExtra_send m x prev extra _ _

theorem sendsOnce_of_one {who : List Who} {e : Env} {old new acts : Cell} (h : OneSend acts) : SendsOnce who e old new acts :=
  Or.inl h

theorem sendsOnce_of_authorised {who : List Who} {e : Env} {old new acts : Cell} (h : Authorised who e old) :
    SendsOnce who e old new acts := Or.inr h

/-- **What is not told by an authorised message costs the contract no more than the message brought**: the messages it sends
are one at most, back to the sender, with no more than came (its fees apart). -/
theorem back_once_within {who : List Who} {e : Env} {old new acts : Cell} (h1 : SendsOnce who e old new acts)
    (h2 : SendsBack who e old new acts) (h3 : SendsWithin who e old new acts) (h : ¬Authorised who e old) :
    OneSend acts ∧ ∀ o, Sent e acts o → o.external = false ∧ o.dest = e.sender ∧ o.value.grams ≤ e.value :=
  ⟨h1.resolve_right h, fun o ho =>
    ⟨((h2 o ho).resolve_left h).2.1, ((h2 o ho).resolve_left h).2.2, (h3 o ho).resolve_left h⟩⟩

end TvmLean.Tx

namespace TvmLean

/-- `NoSend`, `OneSend` of a list of known actions. -/
syntax "one_send_close" : tactic
macro_rules
  | `(tactic| one_send_close) => `(tactic| with_reducible first
      | exact Tx.NoSend.empty
      | (refine Tx.NoSend.reserve _ _ ?_; one_send_close)
      | (refine Tx.OneSend.reserve _ _ ?_; one_send_close)
      | (refine Tx.NoSend.setCode _ ?_; one_send_close)
      | (refine Tx.OneSend.setCode _ ?_; one_send_close)
      | (refine Tx.NoSend.reserveExtra _ _ _ ?_; one_send_close)
      | (refine Tx.OneSend.reserveExtra _ _ _ ?_; one_send_close)
      | (refine Tx.OneSend.send _ _ ?_; one_send_close)
      | (refine Tx.NoSend.one ?_; one_send_close))

example (m m' x : Nat) (a : Cell) : Tx.OneSend (OutAction.sendMsg m (OutAction.reserve m' x Cell.empty) a) := by one_send_close

end TvmLean
