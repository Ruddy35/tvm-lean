import TvmLean.Proofs.Tx.Standard
import TvmLean.Proofs.Tx.OneSend
import TvmLean.Proofs.Tx.Sent

/-!
# An action list and what each action rests on

`ActsBy S C M sent c5`: the list `c5` is made, from the empty list, of the actions the instructions of the model install, each
`SENDRAWMSG` of a mode (its low byte) and a message that satisfy `S`, each `SETCODE` with a code that satisfies `C`; without `sent` it has no message, with it one at
most unless `M` holds. It is kept by an instruction that adds an
action (its constructors), so that a run is followed with nothing more known of the list so far; at its end it gives the rules on what a contract
sends and installs (`Tx.SendsBy`, `Tx.CodeBy`, ...).
-/

namespace TvmLean

open Tx

/-- See the module docstring. -/
inductive ActsBy (S : Nat → Cell → Prop) (C : Cell → Prop) (M : Prop) : Bool → Cell → Prop
  | empty : ActsBy S C M false Cell.empty
  | send {sent : Bool} {prev : Cell} (mode : Nat) (msg : Cell) : S (mode % 256) msg → (sent = false ∨ M) → ActsBy S C M sent prev →
    ActsBy S C M true (OutAction.sendMsg mode prev msg)
  | reserve {sent : Bool} {prev : Cell} (mode x : Nat) : ActsBy S C M sent prev → ActsBy S C M sent (OutAction.reserve mode x prev)
  | reserveExtra {sent : Bool} {prev : Cell} (mode x : Nat) (extra : Cell) : ActsBy S C M sent prev →
    ActsBy S C M sent (OutAction.reserveExtra mode x prev extra)
  | setCode {sent : Bool} {prev : Cell} (code : Cell) : C code → ActsBy S C M sent prev → ActsBy S C M sent (OutAction.setCode prev code)
  | weaken {c5 : Cell} : ActsBy S C M false c5 → ActsBy S C M true c5

namespace ActsBy

variable {S : Nat → Cell → Prop} {C : Cell → Prop} {M : Prop} {sent : Bool} {c5 : Cell}

/-- Every message sent satisfies `S`. -/
theorem of_send (h : ActsBy S C M sent c5) : ∀ mode msg, ActionIn c5 (.sendMsg mode msg) → S mode msg := by
  induction h with
  | empty => exact fun _ _ ⟨_, hi, _⟩ => (hi 0 (Nat.zero_le _) ⟨rfl, rfl⟩).elim
  | send m msg hs _ _ ih =>
    intro mode msg' h
    rcases h.cases rfl with h | h
    · have := parseOutAction_sendMsg_eq h; cases this; exact hs
    · exact ih _ _ h
  | reserve m x _ ih =>
    intro mode msg' h
    rcases h.cases rfl with h | h
    · exact (parseOutAction_reserve_send m x _ _ _ h).elim
    · exact ih _ _ h
  | reserveExtra m x extra _ ih =>
    intro mode msg' h
    rcases h.cases rfl with h | h
    · exact (parseOutAction_reserveExtra_send m x _ extra _ _ h).elim
    · exact ih _ _ h
  | setCode code _ _ ih =>
    intro mode msg' h
    rcases h.cases rfl with h | h
    · rw [parseOutAction_setCode] at h; cases h
    · exact ih _ _ h
  | weaken _ ih => exact ih

/-- Every code installed satisfies `C`. -/
theorem of_setCode (h : ActsBy S C M sent c5) : ∀ c, ActionIn c5 (.setCode c) → C c := by
  induction h with
  | empty => exact fun _ ⟨_, hi, _⟩ => (hi 0 (Nat.zero_le _) ⟨rfl, rfl⟩).elim
  | send m msg _ _ _ ih =>
    intro c h
    rcases h.cases rfl with h | h
    · have := parseOutAction_sendMsg_eq h; cases this
    · exact ih _ h
  | reserve m x _ ih =>
    intro c h
    rcases h.cases rfl with h | h
    · exact (parseOutAction_reserve m x _ _ h).elim
    · exact ih _ h
  | reserveExtra m x extra _ ih =>
    intro c h
    rcases h.cases rfl with h | h
    · exact (parseOutAction_reserveExtra m x _ extra _ h).elim
    · exact ih _ h
  | setCode code hc _ ih =>
    intro c h
    rcases h.cases rfl with h | h
    · rw [parseOutAction_setCode] at h; cases h; exact hc
    · exact ih _ h
  | weaken _ ih => exact ih

/-- No message, or one at most, unless `M`. -/
theorem few (h : ActsBy S C M sent c5) : M ∨ (sent = false → NoSend c5) ∧ OneSend c5 := by
  induction h with
  | empty => exact .inr ⟨fun _ => NoSend.empty, NoSend.one NoSend.empty⟩
  | send m msg _ hm _ ih =>
    rcases hm with hm | hm
    · rcases ih with ih | ih
      · exact .inl ih
      · exact .inr ⟨nofun, OneSend.send m msg (ih.1 hm)⟩
    · exact .inl hm
  | reserve m x _ ih => exact ih.imp id fun h => ⟨fun hs => NoSend.reserve m x (h.1 hs), OneSend.reserve m x h.2⟩
  | reserveExtra m x extra _ ih => exact ih.imp id fun h => ⟨fun hs => NoSend.reserveExtra m x extra (h.1 hs), OneSend.reserveExtra m x extra h.2⟩
  | setCode code _ _ ih => exact ih.imp id fun h => ⟨fun hs => NoSend.setCode code (h.1 hs), OneSend.setCode code h.2⟩
  | weaken _ ih => exact ih.imp id fun h => ⟨nofun, h.2⟩

end ActsBy

/-- `Carries e mode msg`: whatever the action phase makes of the message `msg` sent with the mode `mode`, it takes away no more than the message `e`
brought (`Tx.carries_of`, TvmLean/Proofs/Tx/Carries.lean). -/
def Tx.Carries (e : Env) (mode : Nat) (msg : Cell) : Prop := ∀ o, SentAs e mode msg o → o.value.grams ≤ e.value

namespace Tx

/-- **What a transaction may do without one of its masters**: nothing. The data change only told by one of `D`, a message leaves only told by
one of `S`, a code comes only from one of `K` (`ActsBy`); and of the data the fields `F` change only told by one of `M`; and told by none of `T` the
contract sends one message at most, which carries no more than came. What `contract-check --standard` proves of a contract too large for its paths to be
followed one by one. -/
def Guarded (F : List Place) (M D S T K : List Who) (e : Env) (old new actions : Cell) : Prop :=
  (∀ s ∈ F, s.Same new old ∨ Authorised M e old) ∧ (new = old ∨ Authorised D e old) ∧
    ActsBy (fun mode msg => Authorised S e old ∧ (Authorised T e old ∨ Carries e mode msg)) (fun _ => Authorised K e old) (Authorised T e old) true actions

variable {F : List Place} {M D S T K : List Who} {e : Env} {old new actions : Cell}

theorem Guarded.dataKept (h : Guarded F M D S T K e old new actions) : DataKept D e old new actions := h.2.1
theorem Guarded.fieldKept (h : Guarded F M D S T K e old new actions) {s : Place} (hs : s ∈ F) : FieldKept s M e old new actions := h.1 s hs
theorem Guarded.sendsBy (h : Guarded F M D S T K e old new actions) : SendsBy S e old new actions :=
  fun _ ⟨mode, msg, h', _⟩ => (h.2.2.of_send mode msg h').1
theorem Guarded.codeBy (h : Guarded F M D S T K e old new actions) : CodeBy K e old new actions :=
  fun ⟨c, hc⟩ => h.2.2.of_setCode c hc
theorem Guarded.sendsWithin (h : Guarded F M D S T K e old new actions) : SendsWithin T e old new actions :=
  fun o ⟨mode, msg, h', hs⟩ => (h.2.2.of_send mode msg h').2.imp id fun hc => hc o hs
theorem Guarded.sendsOnce (h : Guarded F M D S T K e old new actions) : SendsOnce T e old new actions :=
  h.2.2.few.symm.imp (·.2) id

end Tx

end TvmLean
