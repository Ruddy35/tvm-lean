import TvmLean.Proofs.Tx.Standard
import TvmLean.Proofs.Tx.OneSend
import TvmLean.Proofs.Tx.Sent
import TvmLean.Proofs.Tx.Reserve

/-!
# An action list and what each action rests on

`ActsBy S C M R held sent c5`: the list `c5` is made, from the empty list, of the actions the instructions of the model install, each
`SENDRAWMSG` of a mode (its low byte) and a message that satisfy `S`, each `SETCODE` with a code that satisfies `C`; without `sent` it has no message, with it one at
most unless `M` holds; with `held` it has a `RAWRESERVE` of an amount that satisfies `R` (of the balance before the message: what comes after sends no more than came),
and `S` is told whether there is one before the message. It is kept by an instruction that adds an
action (its constructors), so that a run is followed with nothing more known of the list so far; at its end it gives the rules on what a contract
sends and installs (`Tx.SendsBy`, `Tx.CodeBy`, ...).
-/

namespace TvmLean

open Tx

/-- See the module docstring. -/
inductive ActsBy (S : Bool → Nat → Cell → Prop) (C : Cell → Prop) (M : Prop) (R : Nat → Prop) : Bool → Bool → Cell → Prop
  | empty : ActsBy S C M R false false Cell.empty
  | send {held sent : Bool} {prev : Cell} (mode : Nat) (msg : Cell) : S held (mode % 256) msg → (sent = false ∨ M) → ActsBy S C M R held sent prev →
    ActsBy S C M R held true (OutAction.sendMsg mode prev msg)
  | reserve {held sent : Bool} {prev : Cell} (mode x : Nat) : ActsBy S C M R held sent prev → ActsBy S C M R held sent (OutAction.reserve mode x prev)
  | hold {held sent : Bool} {prev : Cell} (mode x : Nat) : (natLenBits x + 7) / 8 < 16 → (mode % 256 = 0 ∨ mode % 256 = 2) → R x → ActsBy S C M R held sent prev →
    ActsBy S C M R true sent (OutAction.reserve mode x prev)
  | reserveExtra {held sent : Bool} {prev : Cell} (mode x : Nat) (extra : Cell) : ActsBy S C M R held sent prev →
    ActsBy S C M R held sent (OutAction.reserveExtra mode x prev extra)
  | setCode {held sent : Bool} {prev : Cell} (code : Cell) : C code → ActsBy S C M R held sent prev → ActsBy S C M R held sent (OutAction.setCode prev code)
  | weaken {held : Bool} {c5 : Cell} : ActsBy S C M R held false c5 → ActsBy S C M R held true c5
  | forget {sent : Bool} {c5 : Cell} : ActsBy S C M R true sent c5 → ActsBy S C M R false sent c5
  /-- Any list, if all is satisfied by whatever is in it (a list out of a message with the right signature). -/
  | any {c5 : Cell} : (∀ held mode msg, S held mode msg) → (∀ code, C code) → M → ActsBy S C M R false true c5

namespace ActsBy

variable {S : Bool → Nat → Cell → Prop} {C : Cell → Prop} {M : Prop} {R : Nat → Prop} {held sent : Bool} {c5 : Cell}

/-- With `held` there is such a reserve. -/
theorem holds (h : ActsBy S C M R held sent c5) : held = true → Holds R c5 := by
  induction h with
  | empty => nofun
  | send m msg _ _ _ ih => exact fun h => (ih h).tail rfl fun h => Nat.succ_ne_zero _ h.2
  | reserve m x _ ih => exact fun h => (ih h).tail rfl fun h => Nat.succ_ne_zero _ h.2
  | hold m x hx hm hr _ _ => exact fun _ => Holds.reserve m x _ hx hm hr
  | reserveExtra m x extra _ ih => exact fun h => (ih h).tail rfl fun h => Nat.succ_ne_zero _ h.2
  | setCode code _ _ ih => exact fun h => (ih h).tail rfl fun h => Nat.succ_ne_zero _ h.2
  | weaken _ ih => exact ih
  | forget _ _ => nofun
  | any _ _ _ => nofun

/-- Every message sent satisfies `S`, with what the list before it holds. -/
theorem of_send (h : ActsBy S C M R held sent c5) :
    ∀ mode msg prev, SendsAfter c5 mode msg prev → ∃ held', S held' mode msg ∧ (held' = true → Holds R prev) := by
  induction h with
  | empty => exact fun _ _ _ ⟨_, hi, _⟩ => (hi 0 (Nat.zero_le _) ⟨rfl, rfl⟩).elim
  | @send held _ _ m msg hs _ h' ih =>
    intro mode msg' prev h
    rcases h.cases rfl with ⟨h, rfl⟩ | h
    · have := parseOutAction_sendMsg_eq h; cases this; exact ⟨held, hs, h'.holds⟩
    · exact ih _ _ _ h
  | reserve m x _ ih | hold m x _ _ _ _ ih =>
    intro mode msg' prev h
    rcases h.cases rfl with ⟨h, _⟩ | h
    · exact (parseOutAction_reserve_send m x _ _ _ h).elim
    · exact ih _ _ _ h
  | reserveExtra m x extra _ ih =>
    intro mode msg' prev h
    rcases h.cases rfl with ⟨h, _⟩ | h
    · exact (parseOutAction_reserveExtra_send m x _ extra _ _ h).elim
    · exact ih _ _ _ h
  | setCode code _ _ ih =>
    intro mode msg' prev h
    rcases h.cases rfl with ⟨h, _⟩ | h
    · rw [parseOutAction_setCode] at h; cases h
    · exact ih _ _ _ h
  | weaken _ ih | forget _ ih => exact ih
  | any hs _ _ => exact fun mode msg _ _ => ⟨false, hs _ _ _, nofun⟩

/-- Every code installed satisfies `C`. -/
theorem of_setCode (h : ActsBy S C M R held sent c5) : ∀ c, ActionIn c5 (.setCode c) → C c := by
  induction h with
  | empty => exact fun _ ⟨_, hi, _⟩ => (hi 0 (Nat.zero_le _) ⟨rfl, rfl⟩).elim
  | send m msg _ _ _ ih =>
    intro c h
    rcases h.cases rfl with h | h
    · have := parseOutAction_sendMsg_eq h; cases this
    · exact ih _ h
  | reserve m x _ ih | hold m x _ _ _ _ ih =>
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
  | weaken _ ih | forget _ ih => exact ih
  | any _ hc _ => exact fun c _ => hc c

/-- No message, or one at most, unless `M`. -/
theorem few (h : ActsBy S C M R held sent c5) : M ∨ (sent = false → NoSend c5) ∧ OneSend c5 := by
  induction h with
  | empty => exact .inr ⟨fun _ => NoSend.empty, NoSend.one NoSend.empty⟩
  | send m msg _ hm _ ih =>
    rcases hm with hm | hm
    · rcases ih with ih | ih
      · exact .inl ih
      · exact .inr ⟨nofun, OneSend.send m msg (ih.1 hm)⟩
    · exact .inl hm
  | reserve m x _ ih | hold m x _ _ _ _ ih => exact ih.imp id fun h => ⟨fun hs => NoSend.reserve m x (h.1 hs), OneSend.reserve m x h.2⟩
  | reserveExtra m x extra _ ih => exact ih.imp id fun h => ⟨fun hs => NoSend.reserveExtra m x extra (h.1 hs), OneSend.reserveExtra m x extra h.2⟩
  | setCode code _ _ ih => exact ih.imp id fun h => ⟨fun hs => NoSend.setCode code (h.1 hs), OneSend.setCode code h.2⟩
  | weaken _ ih => exact ih.imp id fun h => ⟨nofun, h.2⟩
  | forget _ ih => exact ih
  | any _ _ hm => exact .inl hm

end ActsBy

/-- `Carries e mode msg`: whatever the action phase makes of the message `msg` sent with the mode `mode`, it takes away no more than the message `e`
brought (`Tx.carries_of`, TvmLean/Proofs/Tx/Carries.lean). -/
def Tx.Carries (e : Env) (mode : Nat) (msg : Cell) : Prop := ∀ o, SentAs e mode msg o → o.value.grams ≤ e.value

/-- `Answers e mode msg`: whatever the action phase makes of the message `msg` sent with the mode `mode`, it goes back to whoever wrote: to the address the internal message
of `e` came from, as the action phase writes it (`destAs`: the same bits, but for an `addr_var` that fits an `addr_std`, written so, and an anycast, whose prefix
becomes the account's own). -/
def Tx.Answers (e : Env) (mode : Nat) (msg : Cell) : Prop := e.kind = .internal ∧ ∀ o, SentAs e mode msg o → o.external = false ∧ o.dest = destAs e.addr e.sender

namespace Tx

/-- **Not told by an authorised message, the contract only answers**: whatever it sends goes back to whoever wrote (`Answers`). -/
def AnswersBy (who : List Who) (e : Env) (old _new actions : Cell) : Prop :=
  ∀ o, Sent e actions o → Authorised who e old ∨ (e.kind = .internal ∧ o.external = false ∧ o.dest = destAs e.addr e.sender)

/-- **What a transaction may do without one of its masters**: nothing. The data change only told by one of `D`, a message leaves only told by
one of `S`, a code comes only from one of `K` (`ActsBy`); and of the data the fields `F` change only told by one of `M`; and told by none of `T` the
contract sends one message at most, which carries no more than came
(by what is written in it, or because the contract has reserved the balance it had before); and told by none of `B` it only answers whoever wrote.

Of data that are an ordinary cell, and they stay one but told by one of `K` (a new code that runs at once may do anything with them): of a library cell or a
Merkle proof in their place nothing is said. What `contract-check --standard` proves of a contract too large for its paths to be
followed one by one. -/
def Guarded (F : List Place) (M D S T K B : List Who) (e : Env) (old new actions : Cell) : Prop :=
  old.special = false → (new.special = false ∨ Authorised K e old) ∧ (∀ s ∈ F, s.Same new old ∨ Authorised M e old) ∧ (new = old ∨ Authorised D e old) ∧
    ActsBy (fun held mode msg => Authorised S e old ∧ (Authorised B e old ∨ Answers e mode msg) ∧ (Authorised T e old ∨ held = true ∨ Carries e mode msg)) (fun _ => Authorised K e old) (Authorised T e old)
      (e.balance ≤ e.value + ·) false true actions

variable {F : List Place} {M D S T K B : List Who} {e : Env} {old new actions : Cell}

variable (ho : old.special = false)
include ho

theorem Guarded.dataKept (h : Guarded F M D S T K B e old new actions) : DataKept D e old new actions := (h ho).2.2.1
theorem Guarded.fieldKept (h : Guarded F M D S T K B e old new actions) {s : Place} (hs : s ∈ F) : FieldKept s M e old new actions := (h ho).2.1 s hs
theorem Guarded.sendsBy (h : Guarded F M D S T K B e old new actions) : SendsBy S e old new actions :=
  fun _ ⟨mode, msg, prev, h', _⟩ => ((h ho).2.2.2.of_send mode msg prev h').elim fun _ h => h.1.1
theorem Guarded.codeBy (h : Guarded F M D S T K B e old new actions) : CodeBy K e old new actions :=
  fun ⟨c, hc⟩ => (h ho).2.2.2.of_setCode c hc
theorem Guarded.sendsWithin (h : Guarded F M D S T K B e old new actions) : SendsWithin T e old new actions :=
  fun o ⟨mode, msg, prev, h', hs, hw⟩ => ((h ho).2.2.2.of_send mode msg prev h').elim fun _ h =>
    h.1.2.2.imp id fun hc => hc.elim (fun hr => hw.of_holds (h.2 hr)) (· o hs)
theorem Guarded.answersBy (h : Guarded F M D S T K B e old new actions) : AnswersBy B e old new actions :=
  fun o ⟨mode, msg, prev, h', hs, _⟩ => ((h ho).2.2.2.of_send mode msg prev h').elim fun _ h => h.1.2.1.imp id fun ha => ⟨ha.1, ha.2 o hs⟩
theorem Guarded.sendsOnce (h : Guarded F M D S T K B e old new actions) : SendsOnce T e old new actions :=
  (h ho).2.2.2.few.symm.imp (·.2) id

end Tx

end TvmLean
