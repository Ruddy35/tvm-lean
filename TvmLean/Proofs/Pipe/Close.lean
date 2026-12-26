import TvmLean.Proofs.Check.Attr
import TvmLean.Proofs.Tx.OneSend

/-!
# What closes the forms of rules the pipeline writes

"One message at most" (`Tx.OneSend`), of the action lists a run writes, as rewriting rules for the closers of a rule (`check_close`,
TvmLean/Proofs/Check/Rules.lean): an `Inv.lean` of the pipeline imports this module.
-/

namespace TvmLean.Pipe

open TvmLean.Tx

@[check_close] theorem noSend_empty : NoSend Cell.empty = True := eq_true NoSend.empty
@[check_close] theorem oneSend_empty : OneSend Cell.empty = True := eq_true NoSend.empty.one
@[check_close] theorem noSend_reserve (m x : Nat) {prev : Cell} (h : NoSend prev) : NoSend (OutAction.reserve m x prev) = True := eq_true (h.reserve m x)
@[check_close] theorem oneSend_reserve (m x : Nat) {prev : Cell} (h : OneSend prev) : OneSend (OutAction.reserve m x prev) = True := eq_true (h.reserve m x)
@[check_close] theorem noSend_reserveExtra (m x : Nat) (extra : Cell) {prev : Cell} (h : NoSend prev) :
    NoSend (OutAction.reserveExtra m x prev extra) = True := eq_true (h.reserveExtra m x extra)
@[check_close] theorem oneSend_reserveExtra (m x : Nat) (extra : Cell) {prev : Cell} (h : OneSend prev) :
    OneSend (OutAction.reserveExtra m x prev extra) = True := eq_true (h.reserveExtra m x extra)
@[check_close] theorem oneSend_send (m : Nat) (msg : Cell) {prev : Cell} (h : NoSend prev) : OneSend (OutAction.sendMsg m prev msg) = True :=
  eq_true (OneSend.send m msg h)

example (m m' x : Nat) (a : Cell) : OneSend (OutAction.sendMsg m (OutAction.reserve m' x Cell.empty) a) := by simp only [check_close]

end TvmLean.Pipe
