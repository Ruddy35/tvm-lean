import TvmLean.Proofs.Tx.ActionPhase
import TvmLean.Proofs.Tx.JpNamed
import TvmLean.Proofs.Tx.OutMsg
import TvmLean.Proofs.Tx.ReserveLeaves

/-!
# The outbound messages of the actions

What each action does to the messages sent, the balance and the inbound message's value: `actionSendMsg_out`
(C++ `try_action_send_msg`) adds at most one message, the one `SentAs` (TvmLean/Proofs/Tx/OutMsg.lean) says; the others
none. `APKeeps e acts m t ap` is what they keep together: every message sent so far is that of an action of the list
`acts`, and the balance and the inbound message's value are at most those of the environment `e` the contract ran in
(`*_keeps`). TvmLean/Proofs/Tx/ActionOut.lean follows it through the action phase.
-/

namespace TvmLean.Tx

open TvmLean.Proofs.TxTac

/-! ## Sending a message -/

/-- Every message of `o'` is one of `o` or satisfies `Q`. -/
def Adds (o : Array Cell) (Q : Cell → Prop) (o' : Array Cell) : Prop := ∀ m ∈ o', m ∈ o ∨ Q m

theorem Adds.refl (o : Array Cell) (Q : Cell → Prop) : Adds o Q o := fun _ h => Or.inl h

theorem Adds.push {o o' : Array Cell} {Q : Cell → Prop} (h : Adds o Q o') {m : Cell} (hm : Q m) :
    Adds o Q (o'.push m) := by
  intro x hx
  rcases Array.mem_push.mp hx with hx | rfl
  · exact h x hx
  · exact Or.inr hm

theorem checkReplaceSrcAddr_out (t : Tx) (src : BitString) :
    OKo (fun s : BitString => s = t.myAddr.bits ∨ s = t.myAddrExact.bits) (t.checkReplaceSrcAddr src) := by
  unfold Tx.checkReplaceSrcAddr
  tx_vcg
  · exact Or.inl rfl
  · rename_i h
    simpa using h

set_option maxHeartbeats 2000000 in
theorem checkRewriteDestAddr_out (t : Tx) (dest : BitString) (any : Bool) :
    OKo (fun r : BitString × Bool => r.1 = destAs t.account.addr dest) (t.checkRewriteDestAddr dest any) := by
  unfold Tx.checkRewriteDestAddr
  tx_vcg
  all_goals first
    | (unfold destAs; rw [if_pos (by assumption)]; done)
    | (rw [destAs_of (by assumption) (by assumption)]
       subst_vars
       simp_all (config := { zetaDelta := true }) [destWritten, otherAnycast, anycastBits] <;> grind)

/-- The environment of `e` that the action phase uses is that of `t`. -/
structure ActEnv (e : Env) (t : Tx) : Prop where
  addr : e.addr = t.account.addr
  myAddr : e.myAddr = t.myAddr
  myAddrExact : e.myAddrExact = t.myAddrExact
  now : e.now = t.now

/-- What sending keeps of the transaction: its messages, and of the inbound message's value at most what was left. -/
@[reducible] def SendKeep (t u : Tx) : Prop :=
  u.outMsgs = t.outMsgs ∧ u.now = t.now ∧ u.msgBalanceRemaining ≤ t.msgBalanceRemaining ∧ u.account = t.account ∧
    u.myAddr = t.myAddr ∧ u.myAddrExact = t.myAddrExact

/-- What sending keeps of the action phase: its messages but for those that satisfy `P`, and at most what was left of
the balance. -/
@[reducible] def ApKeep (ap : ActionPhase) (P : Cell → Prop) (ap' : ActionPhase) : Prop :=
  ap'.remainingBalance ≤ ap.remainingBalance ∧ Adds ap.outMsgs P ap'.outMsgs

/-- `mode` is `mode₀` without flags the value does not depend on. -/
@[reducible] def ModeOf (mode₀ mode : Nat) : Prop :=
  mode &&& 0x80 = mode₀ &&& 0x80 ∧ mode &&& 0x40 = mode₀ &&& 0x40 ∧ (mode₀ &&& 0xc0 = 0 → mode &&& 1 = mode₀ &&& 1)

/-- The value while it is computed. -/
@[reducible] def ReqOf (e : Env) (mode₀ : Nat) (value : Currencies) (req : Int) : Prop :=
  (mode₀ &&& 0xc0 = 0 → req ≤ value.grams ∧ (mode₀ &&& 1 ≠ 0 → req = value.grams)) ∧
    (mode₀ &&& 0x80 = 0 → req ≤ value.grams + e.value)

/-- Bits of a number below 256 decide the bits 1, 16, 64 and 128 of it. -/
theorem and_mod (m k : Nat) (hk : k < 256) : m &&& k = m % 256 &&& k := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h : (m % 256).testBit i = (decide (i < 8) && m.testBit i) := Nat.testBit_mod_two_pow m 8 i
  rw [Nat.testBit_and, Nat.testBit_and, h]
  by_cases hi : i < 8
  · simp [hi]
  · have : k.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk (show 2 ^ 8 ≤ 2 ^ i from Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this]

theorem sub_and_mod (m k : Nat) (hk : k < 256) : (m - (m &&& k)) % 256 = m % 256 - (m % 256 &&& k) := by
  have h1 := and_mod m k hk
  have h2 : m % 256 &&& k ≤ m % 256 := Nat.and_le_left
  omega

set_option maxRecDepth 100000 in
theorem ModeOf.sub16 {m₀ m : Nat} (h : ModeOf m₀ m) : ModeOf m₀ (m - (m &&& 16)) := by
  have key : ∀ r < 256, (r - (r &&& 16)) &&& 0x80 = r &&& 0x80 ∧ (r - (r &&& 16)) &&& 0x40 = r &&& 0x40 ∧
      (r - (r &&& 16)) &&& 1 = r &&& 1 := by decide
  obtain ⟨k1, k2, k3⟩ := key (m % 256) (Nat.mod_lt _ (by decide))
  have e := sub_and_mod m 16 (by decide)
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun h0 => ?_⟩
  · rw [and_mod _ 0x80 (by decide), e, k1, ← and_mod _ 0x80 (by decide)]; exact h1
  · rw [and_mod _ 0x40 (by decide), e, k2, ← and_mod _ 0x40 (by decide)]; exact h2
  · rw [and_mod _ 1 (by decide), e, k3, ← and_mod _ 1 (by decide)]; exact h3 h0

set_option maxRecDepth 100000 in
theorem and_c0 (m : Nat) : m &&& 0xc0 = 0 ↔ m &&& 0x80 = 0 ∧ m &&& 0x40 = 0 := by
  have key : ∀ r < 256, r &&& 0xc0 = 0 ↔ r &&& 0x80 = 0 ∧ r &&& 0x40 = 0 := by decide
  rw [and_mod _ 0xc0 (by decide), and_mod _ 0x80 (by decide), and_mod _ 0x40 (by decide)]
  exact key (m % 256) (Nat.mod_lt _ (by decide))

set_option maxRecDepth 100000 in
theorem ModeOf.sub1 {m₀ m : Nat} (h : ModeOf m₀ m) (h8 : m &&& 0x80 ≠ 0) : ModeOf m₀ (m - (m &&& 1)) := by
  have key : ∀ r < 256, (r - (r &&& 1)) &&& 0x80 = r &&& 0x80 ∧ (r - (r &&& 1)) &&& 0x40 = r &&& 0x40 := by decide
  obtain ⟨k1, k2⟩ := key (m % 256) (Nat.mod_lt _ (by decide))
  have e := sub_and_mod m 1 (by decide)
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun h0 => ?_⟩
  · rw [and_mod _ 0x80 (by decide), e, k1, ← and_mod _ 0x80 (by decide)]; exact h1
  · rw [and_mod _ 0x40 (by decide), e, k2, ← and_mod _ 0x40 (by decide)]; exact h2
  · exact absurd (h1.trans ((and_c0 m₀).mp h0).1) h8

/-- What `actionSendMsg_out` says of a result. -/
@[reducible] def SendGood (t₀ : Tx) (ap₀ : ActionPhase) (P : Cell → Prop) (r : Int × Tx × ActionPhase) : Prop :=
  SendKeep t₀ r.2.1 ∧ ApKeep ap₀ P r.2.2

theorem skip_good {t₀ : Tx} {ap₀ ap : ActionPhase} {P : Cell → Prop} {inv : Bool} {gv : Nat}
    {skip : ActionPhase → Int → Int × Tx × ActionPhase}
    (h : skip = fun ap code => if inv = true then
      (0, t₀, if gv ≥ 8 then { ap with skippedActions := ap.skippedActions + 1 } else ap) else (code, t₀, ap))
    (ha : ApKeep ap₀ P ap) (c : Int) : SendGood t₀ ap₀ P (skip ap c) := by
  subst h
  dsimp only
  have ht : SendKeep t₀ t₀ := ⟨rfl, rfl, Nat.le_refl _, rfl, rfl, rfl⟩
  split
  · split <;> exact ⟨ht, ha⟩
  · exact ⟨ht, ha⟩

theorem collect_good {ap₀ ap : ActionPhase} {P : Cell → Prop} {fine : Nat} {collectFine : ActionPhase → ActionPhase}
    (h : collectFine = fun ap => let f := Nat.min fine ap.remainingBalance
      { ap with actionFine := ap.actionFine + f, remainingBalance := ap.remainingBalance - f }) (ha : ApKeep ap₀ P ap) :
    ApKeep ap₀ P (collectFine ap) := by
  subst h
  exact ⟨Nat.le_trans (Nat.sub_le _ _) ha.1, ha.2⟩

/-- The phase with some of the balance spent. -/
theorem ApKeep.spend {ap₀ ap ap' : ActionPhase} {P : Cell → Prop} (h : ApKeep ap₀ P ap) (x : Nat)
    (h1 : ap'.remainingBalance = ap.remainingBalance - x) (h2 : ap'.outMsgs = ap.outMsgs) : ApKeep ap₀ P ap' :=
  ⟨by rw [h1]; exact Nat.le_trans (Nat.sub_le _ _) h.1, by rw [h2]; exact h.2⟩

theorem ApKeep.same {ap₀ ap ap' : ActionPhase} {P : Cell → Prop} (h : ApKeep ap₀ P ap)
    (h1 : ap'.remainingBalance = ap.remainingBalance) (h2 : ap'.outMsgs = ap.outMsgs) : ApKeep ap₀ P ap' :=
  ⟨by rw [h1]; exact h.1, by rw [h2]; exact h.2⟩

theorem ApKeep.sent {ap₀ ap ap' : ActionPhase} {P : Cell → Prop} (h : ApKeep ap₀ P ap) {m : Cell} (hm : P m)
    (h1 : ap'.remainingBalance = ap.remainingBalance) (h2 : ap'.outMsgs = ap.outMsgs.push m) : ApKeep ap₀ P ap' :=
  ⟨by rw [h1]; exact h.1, by rw [h2]; exact h.2.push hm⟩

theorem ApKeep.refl (ap : ActionPhase) (P : Cell → Prop) : ApKeep ap P ap := ⟨Nat.le_refl _, Adds.refl _ _⟩

theorem SendKeep.refl (t : Tx) : SendKeep t t := ⟨rfl, rfl, Nat.le_refl _, rfl, rfl, rfl⟩

theorem SendKeep.taken {t₀ t t' : Tx} (h : SendKeep t₀ t) (h1 : t'.outMsgs = t.outMsgs) (h2 : t'.now = t.now)
    (h3 : t'.msgBalanceRemaining = 0) (h4 : t'.account = t.account) (h5 : t'.myAddr = t.myAddr)
    (h6 : t'.myAddrExact = t.myAddrExact) : SendKeep t₀ t' :=
  ⟨h1.trans h.1, h2.trans h.2.1, by rw [h3]; exact Nat.zero_le _, h4.trans h.2.2.2.1, h5.trans h.2.2.2.2.1,
    h6.trans h.2.2.2.2.2⟩

theorem SendKeep.at_ {t u : Tx} (h : SendKeep t u) : u.now = t.now := h.2.1

/-! The value while it is computed. -/

theorem ReqOf.start {e : Env} {mode₀ : Nat} {v₀ : Currencies} {g : Nat} (h : g = v₀.grams) : ReqOf e mode₀ v₀ (g : Int) := by
  subst h
  exact ⟨fun _ => ⟨Int.le_refl _, fun _ => rfl⟩, fun _ => by omega⟩

/-- Mode 128: whatever is left. -/
theorem ReqOf.all {e : Env} {mode₀ mode : Nat} {v₀ : Currencies} {req : Int} (h : (mode &&& 0x80 != 0) = true)
    (hm : ModeOf mode₀ mode) : ReqOf e mode₀ v₀ req := by
  have h' : mode₀ &&& 0x80 ≠ 0 := by rw [← hm.1]; simpa using h
  exact ⟨fun h0 => absurd ((and_c0 _).mp h0).1 h', fun h0 => absurd h0 h'⟩

/-- Mode 64: with what is left of the inbound message's value. -/
theorem ReqOf.carry {e : Env} {mode₀ mode g : Nat} {v₀ : Currencies} {t₀ t : Tx} (h : (mode &&& 0x40 != 0) = true)
    (hm : ModeOf mode₀ mode) (hg : g = v₀.grams) (ht : SendKeep t₀ t) (hv : t₀.msgBalanceRemaining ≤ e.value) :
    ReqOf e mode₀ v₀ ((g : Int) + (t.msgBalanceRemaining : Int)) := by
  have h' : mode₀ &&& 0x40 ≠ 0 := by rw [← hm.2.1]; simpa using h
  exact ⟨fun h0 => absurd ((and_c0 _).mp h0).2 h', fun _ => by have := ht.2.2.1; omega⟩

/-- Mode 64 without the flag 1: less the fines and the gas. -/
theorem ReqOf.fined {e : Env} {mode₀ mode : Nat} {v₀ : Currencies} {req : Int} (h : (mode &&& 0x40 != 0) = true)
    (hm : ModeOf mode₀ mode) (hr : ReqOf e mode₀ v₀ req) (x y : Nat) : ReqOf e mode₀ v₀ (req - (x : Int) - (y : Int)) := by
  have h' : mode₀ &&& 0x40 ≠ 0 := by rw [← hm.2.1]; simpa using h
  exact ⟨fun h0 => absurd ((and_c0 _).mp h0).2 h', fun h0 => by have := hr.2 h0; omega⟩

theorem ModeOf.refl (m : Nat) : ModeOf m m := ⟨rfl, rfl, fun _ => rfl⟩

theorem ModeOf.sub1' {m₀ m m' : Nat} (h : (m' &&& 0x80 != 0) = true) (hm' : ModeOf m₀ m') (hm : ModeOf m₀ m) :
    ModeOf m₀ (m - (m &&& 1)) := hm.sub1 (by rw [hm.1, ← hm'.1]; simpa using h)

/-- The value of the message sent. -/
theorem ValueAs.of_req {e : Env} {mode₀ : Nat} {v₀ : Currencies} {req brutto : Int} {rem rem₀ : Nat} {x : Option Cell}
    (hr : ReqOf e mode₀ v₀ req) (h1 : req ≤ brutto) (h2 : ¬(rem : Int) < brutto) (h3 : rem ≤ rem₀) (hb : rem₀ ≤ e.balance) :
    ValueAs e mode₀ v₀ { grams := req.toNat, extra := x } := by
  refine ⟨fun h0 => ⟨?_, fun h => ?_⟩, fun h0 => ?_, ?_⟩
  · have := (hr.1 h0).1; simp only; omega
  · have := (hr.1 h0).2 h; simp only; omega
  · have := hr.2 h0; simp only; omega
  · simp only; omega

/-- A body moved into a reference is not moved again. -/
theorem body_moved {body body₀ : Slice} (h : body = body₀ ∨ body = bodyInRef body₀) {b c : Bool}
    (h' : (b && c && !(body.readBits 1)[0]!) = true) : body = body₀ := by
  rcases h with h | h
  · exact h
  · subst h
    unfold bodyInRef at h' ⊢
    split
    · rfl
    · rename_i h1
      rw [if_neg h1] at h'
      simp [Slice.readBits, Slice.ofCell, Cell.mkOrdinary] at h'

theorem body_in {body body₀ : Slice} {b c : Bool} (h' : (b && c && !(body.readBits 1)[0]!) = true)
    (h : body = body₀ ∨ body = bodyInRef body₀) :
    Slice.ofCell (Cell.mkOrdinary #[true] #[(body.advanceBits 1).toCellRemaining]) = body₀ ∨
      Slice.ofCell (Cell.mkOrdinary #[true] #[(body.advanceBits 1).toCellRemaining]) = bodyInRef body₀ := by
  have h1 : ¬(body₀.readBits 1)[0]! = true := by
    rw [← body_moved h h']
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h'
    simp [h'.2]
  rw [body_moved h h', bodyInRef, if_neg h1]; exact Or.inr rfl

/-- The cell of an internal message, as it is written. -/
theorem outCell_int {ihr bounce : Bool} {src dest : BitString} {grams : Nat} {extra : Option Cell} {x f lt now : Nat}
    {init body : Slice} :
    (({} : W).bool false |>.bool ihr |>.bool bounce |>.bool false |>.bitStr src |>.bitStr dest
      |>.currencies { grams, extra } |>.grams x |>.grams f |>.uint lt 64 |>.uint now 32 |>.slice init |>.slice body
      |>.cell) =
      OutMsg.cell ⟨false, ihr, bounce, src, dest, { grams, extra }, x, f, lt, now, init, body⟩ := rfl

theorem outCell_ext {src dest : BitString} {lt now : Nat} {init body : Slice} :
    (({} : W).uint 3 2 |>.bitStr src |>.bitStr dest |>.uint lt 64 |>.uint now 32 |>.slice init |>.slice body |>.cell) =
      OutMsg.cell ⟨true, true, false, src, dest, { grams := 0 }, 0, 0, lt, now, init, body⟩ := rfl

theorem ReqOf.less {e : Env} {mode₀ mode : Nat} {v₀ : Currencies} {req req' : Int} {x : Nat} (hm : ModeOf mode₀ mode)
    (h : ¬(mode &&& 1 != 0) = true) (hr : ReqOf e mode₀ v₀ req) (h' : req' = req - (x : Int)) : ReqOf e mode₀ v₀ req' := by
  refine ⟨fun h0 => ⟨by have := (hr.1 h0).1; omega, fun h1 => ?_⟩, fun h0 => by have := hr.2 h0; omega⟩
  refine absurd ?_ h
  rw [hm.2.2 h0]; simpa using h1

/-- What the action phase keeps, at a join point or a result. -/
syntax "ap_keep" : tactic
macro_rules
  | `(tactic| ap_keep) => `(tactic| first
      | with_reducible assumption
      | exact ApKeep.refl _ _
      | exact collect_good (by assumption) (by ap_keep)
      | (tx_def; ap_keep)
      | exact ApKeep.same (by with_reducible assumption) (by with_reducible rfl) (by with_reducible rfl)
      | exact ApKeep.spend (by with_reducible assumption) _ (by with_reducible rfl) (by with_reducible rfl)
      | exact ApKeep.sent (by with_reducible assumption) (by with_reducible assumption) (by with_reducible rfl)
          (by with_reducible rfl))

syntax "send_keep" : tactic
macro_rules
  | `(tactic| send_keep) => `(tactic| first
      | with_reducible assumption
      | exact SendKeep.refl _
      | (tx_def; send_keep)
      | (refine SendKeep.taken (by with_reducible assumption) ?_ ?_ ?_ ?_ ?_ ?_ <;> with_reducible rfl))

/-- The goals of `actionSendMsg_out`. -/
macro "send_close_" : tactic => `(tactic| first
  | with_reducible assumption
  | tx_absurd
  | exact ⟨by send_keep, by ap_keep⟩
  | exact skip_good (by assumption) (by ap_keep) _
  | (split <;> first
      | exact skip_good (by assumption) (by ap_keep) _
      | exact ⟨by send_keep, by ap_keep⟩)
  | ap_keep
  | send_keep
  | (subst_vars; with_reducible assumption)
  | exact ⟨rfl, rfl, fun _ => rfl⟩
  | exact ReqOf.start (by with_reducible assumption)
  | exact ReqOf.all (by with_reducible assumption) (by with_reducible assumption)
  | exact ReqOf.less (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption)
      (by with_reducible assumption)
  | (tx_def; first | exact ModeOf.sub16 (by with_reducible assumption)
                   | exact ModeOf.sub1' (by with_reducible assumption) (by with_reducible assumption)
                       (by with_reducible assumption))
  | (tx_def; exact body_in (by with_reducible assumption) (by with_reducible assumption))
  | (tx_def; with_reducible rfl)
  | (tx_def; exact ReqOf.start (by with_reducible assumption))
  | (tx_def; exact ReqOf.fined (by with_reducible assumption) (by with_reducible assumption)
      (by with_reducible assumption) _ _)
  | ((repeat tx_def Int); exact ReqOf.carry (by with_reducible assumption) (by with_reducible assumption)
      (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption))
  | ((repeat tx_def Nat); first | exact ModeOf.refl _ | exact (ModeOf.refl _).sub16)
  | (tx_def; dsimp only; first | with_reducible assumption | (tx_def; rfl))
  | (tx_def; (first | exact Or.inl rfl | exact Or.inr rfl | assumption); done)
  | (tx_def; tx_def; (first | exact Or.inl rfl | exact Or.inr rfl | assumption | omega); done)
  | (tx_def; tx_def; tx_def; (first | exact Or.inl rfl | exact Or.inr rfl | assumption | omega); done)
  | fail)

set_option maxHeartbeats 20000000 in
/-- **The message of a `SENDRAWMSG`**: `try_action_send_msg` adds at most one message to those sent, that of the action
(`SentAs`), and leaves at most the balance and the inbound message's value it had. -/
theorem actionSendMsg_out (e : Env) (t₀ : Tx) (ap₀ : ActionPhase) (sl : SizeLimits) (mode₀ : Nat) (msg : Cell)
    (redo : Nat) (he : ActEnv e t₀) (hv : t₀.msgBalanceRemaining ≤ e.value) (hb : ap₀.remainingBalance ≤ e.balance) :
    OKe (SendGood t₀ ap₀ fun m => ∃ o : OutMsg, m = o.cell ∧ SentAs e mode₀ msg o)
      (t₀.actionSendMsg ap₀ sl mode₀ msg redo) := by
  unfold Tx.actionSendMsg
  rcases hp : parseRelaxedMsg msg validateMaxCells with _ | ⟨info, init₀, body₀, libs⟩
  · tx_vcg_named [fun ap : ActionPhase => ApKeep ap₀ (fun m => ∃ o : OutMsg, m = o.cell ∧ SentAs e mode₀ msg o) ap,
      fun mode : Nat => ModeOf mode₀ mode] (first
        | send_close_)
  cases info with
  | ext src₀ dest₀ =>
    dsimp (config := { zeta := false }) only
    tx_vcg_named [fun ap : ActionPhase => ApKeep ap₀ (fun m => ∃ o : OutMsg, m = o.cell ∧ SentAs e mode₀ msg o) ap,
      fun t : Tx => SendKeep t₀ t, fun mode : Nat => ModeOf mode₀ mode,
      fun init : Slice => init = init₀ ∨ init = initInRef init₀,
      fun body : Slice => body = body₀ ∨ body = bodyInRef body₀,
      fun newMsg : Cell => ∃ o : OutMsg, newMsg = o.cell ∧ SentAs e mode₀ msg o] (first
        | send_close_
        | (apply Exists.intro
           apply And.intro
           · repeat tx_def W
             exact outCell_ext
           · refine ⟨_, hp, ⟨rfl, ?_, rfl⟩, ?_, ?_, ?_, ?_⟩
             · rw [he.addr]; exact OKo_of (checkRewriteDestAddr_out t₀ dest₀ _) (by with_reducible assumption)
             · rw [he.myAddr, he.myAddrExact]
               exact OKo_of (checkReplaceSrcAddr_out t₀ src₀) (by with_reducible assumption)
             · rw [he.now]; exact SendKeep.at_ (by send_keep)
             · with_reducible assumption
             · with_reducible assumption))
  | int ihr₀ bounce₀ bounced₀ src₀ dest₀ value₀ ef₀ ff₀ efOk₀ ffOk₀ =>
    dsimp (config := { zeta := false }) only
    tx_vcg_named [fun ap : ActionPhase => ApKeep ap₀ (fun m => ∃ o : OutMsg, m = o.cell ∧ SentAs e mode₀ msg o) ap, fun t : Tx => SendKeep t₀ t,
      fun mode : Nat => ModeOf mode₀ mode, fun init : Slice => init = init₀ ∨ init = initInRef init₀,
      fun body : Slice => body = body₀ ∨ body = bodyInRef body₀, fun value : Currencies => value.grams = value₀.grams,
      fun req : Int => ReqOf e mode₀ value₀ req, fun req brutto : Int => req ≤ brutto,
      fun newMsg : Cell => ∃ o : OutMsg, newMsg = o.cell ∧ SentAs e mode₀ msg o] (first
        | send_close_
        | (apply Exists.intro
           apply And.intro
           · repeat tx_def W
             exact outCell_int
           · refine ⟨_, hp, ⟨rfl, rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
             · rw [he.addr]; exact OKo_of (checkRewriteDestAddr_out t₀ dest₀ _) (by with_reducible assumption)
             · exact ValueAs.of_req (by with_reducible assumption) (by with_reducible assumption)
                 (by with_reducible assumption) (And.left (by with_reducible assumption : ApKeep ap₀ _ _)) hb
             · rw [he.myAddr, he.myAddrExact]
               exact OKo_of (checkReplaceSrcAddr_out t₀ src₀) (by with_reducible assumption)
             · rw [he.now]; exact SendKeep.at_ (by send_keep)
             · with_reducible assumption
             · with_reducible assumption))

/-! ## What every action keeps -/

/-- `v` is no more than the balance less the grams of each of the actions `n, .., m - 1` that is a `RAWRESERVE` of the mode 0 or 2. -/
def Leaves (e : Env) (acts : Array (Option OutAction)) (m n v : Nat) : Prop :=
  ∀ j, n ≤ j → j < m → ∀ mode x, acts[j]! = some (.reserve mode x) → mode = 0 ∨ mode = 2 → v ≤ e.balance - x.grams

theorem Leaves.less {e : Env} {acts : Array (Option OutAction)} {m n v v' : Nat} (h : Leaves e acts m n v) (hv : v' ≤ v) :
    Leaves e acts m n v' := fun j h1 h2 mode x ha hm => Nat.le_trans hv (h j h1 h2 mode x ha hm)

/-- One more action run, which is no such reserve or has left so much less. -/
theorem Leaves.step {e : Env} {acts : Array (Option OutAction)} {m i v : Nat} (h : Leaves e acts m (i + 1) v)
    (hi : ∀ mode x, acts[i]! = some (.reserve mode x) → mode = 0 ∨ mode = 2 → v ≤ e.balance - x.grams) : Leaves e acts m i v := by
  intro j h1 h2 mode x ha hm
  rcases Nat.eq_or_lt_of_le h1 with rfl | h1
  · exact hi mode x ha hm
  · exact h j h1 h2 mode x ha hm

/-- The messages sent so far come from the actions `acts` (at most `m`), run in the environment `e` from the last one to the first, each with
no more than the reserves before it leave. -/
def FromActs (e : Env) (acts : Array (Option OutAction)) (m : Nat) (o : Array Cell) : Prop :=
  ∀ x ∈ o, ∃ i < m, ∃ mode msg, acts[i]! = some (.sendMsg mode msg) ∧
    ∃ o : OutMsg, x = o.cell ∧ SentAs e mode msg o ∧ Leaves e acts m (i + 1) o.value.grams

theorem FromActs.empty (e : Env) (acts : Array (Option OutAction)) (m : Nat) : FromActs e acts m #[] :=
  fun x hx => absurd hx (Array.not_mem_empty x)

/-- What the actions keep of the transaction `t` and the phase `ap`, the contract having run in `e`; run are the actions from `n` on. -/
structure APKeeps (e : Env) (acts : Array (Option OutAction)) (m n : Nat) (t : Tx) (ap : ActionPhase) : Prop where
  env : ActEnv e t
  out : t.outMsgs = #[]
  value : t.msgBalanceRemaining ≤ e.value
  balance : ap.remainingBalance ≤ e.balance
  leaves : Leaves e acts m n ap.remainingBalance
  sent : FromActs e acts m ap.outMsgs

theorem APKeeps.step {e : Env} {acts : Array (Option OutAction)} {m i : Nat} {t u : Tx} {ap ap' : ActionPhase}
    (h : APKeeps e acts m (i + 1) t ap) (hk : SendKeep t u) (hb : ap'.remainingBalance ≤ ap.remainingBalance)
    (hi : ∀ mode x, acts[i]! = some (.reserve mode x) → mode = 0 ∨ mode = 2 → ap'.remainingBalance ≤ e.balance - x.grams)
    (hs : FromActs e acts m ap'.outMsgs) : APKeeps e acts m i u ap' where
  env := ⟨by rw [hk.2.2.2.1]; exact h.env.addr, by rw [hk.2.2.2.2.1]; exact h.env.myAddr,
    by rw [hk.2.2.2.2.2]; exact h.env.myAddrExact, by rw [hk.2.1]; exact h.env.now⟩
  out := hk.1.trans h.out
  value := Nat.le_trans hk.2.2.1 h.value
  balance := Nat.le_trans hb h.balance
  leaves := (h.leaves.less hb).step hi
  sent := hs

/-- Fields of the phase the messages and the balance do not depend on. -/
theorem APKeeps.congr {e : Env} {acts : Array (Option OutAction)} {m n : Nat} {t : Tx} {ap ap' : ActionPhase}
    (h : APKeeps e acts m n t ap) (h1 : ap'.remainingBalance = ap.remainingBalance) (h2 : ap'.outMsgs = ap.outMsgs) :
    APKeeps e acts m n t ap' where
  env := h.env
  out := h.out
  value := h.value
  balance := h1 ▸ h.balance
  leaves := h1 ▸ h.leaves
  sent := h2 ▸ h.sent

/-- An action that is no such reserve and changes nothing of these. -/
theorem APKeeps.skip {e : Env} {acts : Array (Option OutAction)} {m i : Nat} {t : Tx} {ap ap' : ActionPhase} (h : APKeeps e acts m (i + 1) t ap)
    (h1 : ap'.remainingBalance = ap.remainingBalance) (h2 : ap'.outMsgs = ap.outMsgs) (hi : ∀ mode x, acts[i]! ≠ some (.reserve mode x)) :
    APKeeps e acts m i t ap' :=
  h.step (SendKeep.refl t) (Nat.le_of_eq h1) (fun _ _ ha => absurd ha (hi _ _)) (h2 ▸ h.sent)

/-- With less of the balance left, the message carries no more than that. -/
theorem SentAs.of_balance {e : Env} {b mode : Nat} {msg : Cell} {o : OutMsg} (h : SentAs { e with balance := b } mode msg o) (hb : b ≤ e.balance) :
    SentAs e mode msg o ∧ o.value.grams ≤ b := by
  obtain ⟨m, hp, hh, h1, h2, h3, h4⟩ := h
  have : HeaderAs e mode o m.info ∧ o.value.grams ≤ b := by
    cases hm : m.info <;> rw [hm] at hh
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hh
      exact ⟨⟨a1, a2, a3, a4, a5, Nat.le_trans a6 hb⟩, a6⟩
    · obtain ⟨a1, a2, a3⟩ := hh
      exact ⟨⟨a1, a2, a3⟩, by rw [a3]; exact Nat.zero_le _⟩
  exact ⟨⟨m, hp, this.1, h1, h2, h3, h4⟩, this.2⟩

theorem actionSendMsg_keeps (t : Tx) (ap : ActionPhase) (sl : SizeLimits) (mode : Nat) (msg : Cell) (redo : Nat) :
    OKe (fun r : Int × Tx × ActionPhase => ∀ e acts m i, APKeeps e acts m (i + 1) t ap → i < m →
      acts[i]! = some (.sendMsg mode msg) → APKeeps e acts m i r.2.1 r.2.2) (t.actionSendMsg ap sl mode msg redo) := by
  cases hr : t.actionSendMsg ap sl mode msg redo with
  | error _ => trivial
  | ok r =>
    intro e acts m i h hi ha
    obtain ⟨h1, h2, h3⟩ := OKe_of (actionSendMsg_out { e with balance := ap.remainingBalance } t ap sl mode msg redo
      ⟨h.env.addr, h.env.myAddr, h.env.myAddrExact, h.env.now⟩ h.value (Nat.le_refl _)) hr
    refine h.step h1 h2 (fun _ _ ha' => by rw [ha] at ha'; cases ha') fun x hx => ?_
    rcases h3 x hx with hx | ⟨o, ho, hs⟩
    · exact h.sent x hx
    · obtain ⟨hs, hv⟩ := hs.of_balance h.balance
      exact ⟨i, hi, mode, msg, ha, o, ho, hs, h.leaves.less hv⟩

theorem actionSetCode_keeps (t : Tx) (ap : ActionPhase) (code : Cell) :
    OKp (fun r : Int × ActionPhase => ∀ e acts m i, APKeeps e acts m (i + 1) t ap → acts[i]! = some (.setCode code) → APKeeps e acts m i t r.2)
      (t.actionSetCode ap code) := fun _ _ _ _ h ha => h.skip rfl rfl (fun _ _ h' => by rw [ha] at h'; cases h')

/-- The phase `ap'` has the messages of `ap` and at most its balance. -/
@[reducible] def ApLess (ap ap' : ActionPhase) : Prop :=
  ap'.remainingBalance ≤ ap.remainingBalance ∧ ap'.outMsgs = ap.outMsgs

theorem ApLess.trans {a b c : ActionPhase} (h : ApLess a b) (h1 : c.remainingBalance ≤ b.remainingBalance)
    (h2 : c.outMsgs = b.outMsgs) : ApLess a c := ⟨Nat.le_trans h1 h.1, h2.trans h.2⟩

/-- `ApLess` at a join point or a result. -/
syntax "ap_less" : tactic
macro_rules
  | `(tactic| ap_less) => `(tactic| first
      | with_reducible assumption
      | exact ⟨Nat.le_refl _, rfl⟩
      | (tx_def; ap_less)
      | exact ApLess.trans (by with_reducible assumption) (Nat.le_refl _) (by with_reducible rfl)
      | exact ApLess.trans (by with_reducible assumption) (by (repeat tx_def); (try dsimp only); omega)
          (by with_reducible rfl))

set_option maxHeartbeats 4000000 in
/-- `try_action_change_library` sends nothing. -/
theorem actionChangeLibrary_out (t₀ : Tx) (ap₀ : ActionPhase) (sl : SizeLimits) (mode : Nat)
    (lib : Sum BitString Cell) :
    OKp (fun r : Int × Tx × ActionPhase => SendKeep t₀ r.2.1 ∧ ApLess ap₀ r.2.2)
      (t₀.actionChangeLibrary ap₀ sl mode lib) := by
  unfold Tx.actionChangeLibrary
  tx_vcg_named [fun ap : ActionPhase => ApLess ap₀ ap] (first
    | ap_less
    | exact ⟨⟨rfl, rfl, Nat.le_refl _, rfl, rfl, rfl⟩, by ap_less⟩)

set_option maxHeartbeats 4000000 in
/-- `try_action_reserve_currency` sends nothing, and what is left is at most what was. -/
theorem actionReserve_out (t₀ : Tx) (ap₀ : ActionPhase) (mode : Nat) (value : Currencies) :
    OKe (fun r : Int × ActionPhase => ApLess ap₀ r.2) (t₀.actionReserve ap₀ mode value) := by
  unfold Tx.actionReserve
  tx_vcg_named [fun ap : ActionPhase => ApLess ap₀ ap, fun newc : Nat => newc ≤ ap₀.remainingBalance] (first
    | ap_less
    | (refine ⟨by with_reducible assumption, ?_⟩; dsimp only; exact And.right (by with_reducible assumption))
    | ((repeat tx_def Nat); have h := (by with_reducible assumption : ApLess ap₀ _).1; omega))

theorem actionChangeLibrary_keeps (t : Tx) (ap : ActionPhase) (sl : SizeLimits) (mode : Nat) (lib : Sum BitString Cell) :
    OKp (fun r : Int × Tx × ActionPhase => ∀ e acts m i, APKeeps e acts m (i + 1) t ap → acts[i]! = some (.changeLibrary mode lib) →
      APKeeps e acts m i r.2.1 r.2.2) (t.actionChangeLibrary ap sl mode lib) := by
  intro e acts m i h ha
  obtain ⟨h1, h2, h3⟩ := actionChangeLibrary_out t ap sl mode lib
  exact h.step h1 h2 (fun _ _ ha' => by rw [ha] at ha'; cases ha') (h3 ▸ h.sent)

theorem actionReserve_keeps (t : Tx) (ap : ActionPhase) (mode : Nat) (value : Currencies) :
    OKe (fun r : Int × ActionPhase => ∀ e acts m i, APKeeps e acts m (i + 1) t ap → acts[i]! = some (.reserve mode value) → r.1 = 0 →
      APKeeps e acts m i t r.2) (t.actionReserve ap mode value) := by
  cases hr : t.actionReserve ap mode value with
  | error _ => trivial
  | ok r =>
    intro e acts m i h ha h0
    obtain ⟨h2, h3⟩ := OKe_of (actionReserve_out t ap mode value) hr
    refine h.step (SendKeep.refl t) h2 (fun mode' x ha' hm => ?_) (h3 ▸ h.sent)
    rw [ha] at ha'
    cases ha'
    have := OKe_of (actionReserve_leaves t ap mode value hm) hr h0
    have := h.balance
    omega

end TvmLean.Tx
