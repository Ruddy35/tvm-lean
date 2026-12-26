import TvmLean.Proofs.Tx.Carries
import TvmLean.Proofs.Tx.Standard

/-!
# The books of a contract: what is said of them

The bytecode says who may do what, not which number is whose money. A person or an agent says that: where in the data an asset is counted, which
messages say that so much of it came and whose word that is, which messages of the contract order so much of it to be paid (`Account`). The
statements about it are these, rules on one transaction (`e` its environment, `old` and `new` the data, `acts` the action list committed):

* `Kept`, **the books are not overstated**: what the data count after, with all that the messages sent order to pay, is no more than what they counted
  before with what came;
* `Owed`, **debts are not forgotten**: what the data owe before, with all that is promised by the messages sent, is no more than what they owe after with
  what was given back;
* `Share`, **a share never gets cheaper**: the product of the reserves over the supply to the same power does not fall;
* `Fair`, **who pays in is not cheated**: he gets a share at least, and no less than the exact number less one.

`Kept`, `Owed` and `Share` are one statement in three parts: each alone lets a mistake through (with a new supply of zero `Share` says nothing; `Owed`
does). What came counts only from those named (`who`), else it is nothing: a contract that does not look at who wrote fails `Kept`. What a message
sent orders is known only for the operations named (`Orders`): **a message of any other operation fails the statement**, it does not count as nothing.
-/

namespace TvmLean.Books

open TvmLean.Tx

/-- The number at the place `s` of the slice `b`, counted from its first bit: an amount for `.coins`, else the number its bits are. -/
def num (s : Place) (b : Slice) : Nat :=
  let p := endOf b.cell s.after b.bitPos
  match s.part with
  | .coins => bitsToNat (b.cell.bits.extract (p + 4) (p + 4 + bitsToNat (b.cell.bits.extract p (p + 4)) * 8))
  | k => bitsToNat (b.cell.bits.extract p (p + k.size b.cell p))

/-- The operation of a body: the number of its first 32 bits. -/
def opOf (b : Slice) : Nat := bitsToNat (b.cell.bits.extract b.bitPos (b.bitPos + 32))

/-- A message that names an amount: its operation, where in the body the amount is (the first bit of the body is the first of the operation), and, if
the amount is meant only so, a number of the body with the value it has then. -/
structure Says where
  op : Nat
  num : Place
  only : Option (Place × Nat) := none

/-- The body `b` is of this message. -/
def Says.Is (w : Says) (b : Slice) : Prop := opOf b = w.op ∧ ∀ q ∈ w.only, Books.num q.1 b = q.2

instance (w : Says) (b : Slice) : Decidable (w.Is b) := by unfold Says.Is; exact inferInstance

/-- What the body `b` says: the sum of the amounts of those of `l` it is. -/
def said : List Says → Slice → Nat
  | [], _ => 0
  | w :: l, b => (if w.Is b then Books.num w.num b else 0) + said l b

/-- The messages of the contract that order something: which amounts they name, and the operations known to order nothing. -/
structure Orders where
  says : List Says
  silent : List Nat := []

def Orders.ops (d : Orders) : List Nat := d.says.map (·.op) ++ d.silent

/-- The body of a message sent, in it or in a reference. -/
def content (o : OutMsg) : Slice :=
  if o.body.readBits 1 = #[true] then Slice.ofCell o.body.cell.refs[o.body.refPos]! else o.body.advanceBits 1

/-- The message `o` orders so much: nothing if it goes out of the network; else its operation is one of those named, and `x` is what its body says. -/
def Orders.Of (d : Orders) (o : OutMsg) (x : Nat) : Prop :=
  if o.external then x = 0 else opOf (content o) ∈ d.ops ∧ x = said d.says (content o)

/-- **All the messages the action list sends order so much together**, each of them known. What an action that is none orders is not asked: with it the
action phase fails, nothing is sent and the data stay as they were, or (the mode has the flag 2) it is skipped. That a message can be sent is not
said here. -/
inductive Ordered (d : Orders) (e : Env) : Cell → Nat → Prop
  | nothing {c : Cell} (h : NoSend c) : Ordered d e c 0
  | send {c prev msg : Cell} {mode x y : Nat} (hp : parseOutAction c = some (.sendMsg mode msg)) (hr : c.refs[0]! = prev)
      (hy : ∀ o, SentAs e mode msg o → d.Of o y) (h : Ordered d e prev x) : Ordered d e c (y + x)
  | invalid {c prev : Cell} {x y : Nat} (hc : ¬Terminal c) (hp : parseOutAction c = none) (hr : c.refs[0]! = prev) (h : Ordered d e prev x) :
      Ordered d e c (y + x)
  | other {c prev : Cell} {a : OutAction} {x : Nat} (hp : parseOutAction c = some a) (ha : ∀ mode msg, a ≠ .sendMsg mode msg) (hr : c.refs[0]! = prev)
      (h : Ordered d e prev x) : Ordered d e c x

/-- An asset the contract counts, or a debt it owes. -/
structure Account where
  /-- where in the data it is counted: the sum of these numbers -/
  held : List Place
  /-- whose word it is that so much came (or, of a debt, was given back) -/
  who : List Who
  comes : List Says
  /-- the messages that order to pay it (or promise it) -/
  goes : Orders

/-- The sum of these numbers of the data. -/
def total : List Place → Cell → Nat
  | [], _ => 0
  | s :: l, c => num s (Slice.ofCell c) + total l c

open Classical in
/-- What came by the message of `e`: what its body says, if one of those named wrote it. -/
noncomputable def came (a : Account) (e : Env) (old : Cell) : Nat :=
  if e.kind = .internal ∧ Authorised a.who e old then said a.comes e.body else 0

/-- **The books are not overstated.** -/
def Kept (a : Account) (e : Env) (old new acts : Cell) : Prop :=
  ∃ x, Ordered a.goes e acts x ∧ total a.held new + x ≤ total a.held old + came a e old

/-- **Debts are not forgotten.** -/
def Owed (a : Account) (e : Env) (old new acts : Cell) : Prop :=
  ∃ x, Ordered a.goes e acts x ∧ total a.held old + x ≤ total a.held new + came a e old

/-- The product of the sums `l`. -/
def product : List (List Place) → Cell → Nat
  | [], _ => 1
  | a :: l, c => total a c * product l c

def power (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => n * power n k

/-- **A share never gets cheaper**, if there are shares: of the reserves `rs` and the supply `s`, `Π r / s ^ n` does not fall; but by a message of one of
`but`. -/
def Share (rs : List (List Place)) (s : List Place) (but : List Who) (e : Env) (old new _acts : Cell) : Prop :=
  (0 < total s old → product rs old * power (total s new) rs.length ≤ product rs new * power (total s old) rs.length) ∨ Authorised but e old

/-- `x` is no less than the exact share less one, for one of the assets paid in: `a / r` of the supply `s`. -/
def Exact (x s : Nat) (e : Env) (old : Cell) : List (List Place × List Says) → Prop
  | [] => False
  | (r, w) :: l => said w e.body * s < (x + 1) * total r old ∨ Exact x s e old l

/-- **Who pays in is not cheated**: a message with the operation `op` that takes effect (not one that came back) gives at least one share (`mints`), and if there were shares, no less
than the exact number less one. -/
def Fair (op : Nat) (paid : List (List Place × List Says)) (s : List Place) (mints : Orders) (e : Env) (old _new acts : Cell) : Prop :=
  e.kind = .internal ∧ e.bounced = false → opOf e.body = op → ∃ x, Ordered mints e acts x ∧ 0 < x ∧ (0 < total s old → Exact x (total s old) e old paid)

/-! ## What follows of the three -/

/-- **What is put in and taken out at once gives no more than was put in**: if a share did not get cheaper by any number of transactions, and the supply is
again what it was, the reserves (their product) are no less. -/
theorem same_supply {v s v' s' : Nat} {n : Nat} (hs : 0 < s) (h : v * power s' n ≤ v' * power s n) (hsame : s' = s) : v ≤ v' := by
  subst hsame
  have : 0 < power s' n := by clear h; induction n with | zero => exact Nat.one_pos | succ n ih => exact Nat.mul_pos hs ih
  exact Nat.le_of_mul_le_mul_right h this

/-- `Share` one transaction after another. -/
theorem share_trans {v s v₁ s₁ v₂ s₂ n : Nat} (hs : 0 < power s₁ n) (h1 : v * power s₁ n ≤ v₁ * power s n) (h2 : v₁ * power s₂ n ≤ v₂ * power s₁ n) :
    v * power s₂ n ≤ v₂ * power s n := by
  refine Nat.le_of_mul_le_mul_right ?_ hs
  calc v * power s₂ n * power s₁ n = (v * power s₁ n) * power s₂ n := by rw [Nat.mul_right_comm]
    _ ≤ (v₁ * power s n) * power s₂ n := Nat.mul_le_mul_right _ h1
    _ = (v₁ * power s₂ n) * power s n := by rw [Nat.mul_right_comm]
    _ ≤ (v₂ * power s₁ n) * power s n := Nat.mul_le_mul_right _ h2
    _ = v₂ * power s n * power s₁ n := by rw [Nat.mul_right_comm]

/-- A list of actions orders one amount only: `Ordered` is a sum, not a choice, if each of its messages can be sent. -/
theorem Orders.Of.unique {d : Orders} {o : OutMsg} {x y : Nat} (hx : d.Of o x) (hy : d.Of o y) : x = y := by
  unfold Orders.Of at hx hy
  split at hx
  · rename_i h; rw [if_pos h] at hy; rw [hx, hy]
  · rename_i h; rw [if_neg h] at hy; rw [hx.2, hy.2]

/-- **Every message the contract sends is known**, and orders no more than the sum. -/
theorem Ordered.known {d : Orders} {e : Env} {c : Cell} {x : Nat} (h : Ordered d e c x) {o : OutMsg} (ho : Sent e c o) : ∃ y ≤ x, d.Of o y := by
  induction h with
  | nothing h =>
    obtain ⟨mode, msg, prev, ⟨i, hi, hp, _⟩, _⟩ := ho
    exact absurd ⟨hi, mode, msg, hp⟩ (h i)
  | send hp hr hy _ ih =>
    obtain ⟨mode', msg', before, hs, ho, hw⟩ := ho
    rcases hs.cases hr with h | h
    · rw [hp] at h
      obtain ⟨h, _⟩ := h
      cases h
      exact ⟨_, Nat.le_add_right _ _, hy o ho⟩
    · obtain ⟨y, h1, h2⟩ := ih ⟨mode', msg', before, h, ho, hw⟩
      exact ⟨y, Nat.le_trans h1 (Nat.le_add_left _ _), h2⟩
  | invalid hc hp hr _ ih =>
    obtain ⟨mode', msg', before, hs, ho, hw⟩ := ho
    rcases hs.cases hr with h | h
    · rw [hp] at h; cases h.1
    · obtain ⟨y, h1, h2⟩ := ih ⟨mode', msg', before, h, ho, hw⟩
      exact ⟨y, Nat.le_trans h1 (Nat.le_add_left _ _), h2⟩
  | other hp ha hr _ ih =>
    obtain ⟨mode', msg', before, hs, ho, hw⟩ := ho
    rcases hs.cases hr with h | h
    · rw [hp] at h; cases h.1; exact absurd rfl (ha _ _)
    · exact ih ⟨mode', msg', before, h, ho, hw⟩

end TvmLean.Books
