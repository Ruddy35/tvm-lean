import TvmLean.Proofs.Books.Decide
import TvmLean.Proofs.Check.MapCheck

/-!
# A concrete run that breaks a statement of the books

`search`: the model runs the contract on data and messages made of small numbers (their shape is what the description names: the parts before the places
of the data and of the messages), and each run that commits is asked of the statements (`keptOk`, ..., TvmLean/Proofs/Books/Decide.lean: `false` means that
the statement is false of it). The smallest one found is shown. **A run found is a fault of the contract or of the description; none found says nothing.** It is the
compute phase of a transaction (`Conc.Case.run`), from data that a statement for any data speaks of: whether the account can come to such data is not asked.
-/

namespace TvmLean.Books.Runs

open TvmLean.Tx TvmLean.Check.Conc

inductive Stmt where
  | kept (a : Account)
  | owed (a : Account)
  | share (rs : List (List Place)) (s : List Place) (but : List Who)
  | fair (op : Nat) (paid : List (List Place × List Says)) (s : List Place) (mints : Orders)

def Stmt.ok (t : Stmt) (e : Env) (old new acts : Cell) : Bool := match t with
  | .kept a => keptOk a e old new acts
  | .owed a => owedOk a e old new acts
  | .share rs s but => shareOk rs s but e old new acts
  | .fair op paid s mints => fairOk op paid s mints e old new acts

/-- The places of the data it speaks of, the messages that come, the senders. -/
def Stmt.places : Stmt → List Place
  | .kept a | .owed a => a.held ++ a.who.filterMap fun | .sender s => some s | _ => none
  | .share rs s but => rs.flatten ++ s ++ but.filterMap fun | .sender s => some s | _ => none
  | .fair _ paid s _ => paid.flatMap (·.1) ++ s
def Stmt.says : Stmt → List Says
  | .kept a | .owed a => a.comes
  | .share .. => []
  | .fair _ paid _ _ => paid.flatMap (·.2)
def Stmt.orders : Stmt → List Orders
  | .kept a | .owed a => [a.goes]
  | .share .. => []
  | .fair _ _ _ m => [m]

def bitsBefore (l : List Part) : Nat := l.foldl (fun n k => n + match k with | .bits k => k | .coins => 4 | _ => 267) 0

/-- The parts up to the last of these places. -/
def shape (l : List Place) : List Part :=
  match l.foldl (fun (m : Option Place) s => match m with | some t => if bitsBefore t.after < bitsBefore s.after then some s else m | none => some s) none with
  | some s => s.after ++ [s.part]
  | none => []

def coinsBits (n : Nat) : BitString := let k := (natLenBits n + 7) / 8; bitsOf k 4 ++ bitsOf n (8 * k)

/-- A number: small ones first. -/
def number : Gen Nat := do
  match ← next 5 with
  | 0 => next 3
  | 1 => next 12
  | 2 => next 200
  | 3 => next 5000
  | _ => return (← next 9) * 1000

def partBits (addrs : Array BitString) : Part → Gen BitString
  | .bits n => if n == 267 then do if addrs.isEmpty || (← next 4) == 0 then randAddr else pick addrs
    else if n ≤ 8 then randBits n else do return bitsOf (← number) n
  | .coins => coinsBits <$> number
  | _ => if addrs.isEmpty then randAddr else pick addrs

def filled (addrs : Array BitString) (l : List Part) : Gen BitString := do
  let mut b := #[]
  for k in l do b := b ++ (← partBits addrs k)
  return b

/-- One run as people read it. -/
structure Shown where
  size : Nat
  text : String

/-- See the module docstring: the seed, and how many runs to try. -/
def search (code : Cell) (stmts : List (String × Stmt)) (seed runs : Nat) : List (String × Option String) × Nat := Id.run do
  let data := shape (stmts.flatMap (·.2.places))
  let says := stmts.flatMap (·.2.says)
  let ops := (says.map (·.op)).eraseDups.toArray
  let mut s := seed
  let mut found : List (String × Shown) := []
  let mut committed := 0
  -- what followed the parts named in a message of this operation that took effect
  let mut known : List (Nat × Nat) := []
  for _ in [0:runs] do
    let case? : Gen (Option (Case × Nat × Nat)) := do
      let repeat' := (← next 8) != 0
      let own ← randAddr
      let old := Cell.mkOrdinary (← filled #[own] data)
      let op ← if ops.isEmpty then next (2 ^ 32) else pick ops
      let named := shape ((says.filter (·.op == op)).flatMap fun w => w.num :: (w.only.map (·.1)).toList)
      -- (without the operation)
      let body ← filled #[own] (match named with | .bits n :: l => if n > 32 then .bits (n - 32) :: l else l | l => l)
      -- what follows the parts named is not known: amounts of zero, addresses
      let guess ← next 4
      let zeros := match known.lookup op with | some z => if repeat' then z else guess | none => guess
      let to ← randAddr
      let tail : BitString := match zeros with
        | 0 => #[]
        | 1 => to
        | 2 => coinsBits 0 ++ to
        | _ => coinsBits 0 ++ coinsBits 0 ++ to
      let bodyC := Cell.mkOrdinary (bitsOf op 32 ++ body ++ tail)
      let src ← if (← next 8) == 0 then randAddr else pure own
      let me ← randAddr
      let val ← number
      let head : BitString := #[false, true, true, false] ++ src ++ me ++ coinsBits (1000000000 + val) ++ #[false] ++ bitsOf 0 8 ++ bitsOf 1000000 64 ++ bitsOf 1700000000 32 ++ #[false]
      let msg := Cell.mkOrdinary (head ++ #[true]) #[bodyC]
      return (caseOf code msg old me (1000000000 + val) (2000000000 + val) 1700000000 13).map (·, op, zeros)
    let (c?, s') := case?.run s
    s := s'
    let some (c, op, zeros) := c? | continue
    let (_, st) := c.run code
    unless st.cstate.committed do continue
    committed := committed + 1
    known := (op, zeros) :: known.filter (·.1 != op)
    let new := st.cstate.c4
    let acts := st.cstate.c5
    for (name, t) in stmts do
      if t.ok c.env c.data new acts then continue
      let nums (d : Cell) (l : List Place) : List Nat := l.map fun p => num p (Slice.ofCell d)
      let ps := (stmts.flatMap fun (_, t) => match t with
        | .kept a | .owed a => a.held | .share rs s _ => rs.flatten ++ s | .fair _ paid s _ => paid.flatMap (·.1) ++ s).eraseDups
      let brought := ((says.filter (·.op == op)).map fun w => num w.num c.env.body).foldl (· + ·) 0
      -- (a message that brings nothing is the last to be shown: that nothing gives nothing convinces nobody)
      let sum := (nums c.data ps ++ nums new ps).foldl (· + ·) 0 + brought + if brought == 0 then 10 ^ 12 else 0
      if let some x := found.lookup name then if x.size ≤ sum then continue
      let hex (n : Nat) : String := "0x" ++ String.mk (Nat.toDigits 16 n)
      let came := ((says.filter (·.op == op)).map fun w => (num w.num c.env.body, (w.only.map fun (p, v) => (num p c.env.body, v)))).eraseDups
      let out := (stmts.flatMap fun (n, t) => t.orders.map fun d => (n, orderedOf d c.env most acts))
      let text := s!"the numbers of the data named, before: {nums c.data ps}, after: {nums new ps}\n  the message: operation {hex op}, from an address of the data: {(addrsIn c.data.bits).contains c.env.sender}, \
        its amounts (and conditions: is, should be): {came}\n  ordered by what it sends: {out.map fun (n, x) => (n, x.map fun (y : Nat × Bool) => y.1)}"
      found := (name, ⟨sum, text⟩) :: found.filter (·.1 != name)
  return (stmts.map fun (n, _) => (n, (found.lookup n).map fun x => x.text), committed)

end TvmLean.Books.Runs
