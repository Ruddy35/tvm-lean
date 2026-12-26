import TvmLean.Proofs.Engine.Money

/-!
# The engine: a message sent, in words

`messageJson`: to whom a message goes, how much is written in it, with which operation, from the pieces it is built of. For the page of `contract-check --standard`
only: nothing that is proved rests on it.
-/

namespace TvmLean.Engine

open Lean Meta Tx Check

/-- The pieces of a message, those of known bits as their bits. -/
inductive Piece | known (b : Array Bool) | other (x : Expr)

/-- The value of closed bits: of a number written out at once, by the compiler where it has code for all of it, else by the kernel's evaluator, which takes
long for many of them. -/
def bitsValue? (x : Expr) : MetaM (Option (Array Bool)) := do
  if x.hasFVar || heavy x then return none
  if let (``natToBits, #[n, k]) := x.getAppFnArgs then
    if let (.lit (.natVal n), .lit (.natVal k)) := (← kwhnf n, ← kwhnf k) then return some (natToBits n k)
  let x' := mkApp2 (mkConst ``Option.some [0]) (mkConst ``BitString) x
  if let some b ← (try Check.timed "words: compiled" (Exec.evalKeyBits x') catch _ => return none) then return some b
  let .lit (.natVal n) ← Check.timed "words: size by the kernel" (kwhnf (← mkAppM ``Array.size #[x])) | return none
  let .lit (.natVal v) ← Check.timed "words: bits by the kernel" (kwhnf (mkApp (mkConst ``bitsToNat) x)) | return none
  return some (natToBits v n)

/-- `a ++ (b ++ ..)` taken apart. -/
def piecesOf (T : Expr) : (fuel : Nat := 1000) → MetaM (List Piece)
  | 0 => return []
  | fuel + 1 => do
    let one (x : Expr) : MetaM Piece := do
      return match ← bitsValue? x with | some b => .known b | none => .other x
    match T.getAppFnArgs with
    | (``HAppend.hAppend, #[_, _, _, _, x, T]) =>
      let l ← piecesOf T fuel
      match ← one x, l with
      | .known a, .known b :: l => return .known (a ++ b) :: l
      | p, l => return p :: l
    | _ => return [← one T]

/-- The first `n` bits, if they are known, and the rest. -/
def takeKnown (n : Nat) : List Piece → Option (Array Bool × List Piece)
  | .known a :: l => if n ≤ a.size then some (a.extract 0 n, if n == a.size then l else .known (a.extract n a.size) :: l) else none
  | l => if n == 0 then some (#[], l) else none

/-- The last reference put in a builder. -/
def lastRef? (b : Expr) : (fuel : Nat := 1000) → Option Expr
  | 0 => none
  | fuel + 1 => match b.getAppFnArgs with
    | (``Builder.storeBits, #[b, _]) => lastRef? b fuel
    | (``Builder.mk, #[_, rs]) => match rs.getAppFnArgs with
      | (``Array.push, #[_, _, c]) => some c
      | (``Builder.refs, #[b]) => lastRef? b fuel
      | _ => none
    | _ => none

def builderOf? (c : Expr) : Option Expr := match c.getAppFnArgs with
  | (``Builder.finalize, #[b]) => some b
  | _ => none

def cellPieces (c : Expr) : MetaM (List Piece) := do
  let some b := builderOf? c | return []
  let empty ← mkAppOptM ``List.toArray #[mkConst ``Bool, ← mkAppOptM ``List.nil #[mkConst ``Bool]]
  let some (T, _) ← Check.timed "words: pieces" <| pieces c b empty (mkApp3 (mkConst ``pieces_start) c b (← mkEqRefl c)) 1000 | return []
  piecesOf T

/-- Whose the address `x` (its bits) is: the sender's, one of the data, one of the message's body, one put together of a hash, else not known. -/
def addressJson (A : About) (body x : Expr) : MetaM Json := do
  if let some (s, _) ← written? A.header? x then
    if let (``Slice.mk, #[d, p, _]) := s.getAppFnArgs then
      if (A.header?.any fun (m, _) => m == d) && p.nat? == some 4 then return "sender"
  let bits := match x.getAppFnArgs with
    | (``Cell.bits, #[c]) => match c.getAppFnArgs with | (``Slice.toCellRemaining, #[t]) => mkApp2 (mkConst ``Slice.readBits) t (toExpr 0) | _ => x
    | _ => x
  if let some (.data d pl _) ← sideOf A bits then
    if let some (path, _) ← leadsTo A.old d then
      if let some p := placeOf pl then return Json.mkObj [("path", toJson path.toList), ("place", placeJson p)]
  if (x.find? (·.isAppOf ``cellHash)).isSome then return "computed"
  if (x.find? (· == body)).isSome then return "body"
  if (x.find? (· == A.old)).isSome then return "data"
  return "read"

/-- See the module docstring. -/
def messageJson (A : About) (body mode msg : Expr) : MetaM Json := do
  let mode? := match ← kwhnf mode with | .lit (.natVal m) => some m | v => v.nat?
  if msg.isFVar && mode.isFVar then return Json.mkObj [("to", "list")]
  let start := match mode? with | some m => [("mode", toJson m)] | none => []
  let rec go : MetaM (List (String × Json)) := do
    if (builderOf? msg).isNone then return [("to", "given")]
    let some (flags, l) := takeKnown 6 (← cellPieces msg) | return []
    if flags[0]! then return [("to", "outside")]
    let (to, l) ← match l with
      | .other x :: l => pure (← addressJson A body x, l)
      | l => do
        -- an address written part by part: `addr_none$00`, or `addr_std$10`, no anycast, the workchain, the account
        let some (tag, l') := takeKnown 2 l | return []
        if tag == #[false, false] then pure (Json.str "none", l') else
        let some (_, l') := takeKnown 9 l' | return [("to", "computed")]
        match l' with
        | .other x :: l => pure (← addressJson A body x, l)
        | l => match takeKnown 256 l with
          | some (_, l) => pure (Json.str "constant", l)
          | none => return [("to", "computed")]
    -- the amount: its length and its bytes
    let (amount, l) ← match l with
      | .known a :: _ => do
        let some (len, l) := takeKnown 4 l | pure (Json.str "?", l)
        let some (v, l) := takeKnown (8 * bitsToNat len) l | pure (Json.str "?", l)
        discard <| pure a
        pure (toJson (bitsToNat v), l)
      | .other _ :: .other _ :: l => pure (Json.str "?", l)
      | l => return [("to", to), ("amount", "?"), ("left", toJson l.length)]
    let out := [("to", to), ("amount", amount)]
    -- the extra currencies, the fees, the times; the `StateInit`; the body
    let some (head, l) := takeKnown 106 l | return out
    let deploys := head[105]!
    let some (inRef, l) := (if deploys then do
        let (r, l) ← takeKnown 1 l
        if !r[0]! then none
        let (b, l) ← takeKnown 1 l
        return (b[0]!, l)
      else (takeKnown 1 l).map fun (b, l) => (b[0]!, l)) | return out ++ [("deploys", toJson deploys)]
    let l ← if inRef then match (builderOf? msg).bind (lastRef? ·) with
        | some c => cellPieces c
        | none => pure []
      else pure l
    let op := match takeKnown 32 l with
      | some (o, _) => [("op", toJson (bitsToNat o))]
      | none => if l.isEmpty && !inRef then [("op", Json.null)] else []
    return out ++ [("deploys", toJson deploys)] ++ op
  return Json.mkObj (start ++ (← try go catch _ => pure []))

end TvmLean.Engine
