import TvmLean.Proofs.Engine.Money

/-!
# The engine: a message sent, in words

`messageJson`: to whom a message goes, how much is written in it, with which operation, from the pieces it is built of, and where what follows the operation
comes from; `dataJson`: the new data a contract writes, the same way. For the page of `contract-check --standard`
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
    | (``storeB, #[b, b']) => lastRef? b' fuel <|> if (b'.find? fun x => x.isAppOf ``Array.push || x.isAppOf ``storeSlice || x.isAppOf ``storeMaybe).isNone then lastRef? b fuel else none
    | (``storeMaybe, #[b, c]) => match c.getAppFnArgs with
      | (``Option.some, #[_, c]) => some c
      | (``Option.none, _) => lastRef? b fuel
      | _ => none
    | (``Builder.mk, #[_, rs]) => match rs.getAppFnArgs with
      | (``Array.push, #[_, _, c]) => some c
      | (``Builder.refs, #[b]) => lastRef? b fuel
      | _ => none
    | _ => none

def builderOf? (c : Expr) : Option Expr := match c.getAppFnArgs with
  | (``Builder.finalize, #[b]) => some b
  | _ => none

/-- The bits of a builder one after another, from the last to the first, with nothing proved of them (`pieces` proves it, and does not go past a `storeMaybe` or a `storeB`). -/
def rawPieces (b : Expr) (acc : List Expr) : (fuel : Nat := 1000) → MetaM (Option (List Expr))
  | 0 => return none
  | fuel + 1 => match b.getAppFnArgs with
    | (``Builder.empty, _) => return some acc
    | (``Builder.storeBits, #[b, x]) => rawPieces b (x :: acc) fuel
    | (``storeSlice, #[b, s]) => rawPieces b (mkApp (mkConst ``Cell.bits) (mkApp (mkConst ``Slice.toCellRemaining) s) :: acc) fuel
    | (``storeMaybe, #[b, c]) => do
      let bit? := if c.isAppOf ``Option.none then some false else if c.isAppOf ``Option.some then some true else none
      let x ← match bit? with
        | some v => mkListLit (mkConst ``Bool) [toExpr v]
        | none => pure c
      rawPieces b ((if bit?.isSome then mkApp2 (mkConst ``List.toArray [0]) (mkConst ``Bool) x else x) :: acc) fuel
    | (``storeB, #[b, b']) => do
      let some acc ← rawPieces b' acc fuel | return none
      rawPieces b acc fuel
    | (``Builder.mk, #[bs, _]) => match bs.getAppFnArgs with | (``Builder.bits, #[b]) => rawPieces b acc fuel | _ => return none
    | _ => return none

def cellPieces (c : Expr) : MetaM (List Piece) := do
  let some b := builderOf? c | return []
  let empty ← mkAppOptM ``List.toArray #[mkConst ``Bool, ← mkAppOptM ``List.nil #[mkConst ``Bool]]
  if let some (T, _) ← Check.timed "words: pieces" <| pieces c b empty (mkApp3 (mkConst ``pieces_start) c b (← mkEqRefl c)) 1000 then return ← piecesOf T
  let some l ← rawPieces b [] | return []
  let l ← l.mapM piecesOf
  return l.flatten.foldr (fun p l => match p, l with | .known a, .known b :: l => .known (a ++ b) :: l | p, l => p :: l) []

/-- So many bits cut out of a slice and put down whole: the slice, and how many. -/
def cutOut? (x : Expr) : Option (Expr × Expr) := do
  let (``Cell.bits, #[c]) := x.getAppFnArgs | none
  let (``Slice.toCellRemaining, #[t]) := c.getAppFnArgs | none
  let (``Slice.mk, #[c, _, _]) := t.getAppFnArgs | none
  let (``Cell.mkOrdinary, #[b, _]) := c.getAppFnArgs | none
  let (``Slice.readBits, #[s, n]) := b.getAppFnArgs | none
  return (s, n)

/-- Whose the address `x` (its bits) is: the sender's, one of the data, one of the message's body, one put together of a hash, else not known. -/
def addressJson (A : About) (body x : Expr) : MetaM Json := do
  if let some (s, _) ← written? A.header? x then
    if let (``Slice.mk, #[d, p, _]) := s.getAppFnArgs then
      if (A.header?.any fun (m, _) => m == d) && p.nat? == some 4 then return "sender"
  if let some (s, n) := cutOut? x then if let (``Slice.mk, #[d, p, _]) := s.getAppFnArgs then
    if let some (path, _) ← leadsTo A.old d then if let some f ← atPos d p 1000 then
      return Json.mkObj [("path", toJson path.toList), ("place", placeJson ⟨f.parts.toList, .bits (n.nat?.getD 0)⟩)]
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

/-- The place of the data a number comes from as it is (`bitsToNat` of bits cut out of a cell, through the turns between numbers of both kinds). -/
def numPlace? (A : About) (a : Expr) : (fuel : Nat := 8) → MetaM (Option Json)
  | 0 => return none
  | fuel + 1 => do
    match a.getAppFnArgs with
    | (``Int.toNat, #[a]) | (``Int.ofNat, #[a]) | (``Nat.cast, #[_, _, a]) => numPlace? A a fuel
    | (``bitsToNat, #[b]) =>
      let (``Slice.readBits, #[s, n]) := b.getAppFnArgs | return none
      let (``Slice.mk, #[d, p, _]) := s.getAppFnArgs | return none
      let some (path, _) ← leadsTo A.old d | return none
      let some f ← atPos d p 1000 | return none
      return Json.mkObj [("path", toJson path.toList), ("place", placeJson ⟨f.parts.toList, .bits (n.nat?.getD 0)⟩)]
    | _ => return none

/-- Where a piece of a cell the contract writes comes from: a place of the data, the sender, the body of the message, else worked out. -/
def originJson (A : About) (body x : Expr) : MetaM Json := do
  if let (``natToBits, #[a, _]) := x.getAppFnArgs then if let some j ← numPlace? A a then return j
  let has (y : Expr) : Bool := (x.find? (· == y)).isSome
  match ← addressJson A body x with
  | .str "body" => return if has A.old then "computed" else "body"
  | .str "read" =>
    let (``Slice.mk, #[c, _, _]) := body.getAppFnArgs | return "read"
    return if has c && !has A.old then "body" else "read"
  | j => return j

/-- A piece of a cell the contract writes: known bits as they are, else how many (if that is known), whether they are an address, and where they come from. -/
def pieceJson (A : About) (body : Expr) : Piece → MetaM Json
  | .known b => return Json.str (b.foldl (fun s x => s.push (if x then '1' else '0')) "")
  | .other x => do
    let n := match x.getAppFnArgs with | (``natToBits, #[_, k]) => k.nat? | _ => (cutOut? x).bind (·.2.nat?)
    let addr := match x.getAppFnArgs with
      | (``Cell.bits, #[c]) => match c.getAppFnArgs with | (``Slice.toCellRemaining, #[t]) => (cut? (mkApp2 (mkConst ``Slice.readBits) t (toExpr 0))).isSome | _ => false
      | _ => false
    return Json.mkObj [("n", toJson n), ("addr", toJson addr), ("of", ← originJson A body x)]

/-- The new data a contract writes, piece by piece. -/
def dataJson (A : About) (body new : Expr) : MetaM Json := do
  try return Json.arr (← (← cellPieces new).mapM (pieceJson A body)).toArray catch _ => return .null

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
    let op ← match takeKnown 32 l with
      | some (o, l) => pure [("op", toJson (bitsToNat o)), ("fields", Json.arr (← (l.take 24).mapM (pieceJson A body)).toArray)]
      | none => match l with
        | [] => pure (if inRef then [] else [("op", Json.null)])
        | p :: _ => pure [("first", ← pieceJson A body p)]
    return out ++ [("deploys", toJson deploys)] ++ op
  return Json.mkObj (start ++ (← try go catch _ => pure []))

end TvmLean.Engine
