import TvmLean.Proofs.Engine.RulesMsg
import TvmLean.Proofs.Engine.Contexts
import TvmLean.Proofs.Engine.Drive
import TvmLean.Proofs.Engine.Words
import TvmLean.Proofs.Engine.Counter

/-!
# The engine: what of the body of the message a state speaks of

`bodyReads`: the parts of the body of the message that occur in a state of the search or in what is known on the way to it, each by the references that lead to its cell and the bits before
it. For the log of the run that looks for the lists of `contract-check --standard`: a signature that covers a part of the message says nothing of the rest, and whoever has a signed message
can write something else there. So the page has to know whether the contract reads the rest. **Whatever is not recognised counts as the whole cell it is in, or as the whole body**: silence is
never taken for "not read". A slice or a cell that only lies on the stack is not read yet.

Nothing that is proved rests on it.
-/

namespace TvmLean.Engine

open Lean Meta Tx

/-- A part of the body: the references that lead to its cell, the bits before it (`exact`: so many, else at least so many), how many bits (`none`: to the end, or not known). -/
structure BodyRead where
  path : List Nat
  skip : Nat
  exact : Bool
  n : Option Nat
  deriving BEq, Hashable, Repr

def BodyRead.json (r : BodyRead) : Json :=
  Json.mkObj [("path", toJson r.path), ("from", toJson r.skip), ("exact", toJson r.exact), ("n", toJson r.n)]

/-- The body, and the cells loaded on the way (`Loaded`), each with the one it is of. -/
structure BodyOf where
  body : Expr
  loaded : Array (Expr × Expr)

/-- A place: the references, the bits before it, whether these are all. -/
abbrev BodyPos := List Nat × Nat × Bool

mutual

/-- The cell `c`, and where in a cell of the body its first bit is: 0 but for a cell made of bits cut out of one. -/
def BodyOf.cell? (B : BodyOf) (c : Expr) : (fuel : Nat := 60) → Option BodyPos
  | 0 => none
  | fuel + 1 => do
    if let some (_, x) := B.loaded.find? (·.1 == c) then return ← B.cell? x fuel
    match c.getAppFnArgs with
    | (``Slice.cell, #[s]) => if s == B.body then some ([], 0, true) else do let (p, k, e) ← B.slice? s fuel; guard (k == 0 && e); return (p, 0, true)
    | (``resolvedCell, #[_, _, x]) => B.cell? x fuel
    | (``getElem!, a) =>
      let (``Cell.refs, #[x]) := (← a[6]?).getAppFnArgs | none
      let (p, _, _) ← B.cell? x fuel
      return (p ++ [← B.index? (← a[7]?) fuel], 0, true)
    | (``Cell.mkOrdinary, #[b, _]) =>
      let (``Slice.readBits, #[s, _]) := b.getAppFnArgs | none
      B.slice? s fuel
    | (``Slice.prefixCell, #[s, _]) => B.slice? s fuel
    | (``Slice.toCellRemaining, #[s]) => B.slice? s fuel
    | _ => none

/-- The number of a reference: after those before the body's own first. -/
def BodyOf.index? (B : BodyOf) (k : Expr) : (fuel : Nat) → Option Nat
  | 0 => none
  | fuel + 1 =>
    if let some n := k.nat? <|> k.rawNatLit? then some n else
    match k.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Nat.add, #[a, b]) => do return (← B.index? a fuel) + (← B.index? b fuel)
    | (``Slice.refPos, #[s]) => if s == B.body then some 0 else none
    | _ => none

/-- Where a slice starts. -/
def BodyOf.slice? (B : BodyOf) (s : Expr) : (fuel : Nat) → Option BodyPos
  | 0 => none
  | fuel + 1 => do
    if s == B.body then return ([], 0, true)
    match s.getAppFnArgs with
    | (``Slice.mk, #[c, p, _]) =>
      let (path, k, e) ← B.cell? c fuel
      let (k', e') := B.bits p fuel
      return (path, k + k', e && e')
    | (``Slice.ofCell, #[c]) => B.cell? c fuel
    | (``Slice.advanceBits, #[s, n]) =>
      let (path, k, e) ← B.slice? s fuel
      let (k', e') := B.bits n fuel
      return (path, k + k', e && e')
    | _ => none

/-- A number of bits: at least so many, and whether it is so many. The start of the body counts as 0. -/
def BodyOf.bits (B : BodyOf) (p : Expr) : (fuel : Nat) → Nat × Bool
  | 0 => (0, false)
  | fuel + 1 =>
    if let some n := p.nat? <|> p.rawNatLit? then (n, true) else
    match p.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Nat.add, #[a, b]) => let (x, e) := B.bits a fuel; let (y, e') := B.bits b fuel; (x + y, e && e')
    | (``Slice.bitPos, #[s]) => if s == B.body then (0, true) else match s.getAppFnArgs with
      | (``Slice.mk, #[_, p, _]) => B.bits p fuel
      | (``Slice.ofCell, _) => (0, true)
      | _ => (0, false)
    -- (an address begins at the bit `q`, and has two bits at least)
    | (``addrEnd, #[_, q, _]) => let (x, _) := B.bits q fuel; (x + 2, false)
    | _ => (0, false)

end

/-- The parts of the body that occur in `e`. -/
partial def BodyOf.go (B : BodyOf) (e : Expr) : StateM (Std.HashSet Expr × Std.HashSet BodyRead) Unit := do
  if (← get).1.contains e then return
  modify fun (s, r) => (s.insert e, r)
  let add (r : BodyRead) : StateM (Std.HashSet Expr × Std.HashSet BodyRead) Unit := modify fun (s, l) => (s, l.insert r)
  let whole (p : BodyPos) : StateM (Std.HashSet Expr × Std.HashSet BodyRead) Unit := add ⟨p.1, p.2.1, p.2.2, none⟩
  let known (c : Expr) : Bool := (B.cell? c).isSome
  match e with
  | .lam _ d b _ | .forallE _ d b _ => B.go d; B.go b
  | .letE _ t v b _ => B.go t; B.go v; B.go b
  | .mdata _ e => B.go e
  | .proj _ _ x => B.go x
  | .fvar _ => if e == B.body then whole ([], 0, true) else if known e then whole ((B.cell? e).get!)
  | .app .. =>
    match e.getAppFnArgs with
    -- on the stack: not read yet
    | (``SVal.slice, #[c, b, _, _]) => if known c then return else B.go c; B.go b
    | (``SVal.cell, #[c]) => if known c then return else B.go c
    | (``SVal.maybe, #[o]) => match o.getAppFnArgs with
      | (``Option.some, #[_, c]) => if known c then return else B.go c
      | _ => B.go o
    -- sizes, kinds, how a cell was loaded: nothing of what is in it
    | (``Slice.bitsRemaining, #[s]) | (``Slice.refsRemaining, #[s]) | (``Slice.bitPos, #[s]) | (``Slice.refPos, #[s]) => if (B.slice? s 60).isSome then return else B.go s
    | (``Array.size, #[_, x]) => match x.getAppFnArgs with
      | (``Cell.bits, #[c]) | (``Cell.refs, #[c]) => if known c then return else B.go c
      | _ => B.go x
    | (``Slice.haveBits, #[s, n]) | (``Slice.haveRefs, #[s, n]) => if (B.slice? s 60).isSome then B.go n else B.go s; B.go n
    | (``Cell.special, #[c]) => if known c then return else B.go c
    | (``Loaded, #[_, _, _, _]) => return
    | (``Slice.readBits, #[s, n]) =>
      match B.slice? s 60 with
      | some (p, k, x) =>
        add ⟨p, k, x, n.nat? <|> n.rawNatLit?⟩
        B.go n
        -- (the lengths of what is before it)
        if let (``Slice.mk, #[_, q, _]) := s.getAppFnArgs then B.go q
      | none => B.go s; B.go n
    | (``gramsLen, #[c, p, _]) =>
      match B.cell? c with
      | some (path, k, x) => let (k', x') := B.bits p 60; add ⟨path, k + k', x && x', some 4⟩; B.go p
      | none => B.go c; B.go p
    | (``addrEnd, #[c, p, _]) =>
      match B.cell? c with
      | some (path, k, x) => let (k', x') := B.bits p 60; add ⟨path, k + k', x && x', none⟩; B.go p
      | none => B.go c; B.go p
    | (``Slice.mk, #[c, p, _]) => match B.slice? e 60 with | some q => whole q; B.go p | none => B.go c; B.go p
    | (``Slice.ofCell, #[c]) => match B.slice? e 60 with | some q => whole q | none => B.go c
    | (n, a) =>
      if n == ``Cell.mkOrdinary || n == ``Slice.prefixCell || n == ``Slice.toCellRemaining then a.forM B.go else
      match B.cell? e with
      | some q => whole q
      | none => B.go e.getAppFn; a.forM B.go
  | _ => return

/-- Whether a hypothesis is one of the engine's own, about the whole environment of the run (whom the message is of, what stays of the data and of the actions in a general state, the turns of a
loop), and no condition of the way: what it speaks of was seen where it was made. -/
def isOwn (ty : Expr) : Bool := (ty.find? fun x => x.isAppOfArity ``Tx.Env.mk 20 || x.isConstOf ``Good || x.isConstOf ``Later).isSome

/-- What of the body occurs in the state `t` and in the conditions of the way to it, but those of before the run (`old`); `seen`: what occurs in terms looked at before. -/
def bodyReads (body : Expr) (old : Std.HashSet FVarId) (seen : IO.Ref (Std.HashMap Expr (Array BodyRead))) (t : Expr) : MetaM (Array BodyRead) := do
  let mut loaded := #[]
  -- (without the first argument, what the runs are about: the message itself is in it)
  let mut tys := t.getAppArgs[1:].toArray
  for d in ← getLCtx do
    if d.isImplementationDetail || old.contains d.fvarId || isOwn d.type then continue
    if let (``Loaded, #[_, _, c, c']) := d.type.getAppFnArgs then loaded := loaded.push (c', c)
    else tys := tys.push d.type
  let B : BodyOf := { body, loaded }
  let mut out : Std.HashSet BodyRead := {}
  for ty in tys do
    let l ← match (← seen.get)[ty]? with
      | some l => pure l
      | none => do
        let l ← if (ty.find? fun x => x == body || loaded.any (·.1 == x)).isNone then pure #[] else
          -- (an operation the code compares as bits, `SDBEGINS`, takes as many bits as its constant has)
          pure ((B.go (← withSizes ty)).run ({}, {})).2.2.toArray
        seen.modify (·.insert ty l)
        pure l
    out := l.foldl (·.insert ·) out
  return out.toArray

/-- What the way has compared a part of the body with and found the same: a number of the data (`place`), or the contract's own address (`me`). By it a message says for which account it is. -/
def saidFor (A : About) : MetaM (Array Json) := do
  let body ← whnfR (A.e.getArg! 4)
  let me ← whnfR (A.e.getArg! 13)
  let mut loaded := #[]
  for d in ← getLCtx do
    if let (``Loaded, #[_, _, c, c']) := d.type.getAppFnArgs then loaded := loaded.push (c', c)
  let B : BodyOf := { body, loaded }
  let has (x y : Expr) : Bool := (y.find? (· == x)).isSome
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || isOwn d.type then continue
    let some (x, y) := (match d.type.getAppFnArgs with
      | (``Eq, #[_, x, y]) => if y.isConstOf ``Bool.true then (match x.getAppFnArgs with | (``BEq.beq, #[_, _, a, b]) => some (a, b) | _ => none) else some (x, y)
      | _ => none) | continue
    for (a, b) in [(x, y), (y, x)] do
      if !has body a || has A.old a || has body b then continue
      let #[r] := ((B.go (← withSizes a)).run ({}, {})).2.2.toArray | continue
      unless r.exact && r.n.isSome do continue
      let what ← if me.isFVar && has me b && !has A.old b then pure (some (Json.str "me")) else numPlace? A b
      if let some w := what then out := out.push (Json.mkObj [("read", r.json), ("is", w)])
  return out

end TvmLean.Engine
