import TvmLean.Proofs.Books.Eval
import TvmLean.Proofs.Books.Arith
import TvmLean.Proofs.Engine.Words
import TvmLean.Proofs.Engine.Siblings
import TvmLean.Proofs.Check.Rules
import TvmLean.Proofs.Engine.Case

/-!
# The statements of the books at the end of a path

`check_rule_prep` (TvmLean/Proofs/Check/Rules.lean) for the rules `Kept`, `Owed`, `Share`, `Fair`: the numbers of the data and of the messages in them are
worked out from the path (`num`: a read of the old data or of the body; what the run has written, in the new data or in a message), and the inequality
that is left goes to `books_arith`.
-/

namespace TvmLean.Books

open Lean Meta Elab Tactic TvmLean.Tx TvmLean.Engine TvmLean.Check

namespace Close

/-! ## The description, written out -/

def natOf (e : Expr) : MetaM Nat := do
  match ← whnf e with
  | .lit (.natVal n) => return n
  | e => match e.nat? with | some n => return n | none => throwError "books: no number: {e}"

partial def listOf (e : Expr) : MetaM (List Expr) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, a, l]) => return a :: (← listOf l)
  | _ => throwError "books: no list: {e}"

def partOf (e : Expr) : MetaM Part := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``Part.bits, #[n]) => return .bits (← natOf n)
  | (``Part.coins, _) => return .coins
  | (``Part.optAddr, _) => return .optAddr
  | (``Part.msgAddr, _) => return .msgAddr
  | _ => throwError "books: no part: {e}"

def placeOf (e : Expr) : MetaM Place := do
  let e ← whnf e
  let (``Place.mk, #[l, p]) := e.getAppFnArgs | throwError "books: no place: {e}"
  return ⟨← (← listOf l).mapM partOf, ← partOf p⟩

def onlyOf (only : Expr) : MetaM (Option (Place × Nat)) := do
  let only ← whnf only
  let (``Option.some, #[_, q]) := only.getAppFnArgs | return none
  let q ← whnf q
  let (``Prod.mk, #[_, _, s, i]) := q.getAppFnArgs | throwError "books: no condition: {q}"
  let s ← placeOf s
  let i ← natOf i
  return some (s, i)

def saysOf (e : Expr) : MetaM Says := do
  let e ← whnf e
  let (``Says.mk, #[op, num, only]) := e.getAppFnArgs | throwError "books: no message: {e}"
  return ⟨← natOf op, ← placeOf num, ← onlyOf only⟩

/-- Bits after bits are bits. -/
def merged : List Part → List Part
  | .bits a :: l => match merged l with
    | .bits b :: l => .bits (a + b) :: l
    | l => .bits a :: l
  | k :: l => k :: merged l
  | [] => []

def placeExpr (s : Place) : Expr := mkApp2 (mkConst ``Place.mk) (toExpr s.after) (toExpr s.part)
def numExpr (s b : Expr) : Expr := mkApp2 (mkConst ``Books.num) s b
def ofCell (c : Expr) : Expr := mkApp (mkConst ``Slice.ofCell) c

/-! ## A number of a cell the run has built

The pieces the cell is made of are followed from the first one (`h : Rem c parts T`: after the parts come the pieces `T`); a piece of known bits is cut where
a part ends. -/

structure Walk where
  parts : Array Part := #[]
  T : Expr
  h : Expr

def toBits (b : Array Bool) : Expr := mkApp2 (mkConst ``List.toArray [0]) (mkConst ``Bool) (toExpr b.toList)
def app (a b : Expr) : MetaM Expr := mkAppM ``HAppend.hAppend #[a, b]

section

variable (c : Expr)

def remTy (ps : Array Part) (T : Expr) : Expr := mkApp3 (mkConst ``Engine.Rem) c (toExpr ps.toList) T

/-- The first piece that is not empty, and the others. -/
def Walk.head (w : Walk) : (fuel : Nat := 64) → MetaM (Option (Expr × Expr × Walk))
  | 0 => return none
  | fuel + 1 => do
  if let (``HAppend.hAppend, #[_, _, _, _, x, T]) := w.T.getAppFnArgs then
    let empty ← match ← bitsValue? x with | some b => pure b.isEmpty | none => pure false
    unless empty do return some (x, T, w)
    let hz := mkExpectedPropHint (← mkEqRefl x) (← mkEq x (← mkAppOptM ``List.toArray #[mkConst ``Bool, ← mkAppOptM ``List.nil #[mkConst ``Bool]]))
    return ← Walk.head { w with T, h := mkExpectedPropHint (mkAppN (mkConst ``rem_skip) #[c, toExpr w.parts.toList, T, x, w.h, hz]) (remTy c w.parts T) } fuel
  if let some b ← bitsValue? w.T then if b.isEmpty then return none
  let T ← app w.T (← mkAppOptM ``List.toArray #[mkConst ``Bool, ← mkAppOptM ``List.nil #[mkConst ``Bool]])
  let (``HAppend.hAppend, #[_, _, _, _, x, T']) := T.getAppFnArgs | return none
  return some (x, T', { w with T, h := mkExpectedPropHint (mkAppN (mkConst ``rem_more) #[c, toExpr w.parts.toList, w.T, w.h]) (remTy c w.parts T) })

/-- The first piece, of the known bits `b`, cut after `n` of them. -/
def Walk.cut (w : Walk) (x T : Expr) (b : Array Bool) (n : Nat) (first : Expr := toBits (b.extract 0 n)) : MetaM Walk := do
  let B := toBits (b.extract n b.size)
  let hz := mkExpectedPropHint (← mkEqRefl x) (← mkEq x (← app first B))
  let T' ← app first (← app B T)
  return { w with T := T', h := mkExpectedPropHint (mkAppN (mkConst ``rem_split) #[c, toExpr w.parts.toList, T, first, B, x, w.h, hz]) (remTy c w.parts T') }

/-- How many bits the piece `x` has, and the proof; its number, if it is one, with a proof of `bitsToNat x = v`. -/
def sizeOf? (x : Expr) : MetaM (Option (Nat × Expr × Expr × Expr)) := do
  if let some b ← bitsValue? x then
    let n := toExpr b.size
    let v := toExpr (bitsToNat b)
    return some (b.size, mkExpectedPropHint (← mkEqRefl n) (← mkEq (← mkAppM ``Array.size #[x]) n), v,
      mkExpectedPropHint (← mkEqRefl v) (← mkEq (mkApp (mkConst ``bitsToNat) x) v))
  match x.getAppFnArgs with
  | (``natToBits, #[a, k]) =>
    let some n := k.nat? | return none
    let whole := mkApp (mkConst ``bitsToNat) x
    let (v, h) ← match ← omegaLinked? (← mkLt a (← mkAppM ``HPow.hPow #[toExpr 2, toExpr n])) with
      | some hv => pure (a, mkAppN (mkConst ``nat_piece) #[toExpr n, a, hv])
      | none => pure (whole, ← mkEqRefl whole)
    return some (n, mkApp2 (mkConst ``natToBits_size) a k, v, h)
  | (``Cell.bits, #[d]) =>
    let (``Slice.toCellRemaining, #[t]) := d.getAppFnArgs | return none
    let (``Slice.mk, #[d, _, _]) := t.getAppFnArgs | return none
    let (``Cell.mkOrdinary, #[b, rs]) := d.getAppFnArgs | return none
    let (``Slice.readBits, #[s, m]) := b.getAppFnArgs | return none
    let (``Slice.mk, #[cs, p, q]) := s.getAppFnArgs | return none
    let some n := m.nat? | return none
    let pn ← mkAppM ``HAdd.hAdd #[p, m]
    let some hb ← omegaLinked? (← mkLe pn (← mkAppM ``Array.size #[← normTerm (mkApp (mkConst ``Cell.bits) cs)])) | return none
    let hb := mkExpectedPropHint hb (← mkLe pn (← mkAppM ``Array.size #[mkApp (mkConst ``Cell.bits) cs]))
    let hX := mkExpectedPropHint (mkApp2 (mkConst ``whole_rest) b rs) (← mkEq x b)
    return some (n, mkAppN (mkConst ``size_read) #[x, m, cs, p, q, hb, hX], mkApp (mkConst ``bitsToNat) b, ← mkCongrArg (mkConst ``bitsToNat) hX)
  | _ => return none

def stuck {α : Type} (w : Walk) (what : String) : MetaM α := do
  throwError "books: a cell the contract writes: after {repr w.parts.toList} {what}: {(toString (← ppExpr w.T)).take 200}"

/-- Over `n` bits. -/
def Walk.bits (w : Walk) (n : Nat) : (fuel : Nat := 64) → MetaM Walk
  | 0 => stuck w "too many pieces"
  | fuel + 1 => do
    if n == 0 then return w
    let some (x, T, w) ← w.head c | stuck w "nothing more"
    let some (m, hn, _, _) ← sizeOf? x | stuck w "a piece of unknown size"
    if m > n then
      let some b ← bitsValue? x | stuck w s!"a piece of {m} bits where {n} were expected"
      return ← (← w.cut c x T b n).bits n fuel
    let (ps, pf) := match w.parts.back? with
      | some (.bits a) => (w.parts.pop.push (.bits (a + m)), mkAppN (mkConst ``Rem.more) #[c, toExpr w.parts.pop.toList, T, x, toExpr m, toExpr a, w.h, hn])
      | _ => (w.parts.push (.bits m), mkAppN (mkConst ``Rem.bits) #[c, toExpr w.parts.toList, T, x, toExpr m, w.h, hn])
    Walk.bits { parts := ps, T, h := mkExpectedPropHint pf (remTy c ps T) } (n - m) fuel

/-- Over an amount: what it is, and what follows it. -/
def Walk.coins (w : Walk) : MetaM (Expr × Expr × Walk) := do
  let some (x, T, w) ← w.head c | stuck w "nothing more"
  let list := toExpr w.parts.toList
  let ps := w.parts.push .coins
  let rest (T pf : Expr) : Walk := { parts := ps, T, h := mkExpectedPropHint pf (remTy c ps T) }
  let four (n : Nat) : Expr := mkApp2 (mkConst ``natToBits) (toExpr n) (toExpr 4)
  -- known bits: the length
  if let some b ← bitsValue? x then
    unless 4 ≤ b.size do stuck w "an amount whose length is in pieces"
    let len := bitsToNat (b.extract 0 4)
    let w ← w.cut c x T b 4 (four len)
    let (``HAppend.hAppend, #[_, _, _, _, _, T]) := w.T.getAppFnArgs | stuck w "?"
    if len == 0 then
      return (toExpr 0, mkAppN (mkConst ``num_coins0) #[c, list, T, w.h], rest T (mkAppN (mkConst ``rem_coins0) #[c, list, T, w.h]))
    unless b.size == 4 + 8 * len do stuck w "an amount written in one with other bits"
    let (``HAppend.hAppend, #[_, _, _, _, y, T']) := T.getAppFnArgs | stuck w "?"
    let hn ← mkDecideProof (← mkLt (toExpr len) (toExpr 16))
    let hx := mkExpectedPropHint (← mkEqRefl (toExpr (len * 8))) (← mkEq (← mkAppM ``Array.size #[y]) (← mkMul (toExpr len) (toExpr 8)))
    return (mkApp (mkConst ``bitsToNat) y, mkAppN (mkConst ``num_coins') #[c, list, T', y, toExpr len, w.h, hn, hx], rest T' (mkAppN (mkConst ``Rem.coins) #[c, list, T', y, toExpr len, w.h, hn, hx]))
  let (``natToBits, #[a, k]) := x.getAppFnArgs | stuck w "no amount"
  unless k.nat? == some 4 do stuck w "no amount"
  let some (y, T', _) ← Walk.head c { w with T } | stuck w "an amount without its bytes"
  let (``natToBits, #[v, m]) := y.getAppFnArgs | stuck w "an amount whose bytes are no number"
  let some hn ← shortLength? a | stuck w "an amount that may not fit"
  let hx := mkApp2 (mkConst ``natToBits_size) v m
  let next := rest T' (mkAppN (mkConst ``Rem.coins) #[c, list, T', y, a, w.h, hn, hx])
  if a.isAppOfArity ``bytesLen 1 && a.appArg! == v then return (v, mkAppN (mkConst ``num_coins) #[c, list, T', v, w.h, hn], next)
  return (mkApp (mkConst ``bitsToNat) y, mkAppN (mkConst ``num_coins') #[c, list, T', y, a, w.h, hn, hx], next)

/-- Over an address the run read. -/
def Walk.addr (w : Walk) : MetaM Walk := do
  let some (x, T, w) ← w.head c | stuck w "nothing more"
  let header? := (← getLCtx).findDecl? fun d =>
    if !d.isImplementationDetail && d.type.isAppOfArity ``IntHeader 2 then some (d.type.getArg! 0, d.type.getArg! 1, d.toExpr) else none
  let some (s, gv, hs, hX) ← Engine.written? header? x | stuck w "an address the path does not know as one"
  let ps := w.parts.push .msgAddr
  return { parts := ps, T, h := mkExpectedPropHint (mkAppN (mkConst ``Rem.addr) #[c, toExpr w.parts.toList, T, x, s, gv, w.h, hs, hX]) (remTy c ps T) }

/-- Over the parts `l`. -/
def Walk.over (w : Walk) (l : List Part) : MetaM Walk := do
  let mut w := w
  for k in l do
    w ← match k with
      | .bits n => w.bits c n
      | .coins => (·.2.2) <$> w.coins c
      | .msgAddr => w.addr c
      | .optAddr => stuck w "an optional address: not known here"
  return w

/-- The number at the part `k` after the parts passed: `num ⟨parts, k⟩ (ofCell c) = v`. -/
def Walk.number (w : Walk) (k : Part) : MetaM (Expr × Expr) := do
  match k with
  | .coins => let (v, pf, _) ← w.coins c; return (v, pf)
  | .bits n =>
    let some (x, T, w) ← w.head c | stuck w "nothing more"
    let some (m, hn, v, hv) ← sizeOf? x | stuck w "a piece of unknown size"
    let list := toExpr w.parts.toList
    if m == n then return (v, ← mkEqTrans (mkAppN (mkConst ``num_piece) #[c, list, T, x, toExpr n, w.h, hn]) hv)
    let some b ← bitsValue? x | stuck w s!"a piece of {m} bits where {n} were expected"
    unless m > n do stuck w s!"a piece of {m} bits where {n} were expected"
    let w ← w.cut c x T b n
    let (``HAppend.hAppend, #[_, _, _, _, x, T]) := w.T.getAppFnArgs | stuck w "?"
    let some (_, hn, v, hv) ← sizeOf? x | stuck w "?"
    return (v, ← mkEqTrans (mkAppN (mkConst ``num_piece) #[c, list, T, x, toExpr n, w.h, hn]) hv)
  | _ => stuck w "no number"

/-- The pieces of a cell the run has built. -/
def walk? : MetaM (Option Walk) := do
  match c.getAppFnArgs with
  | (``Builder.finalize, #[b]) =>
    let empty ← mkAppOptM ``List.toArray #[mkConst ``Bool, ← mkAppOptM ``List.nil #[mkConst ``Bool]]
    let some (T, h) ← pieces c b empty (mkApp3 (mkConst ``pieces_start) c b (← mkEqRefl c)) 1000 | return none
    return some { T, h := mkAppN (mkConst ``rem_start) #[c, T, h] }
  | (``Slice.toCellRemaining, #[s]) =>
    -- what a message has after its header
    let (``after, #[m, l]) := s.getAppFnArgs | return none
    let l ← (← listOf l).mapM partOf
    let (``Builder.finalize, #[b]) := m.getAppFnArgs | return none
    let empty ← mkAppOptM ``List.toArray #[mkConst ``Bool, ← mkAppOptM ``List.nil #[mkConst ``Bool]]
    let some (T, h) ← pieces m b empty (mkApp3 (mkConst ``pieces_start) m b (← mkEqRefl m)) 1000 | return none
    let w ← Walk.over m { T, h := mkAppN (mkConst ``rem_start) #[m, T, h] } l
    return some { T := w.T, h := mkAppN (mkConst ``rem_start) #[c, w.T, mkAppN (mkConst ``rest_built) #[m, toExpr l, w.T, w.h]] }
  | _ => return none

/-- `num s (ofCell c) = v` of a cell the run has built. -/
def written? (s : Place) : MetaM (Option (Expr × Expr)) := do
  let some w ← walk? c | return none
  let w ← w.over c s.after
  return some (← w.number c s.part)

end

/-! ## A number of a slice the run has read -/

/-- The cell of a slice and its first bit, as the engine writes them. -/
def startOf (b : Expr) : Expr × Expr := match b.getAppFnArgs with
  | (``Slice.ofCell, #[c]) => (c, toExpr 0)
  | (``Slice.mk, #[c, p, _]) => (c, p)
  | _ => (mkApp (mkConst ``Slice.cell) b, mkApp (mkConst ``Slice.bitPos) b)

/-- Where the parts `l` of the slice `b` end, as the engine writes it, and the proof. -/
def endAt (b : Expr) (l : List Part) : MetaM (Option (Expr × Expr)) := do
  let (cell, start) := startOf b
  let mut p := start
  let mut done : Array Part := #[]
  let mut pf := mkAppN (mkConst ``at_start) #[b, start, mkExpectedPropHint (← mkEqRefl start) (← mkEq (mkApp (mkConst ``Slice.bitPos) b) start)]
  let zero := toExpr 0
  for k in l do
    let list := toExpr done.toList
    match k with
    | .bits n =>
      pf := mkAppN (mkConst ``At.bits) #[b, list, p, pf, toExpr n]
      p := mkNatAdd p (toExpr n)
    | .coins =>
      pf := mkAppN (mkConst ``At.coins) #[b, list, p, pf, zero]
      let len := mkApp (mkConst ``bitsToNat) (mkApp2 (mkConst ``Slice.readBits) (mkApp3 (mkConst ``Slice.mk) cell p zero) (toExpr 4))
      p := mkNatAdd (mkNatAdd p (toExpr 4)) (mkNatMul len (toExpr 8))
    | .msgAddr =>
      -- the read of it on the path
      let found := (← getLCtx).findDecl? fun x => do
        if x.isImplementationDetail then none
        let (``Eq, #[_, l, _]) := x.type.getAppFnArgs | none
        let (``Slice.skipMessageAddr, #[s, g]) := l.getAppFnArgs | none
        let (``Slice.mk, #[d, p', r]) := s.getAppFnArgs | none
        guard (Arith.cellKey d 100 == Arith.cellKey cell 100 && (Arith.sumOf p').expr == (Arith.sumOf p).expr)
        return (r, g, x.toExpr)
      let some (r, gv, hs) := found | return none
      pf := mkAppN (mkConst ``At.addr) #[b, list, p, r, gv, pf, hs]
      p := mkApp3 (mkConst ``addrEnd) cell p gv
    | .optAddr => return none
    done := done.push k
  return some (p, mkExpectedPropHint pf (mkApp3 (mkConst ``At) b (toExpr l) p))

/-- `num s b` as the read of it, and the proof. -/
def readAt? (b : Expr) (s : Place) : MetaM (Option (Expr × Expr)) := do
  let some (p, h) ← endAt b s.after | return none
  let cell := (startOf b).1
  let zero := toExpr 0
  let read (p n : Expr) : Expr := mkApp (mkConst ``bitsToNat) (mkApp2 (mkConst ``Slice.readBits) (mkApp3 (mkConst ``Slice.mk) cell p zero) n)
  let list := toExpr s.after
  let (v, pf) ← match s.part with
    | .coins => pure (read (mkNatAdd p (toExpr 4)) (mkNatMul (read p (toExpr 4)) (toExpr 8)), mkAppN (mkConst ``num_coins_at) #[b, list, p, h, zero, zero])
    | .bits n => pure (read p (toExpr n), mkAppN (mkConst ``num_bits_at) #[b, list, p, h, toExpr n, zero])
    | _ => return none
  return some (v, mkExpectedPropHint pf (← mkEq (numExpr (placeExpr s) b) v))

/-! ## On a path -/

structure Path where
  about : About
  /-- the numbers worked out so far -/
  known : IO.Ref (Std.HashMap (Expr × Expr) (Expr × Expr))
  /-- what the path knows of its numbers -/
  facts : IO.Ref (Option Arith.Known)

/-- Closes a goal about numbers (in the context of the path). -/
def Path.arith (P : Path) (goal : Expr) : MetaM (Option Expr) := do
  let K ← match ← P.facts.get with
    | some K => pure K
    | none => do
      let K ← Arith.known
      P.facts.set (some K)
      pure K
  let g ← mkFreshExprSyntheticOpaqueMVar goal
  let saved ← saveState
  if ← Arith.closeBy K g.mvarId! then return some (← instantiateMVars g)
  saved.restore
  return none

/-- `num s b = v`: the value `v`, and the proof. `sE` is the place as the statement has it. -/
def Path.num (P : Path) (sE b : Expr) : MetaM (Expr × Expr) := do
  let s ← placeOf sE
  let s : Place := ⟨merged s.after, s.part⟩
  let key := (placeExpr s, b)
  let (v, pf) ← match (← P.known.get)[key]? with
    | some r => pure r
    | none => do
      let r ← match b.getAppFnArgs with
        | (``Slice.ofCell, #[c]) => match ← written? c s with
          | some r => pure (some r)
          | none => readAt? b s
        | (``after, #[c, l]) => do
          let l ← (← listOf l).mapM partOf
          let some (v, h) ← written? c ⟨merged (l ++ s.after), s.part⟩ | pure none
          let goal ← mkEq (numExpr (placeExpr s) b) v
          pure (some (v, mkExpectedPropHint (← mkEqTrans (mkAppN (mkConst ``num_after) #[c, toExpr l, toExpr s.after, toExpr s.part])
            (mkExpectedPropHint h (← mkEq (numExpr (placeExpr ⟨l ++ s.after, s.part⟩) (ofCell c)) v))) goal))
        | _ => readAt? b s
      let some r := r | throwError "books: the number at {repr s} of {(toString (← ppExpr b)).take 200} is not known here"
      P.known.modify (·.insert key r)
      pure r
  return (v, mkExpectedPropHint pf (← mkEq (numExpr sE b) v))

/-- The operation of the body `b`: `opOf b = k`. -/
def Path.op? (P : Path) (b : Expr) : MetaM (Option (Nat × Expr)) := do
  let known (v h : Expr) : MetaM (Option (Nat × Expr)) := do
    let some k := v.nat? | return none
    return some (k, h)
  match b.getAppFnArgs with
  | (``Slice.ofCell, #[c]) =>
    let some (v, h) ← written? c ⟨[], .bits 32⟩ | return none
    known v (← mkEqTrans (mkApp (mkConst ``op_cell) c) h)
  | (``after, #[c, l]) =>
    let l ← (← listOf l).mapM partOf
    let some (v, h) ← written? c ⟨l, .bits 32⟩ | return none
    known v (← mkEqTrans (mkApp2 (mkConst ``op_after) c (toExpr l)) h)
  | _ =>
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      for (w, pf) in ← whoseBy P.about d.toExpr (← instantiateMVars d.type) do
        if let (``Who.op, #[k]) := w.getAppFnArgs then if let some n := k.nat? then
          return some (n, mkAppN (mkConst ``opOf_body) #[toExpr n, P.about.e, P.about.old, pf])
    return none

/-- `x = i` (`true`) or `x ≠ i`, by what the path knows. -/
def Path.decideIs (P : Path) (x : Expr) (i : Nat) : MetaM (Option (Bool × Expr)) := do
  let eq ← mkEq x (toExpr i)
  if let some n := x.nat? then
    if n == i then return some (true, ← mkEqRefl x)
    return some (false, ← mkDecideProof (mkNot eq))
  if let some h ← P.arith eq then return some (true, h)
  return (← P.arith (mkNot eq)).map (false, ·)

/-- `said ws b = v`: the sum, and the proof. -/
def Path.said (P : Path) (ws b : Expr) (op : Nat) (hop : Expr) : MetaM (Expr × Expr) := do
  let l ← listOf ws
  let says := mkConst ``Says
  let list (l : List Expr) : Expr := l.foldr (fun a t => mkApp3 (mkConst ``List.cons [0]) says a t) (mkApp (mkConst ``List.nil [0]) says)
  let rec go : List Expr → MetaM (Expr × Expr)
    | [] => return (toExpr 0, mkApp (mkConst ``said_nil) b)
    | wE :: l => do
      let (v, h) ← go l
      let wE' ← whnf wE
      let w ← saysOf wE
      let (``Says.mk, #[opE, numE, onlyE]) := wE'.getAppFnArgs | throwError "books: no message"
      let isE := mkApp2 (mkConst ``Says.Is) wE b
      let not' (pf : Expr) : MetaM (Expr × Expr) :=
        return (v, mkAppN (mkConst ``said_not) #[b, v, wE, list l, mkExpectedPropHint pf (mkNot isE), h])
      let yes (pf : Expr) : MetaM (Expr × Expr) := do
        let (x, hx) ← P.num numE b
        let hx := mkExpectedPropHint hx (← mkEq (numExpr (mkApp (mkConst ``Says.num) wE) b) x)
        return (← mkAdd x v, mkAppN (mkConst ``said_yes) #[b, v, wE, list l, x, mkExpectedPropHint pf isE, hx, h])
      if w.op != op then
        let hk ← mkDecideProof (← mkAppM ``Ne #[toExpr op, toExpr w.op])
        return ← not' (mkAppN (mkConst ``not_op) #[b, toExpr op, toExpr w.op, numE, onlyE, hop, hk])
      match w.only with
      | none => yes (mkAppN (mkConst ``is_op) #[b, toExpr op, numE, hop])
      | some (t, i) => do
        let (x, hx) ← P.num (placeExpr t) b
        match ← P.decideIs x i with
        | some (true, hi) => yes (mkAppN (mkConst ``is_if) #[b, toExpr op, numE, placeExpr t, toExpr i, x, hop, hx, hi])
        | some (false, hi) => not' (mkAppN (mkConst ``not_if) #[b, opE, numE, placeExpr t, toExpr i, x, hx, hi])
        | none => throwError "books: whether the message is meant so is not known here"
  let (v, h) ← go l
  return (v, mkExpectedPropHint h (← mkEq (mkApp2 (mkConst ``Books.said) ws b) v))

/-! ### What the messages order -/

/-- `∀ o, SentAs e mode msg o → d.Of o x`. -/
def Path.orders (P : Path) (d mode msg : Expr) : MetaM (Expr × Expr) := do
  let some H ← headOf P.about.header? msg | throwError "books: a message sent whose header is not known"
  let (y, T₂, (s, gv, hsk, hX)) := (H.dest, H.rest, H.cut)
  let l₂ : Array Part := #[.bits 6, .msgAddr]
  let w : Walk := { parts := l₂, T := T₂, h := mkExpectedPropHint (mkAppN (mkConst ``Rem.addr) #[msg, toExpr [Part.bits 6], T₂, y, s, gv, H.at6, hsk, hX]) (remTy msg l₂ T₂) }
  let (_, _, w) ← w.coins msg
  let list := toExpr w.parts.toList
  -- the pieces of known bits that follow, as one, cut after 107
  let some (x, T, w) ← w.head msg | throwError "books: a message that ends after its amount"
  let some b ← bitsValue? x | throwError "books: what follows the amount of a message is not known"
  let mut (x, T, w, b) := (x, T, w, b)
  for _ in [0:20] do
    if b.size ≥ 107 then break
    let some (x', T', _) ← Walk.head msg { w with T } | break
    let some b' ← bitsValue? x' | break
    let Z := toBits (b ++ b')
    let hz := mkExpectedPropHint (← mkEqRefl Z) (← mkEq (← app x x') Z)
    let T₃ ← app Z T'
    w := { w with T := T₃, h := mkExpectedPropHint (mkAppN (mkConst ``rem_glue) #[msg, list, T', x, x', Z, w.h, hz]) (remTy msg w.parts T₃) }
    (x, T, b) := (Z, T', b ++ b')
  unless b.size ≥ 107 do throwError "books: a message with {b.size} known bits after its amount"
  if b.size > 107 then w ← w.cut msg x T b 107
  let (``HAppend.hAppend, #[_, _, _, _, Y, tail]) := w.T.getAppFnArgs | throwError "books: ?"
  let bs := b.extract 0 107
  unless bs.extract 0 9 == Array.replicate 9 false do throwError "books: a message with extra currencies or fees"
  unless bs[105]! == false do throwError "books: a message with a StateInit"
  let hY := mkExpectedPropHint (← mkEqRefl (toExpr 107)) (← mkEq (← mkAppM ``Array.size #[Y]) (toExpr 107))
  let ext (i j : Nat) (b : Array Bool) : MetaM Expr := do
    let B := toBits b
    return mkExpectedPropHint (← mkEqRefl B) (← mkEq (← mkAppM ``Array.extract #[Y, toExpr i, toExpr j]) B)
  let hz ← ext 0 9 (Array.replicate 9 false)
  let ops := mkApp (mkConst ``Orders.ops) d
  let all ← (← listOf ops).mapM natOf
  let ws := mkApp (mkConst ``Orders.says) d
  let wsW ← whnf ws
  -- the operation of the body `b`, that it is one of those named, and what it says
  let body (b : Expr) : MetaM (Nat × Expr × Expr × Expr × Expr) := do
    let some (k, hop) ← P.op? b | throwError "books: the operation of a message sent is not known"
    unless all.contains k do throwError "books: the contract sends a message with the operation 0x{(Nat.toDigits 16 k).asString}, which the description does not name"
    let hm ← mkDecideProof (← mkAppM ``Membership.mem #[ops, toExpr k])
    let (x, hx) ← P.said wsW b k hop
    return (k, hop, hm, x, mkExpectedPropHint hx (← mkEq (mkApp2 (mkConst ``Books.said) ws b) x))
  if bs[106]! then
    let hi ← ext 105 107 #[false, true]
    let some c := (builderOf? msg).bind (lastRef? ·) | throwError "books: the reference of a message is not known"
    let ref ← mkAppM ``getElem! #[mkApp (mkConst ``Cell.refs) msg, toExpr 0]
    let hc := mkExpectedPropHint (← mkEqRefl c) (← mkEq ref c)
    let (k, hop, hm, v, hx) ← body (ofCell c)
    return (v, mkAppN (mkConst ``of_ref) #[c, tail, P.about.e, mode, msg, d, Y, v, toExpr k, H.internal, H.noSource, H.read, w.h, hY, hz, hi, hc, hop, hm, hx])
  let hi ← ext 105 107 #[false, false]
  let rest := mkApp2 (mkConst ``after) msg (toExpr [Part.bits 6, .msgAddr, .coins, .bits 107])
  let (k, hop, hm, v, hx) ← body rest
  let (k', hop', _, v', hx') ← body (ofCell (mkApp (mkConst ``Slice.toCellRemaining) rest))
  unless k == k' && v == v' do throwError "books: the body of a message reads in two ways"
  return (v, mkAppN (mkConst ``of_here) #[tail, P.about.e, mode, msg, d, Y, v, toExpr k, H.internal, H.noSource, H.read, w.h, hY, hz, hi, hm, hop, hx, hop', hx'])

/-- `Ordered d e acts x`: the sum, and the proof. -/
partial def Path.ordered (P : Path) (d acts : Expr) : MetaM (Expr × Expr) := do
  let acts' ← whnfR acts
  if acts'.isConstOf ``Cell.empty then
    return (toExpr 0, mkAppN (mkConst ``Ordered.nothing) #[d, P.about.e, mkConst ``Cell.empty, mkConst ``NoSend.empty])
  if let (``TvmLean.OutAction.sendMsg, #[m, prev, msg]) := acts'.getAppFnArgs then
    let (y, hy) ← P.orders d (← mkAppM ``HMod.hMod #[m, toExpr 256]) msg
    let (x, h) ← P.ordered d prev
    return (← mkAdd y x, mkAppN (mkConst ``ordered_send) #[P.about.e, msg, d, m, x, y, prev, hy, h])
  throwError "books: an action list the run does not know"

/-! ### The statements -/

/-- `total l c = v`. -/
def Path.total (_ : Path) (l c : Expr) : MetaM Expr := do
  let ps ← listOf l
  let mut out := toExpr 0
  for s in ps.reverse do out ← mkAdd (numExpr s (ofCell c)) out
  return out

/-- The goal with every `said ws b` (`b` of the operation `op`) and every `num s b` in it as its value. -/
def Path.valued (P : Path) (goal : Expr) (op? : Option (Nat × Expr) := none) : MetaM (Expr × (Expr → MetaM Expr)) := do
  let mut ty := goal
  let mut eqs : Array (Expr × Expr × Expr) := #[]
  if let some (k, hop) := op? then for _ in [0:200] do
    let some t := ty.find? fun t => t.isAppOfArity ``Books.said 2 && !t.hasLooseBVars | break
    let (v, h) ← P.said t.appFn!.appArg! t.appArg! k hop
    eqs := eqs.push (t, v, h)
    ty := ty.replace fun e => if e == t then some v else none
  for _ in [0:200] do
    let some t := ty.find? fun t => t.isAppOfArity ``Books.num 2 && !t.hasLooseBVars | break
    let (v, h) ← P.num t.appFn!.appArg! t.appArg!
    eqs := eqs.push (t, v, h)
    ty := ty.replace fun e => if e == t then some v else none
  let eqs' := eqs
  return (ty, fun pf => do
    -- back, one after another
    let mut pf := pf
    let mut before : Array Expr := #[goal]
    for (t, v, _) in eqs' do before := before.push (before.back!.replace fun e => if e == t then some v else none)
    for i in (List.range eqs'.size).reverse do
      let (t, _, h) := eqs'[i]!
      let was := before[i]!
      let x := mkFVar ⟨`books.value.x⟩
      let motive := Expr.lam `x (mkConst ``Nat) ((was.replace fun e => if e == t then some x else none).abstract #[x]) .default
      pf := mkExpectedPropHint (← mkAppM ``Eq.mpr #[← mkCongrArg motive h, pf]) was
    return pf)

/-- Closes an inequality of the books. -/
def Path.inequality (P : Path) (goal : Expr) (op? : Option (Nat × Expr) := none) : MetaM Expr := do
  let (ty, back) ← P.valued goal op?
  let some pf ← P.arith ty | do
    note do return m!"left: {ty}"
    throwError "books: not shown: {(toString (← ppExpr ty)).take 1500}"
  back pf

/-- `Authorised who e old`, if a condition of the path says it. -/
def Path.authorised? (P : Path) (who : Expr) : MetaM (Option Expr) := do
  let ws ← (← listOf who).mapM fun w => do instantiateMVars (← whnf w)
  if ws.isEmpty then return none
  let who' := ws.foldr (fun a t => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Who) a t) (mkApp (mkConst ``List.nil [0]) (mkConst ``Who))
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some pf ← authorisedBy P.about who' d.toExpr (← instantiateMVars d.type) then
      return some (mkExpectedPropHint pf (mkApp3 (mkConst ``Authorised) who P.about.e P.about.old))
  return none

/-- What came by the message, from below: `c ≤ came a e old`. -/
def Path.came (P : Path) (a : Expr) (field : Name → Expr) : MetaM (Expr × Expr) := do
  let came := mkApp3 (mkConst ``Books.came) a P.about.e P.about.old
  let nothing : MetaM (Expr × Expr) := return (toExpr 0, mkApp3 (mkConst ``came_zero) P.about.e P.about.old a)
  unless (P.about.e.getArg! 0).isConstOf ``MsgKind.internal do return ← nothing
  let told ← P.authorised? (field ``Account.who)
  let some hw := told | note (return m!"nobody named wrote this"); return ← nothing
  let body := mkApp (mkConst ``Env.body) P.about.e
  let body' ← whnfR body
  let some (k, hop) ← P.op? body' | note (return m!"the operation of the message is not known"); return ← nothing
  let ws := field ``Account.comes
  let (v, h) ← P.said ws body' k hop
  let h := mkExpectedPropHint h (← mkEq (mkApp2 (mkConst ``Books.said) (mkApp (mkConst ``Account.comes) a) body) v)
  let eq := mkAppN (mkConst ``came_of) #[v, P.about.e, P.about.old, a, ← isInternal P.about.e,
    mkExpectedPropHint hw (mkApp3 (mkConst ``Authorised) (mkApp (mkConst ``Account.who) a) P.about.e P.about.old), h]
  return (v, ← mkAppM ``Nat.le_of_eq #[← mkEqSymm (mkExpectedPropHint eq (← mkEq came v))])

/-- A statement of the books shown at the end of a path. -/
def prove (goal : Expr) (facts : IO.Ref (Option Arith.Known)) : MetaM Expr := do
  let goal ← instantiateMVars goal
  let args := goal.getAppArgs
  let n := args.size
  let some name := goal.getAppFn.constName? | throwError "books: no statement"
  unless n ≥ 4 do throwError "books: no statement"
  let e := args[n - 4]!
  let e ← if e.isAppOfArity ``Env.mk 20 then pure e else whnfR e
  let old := args[n - 3]!
  let new := args[n - 2]!
  let acts := args[n - 1]!
  let header? := (← getLCtx).findDecl? fun d =>
    if !d.isImplementationDetail && d.type.isAppOfArity ``IntHeader 2 then some (d.type.getArg! 0, d.type.getArg! 1, d.toExpr) else none
  let A : About := { e, old, header? }
  let P : Path := { about := { A with sibling := fun x y hx h => do try siblingOf A x y hx h catch _ => return none }, known := ← IO.mkRef {}, facts := facts }
  if name == ``Kept || name == ``Owed then
    let a := args[0]!
    let aw ← whnf a
    let (``Account.mk, #[held, who, comes, goes]) := aw.getAppFnArgs | throwError "books: no account: {a}"
    let field (n : Name) : Expr := if n == ``Account.who then who else if n == ``Account.comes then comes else if n == ``Account.held then held else goes
    let (x, hx) ← P.ordered goes acts
    let (c, hc) ← P.came a field
    let (was, now) := (← P.total held old, ← P.total held new)
    let ineq ← if name == ``Kept then mkLe (← mkAdd now x) (← mkAdd was c) else mkLe (← mkAdd was x) (← mkAdd now c)
    let h ← P.inequality ineq
    let hx := mkExpectedPropHint hx (mkApp4 (mkConst ``Ordered) (mkApp (mkConst ``Account.goes) a) e acts x)
    let (was, now) := if name == ``Kept then (tot a new, tot a old) else (tot a old, tot a new)
    let h := mkExpectedPropHint h (← mkLe (← mkAdd was x) (← mkAdd now c))
    return mkAppN (mkConst (if name == ``Kept then ``kept_of else ``owed_of)) #[e, old, new, acts, a, x, c, hx, hc, h]
  if name == ``Share then
    let auth := mkApp3 (mkConst ``Authorised) args[2]! e old
    let rs ← listOf args[0]!
    let prod (c : Expr) : MetaM Expr := do
      let mut out := toExpr 1
      for r in rs.reverse do out ← mkMul (← P.total r c) out
      return out
    let pow (c : Expr) : MetaM Expr := do
      let s ← P.total args[1]! c
      let mut out := toExpr 1
      for _ in rs do out ← mkMul s out
      return out
    let real ← whnf goal
    let (``Or, #[ineq, _]) := real.getAppFnArgs | throwError "books: ?"
    if let some h ← P.authorised? args[2]! then return mkApp3 (mkConst ``Or.inr) ineq auth h
    let here ← mkArrow (← mkLt (toExpr 0) (← P.total args[1]! old)) (← mkLe (← mkMul (← prod old) (← pow new)) (← mkMul (← prod new) (← pow old)))
    -- each reserve by itself (what is paid in or out in proportion), else the product
    let each ← rs.mapM fun r => do mkLe (← mkMul (← P.total r old) (← P.total args[1]! new)) (← mkMul (← P.total r new) (← P.total args[1]! old))
    let goal' := each.foldr mkAnd (mkConst ``True)
    let h ← try pure (mkAppN (mkConst ``share_each) #[old, new, args[1]!, args[0]!, ← P.inequality goal']) catch _ => P.inequality here
    return mkApp3 (mkConst ``Or.inl) ineq auth (mkExpectedPropHint h ineq)
  if name == ``Fair then
    let k := e.getArg! 0
    let internal ← mkAnd <$> mkEq (mkApp (mkConst ``Env.kind) e) (mkConst ``MsgKind.internal) <*> mkEq (mkApp (mkConst ``Env.bounced) e) (mkConst ``Bool.false)
    -- no such message at all: a tick, an external one, one that came back
    let none? ← if k.isConstOf ``MsgKind.internal then do
        let mut out := none
        -- (by the parameter of the message)
        let isB ← mkEq (← envReduce (mkApp (mkConst ``Env.bounced) e)) (mkConst ``Bool.true)
        for d in ← getLCtx do
          let ab : Option (Expr × Expr) := match (← instantiateMVars d.type).getAppFnArgs with
            | (``Ne, #[_, a, b]) => some (a, b)
            | (``Not, #[p]) => match p.getAppFnArgs with | (``Eq, #[_, a, b]) => some (a, b) | _ => none
            | _ => none
          let some (a, b) := ab | continue
          if a.isAppOfArity ``ite 5 && a.getArg! 1 == isB && b.int? == some 0 then out := some (mkApp2 (mkConst ``no_flag) e d.toExpr)
        for d in ← getLCtx do
          if out.isNone && !d.isImplementationDetail then for (w, h) in ← whoseBy P.about d.toExpr (← instantiateMVars d.type) do
            if w.isConstOf ``Who.bounced then out := some (mkApp3 (mkConst ``no_bounced) e old h)
        pure out
      else match ← clockBy P.about with
        | some (_, h) => pure (some (mkApp3 (mkConst ``no_clock) e old h))
        | none => do
          let h ← mkDecideProof (mkNot (← mkEq k (mkConst ``MsgKind.internal)))
          pure (some (mkApp2 (mkConst ``no_external) e (mkExpectedPropHint h (mkNot (← mkEq (mkApp (mkConst ``Env.kind) e) (mkConst ``MsgKind.internal))))))
    if let some no := none? then
      let rest ← whnf goal
      unless rest.isArrow do throwError "books: ?"
      return mkApp3 (mkConst ``vacuous) internal rest.bindingBody! (mkExpectedPropHint no (mkNot internal))
    let i ← natOf args[0]!
    let body ← whnfR (mkApp (mkConst ``Env.body) e)
    let some (k, hop) ← P.op? body | throwError "books: the operation of the message is not known"
    let .forallE _ _ goal₁ _ ← whnf goal | throwError "books: ?"
    let .forallE _ _ goal' _ ← whnf goal₁ | throwError "books: ?"
    let isOp ← mkEq (mkApp (mkConst ``opOf) (mkApp (mkConst ``Env.body) e)) args[0]!
    if k != i then
      let hk := mkExpectedPropHint (← mkDecideProof (← mkAppM ``Ne #[toExpr k, toExpr i])) (← mkAppM ``Ne #[toExpr k, args[0]!])
      return .lam `h internal (mkAppN (mkConst ``fair_other) #[e, args[0]!, toExpr k, goal', hop, hk]) .default
    let (x, hx) ← P.ordered args[3]! acts
    let hx := mkExpectedPropHint hx (mkApp4 (mkConst ``Ordered) args[3]! e acts x)
    let some' ← P.inequality (← mkLt (toExpr 0) x)
    let S ← P.total args[2]! old
    let pos ← mkLt (toExpr 0) S
    let sides ← (← listOf args[1]!).mapM fun q => do
      let (``Prod.mk, #[_, _, r, w]) := (← whnf q).getAppFnArgs | throwError "books: ?"
      mkLt (← mkMul (mkApp2 (mkConst ``Books.said) w body) S) (← mkMul (← mkAdd x (toExpr 1)) (← P.total r old))
    -- one of them: not all fail
    let none' := sides.foldr (fun a t => .forallE `h (mkNot a) t .default) (mkConst ``False)
    let h ← P.inequality (.forallE `h pos none' .default) (some (k, hop))
    let one ← withLocalDeclD `hs pos fun hs => do
      let rec go (l : List Expr) (h : Expr) : MetaM (Expr × Expr) := do
        match l with
        | [] => return (mkConst ``False, h)
        | a :: l => do
          let ty := l.foldr mkOr (mkConst ``False)
          let pf ← withLocalDeclD `hn (mkNot a) fun hn => do mkLambdaFVars #[hn] (← go l (mkApp h hn)).2
          return (mkOr a ty, mkApp3 (mkConst ``or_of) a ty pf)
      mkLambdaFVars #[hs] (← go sides (mkApp h hs)).2
    let hall := goal'
    let (``Exists, #[α, p]) := hall.getAppFnArgs | throwError "books: ?"
    let (``And, #[o, rest]) := (mkApp p x).headBeta.getAppFnArgs | throwError "books: ?"
    let (``And, #[z, ex]) := rest.getAppFnArgs | throwError "books: ?"
    let inner := mkApp4 (mkConst ``And.intro) o rest (mkExpectedPropHint hx o) (mkApp4 (mkConst ``And.intro) z ex (mkExpectedPropHint some' z) (mkExpectedPropHint one ex))
    return .lam `h internal (.lam `h' isOp (mkApp4 (mkConst ``Exists.intro [1]) α p x inner) .default) .default
  throwError "books: no statement: {name}"
where tot (a c : Expr) : Expr := mkApp2 (mkConst ``Books.total) (mkApp (mkConst ``Account.held) a) c

end Close

/-- Shows a statement of the books at the end of a path (see the module docstring); what it cannot show it leaves with the reason, and nothing else is
tried on it. -/
elab "books_close" : tactic => do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  unless ty.isAppOf ``Kept || ty.isAppOf ``Owed || ty.isAppOf ``Share || ty.isAppOf ``Fair do throwError "books_close: no statement of the books"
  let saved ← saveState
  try
    g.withContext do
      let t0 ← IO.monoMsNow
      let pf ← Close.prove ty (← IO.mkRef none)
      note do return m!"{ty.getAppFn} in {(← IO.monoMsNow) - t0} ms"
      -- (the kernel looks at it here, not at the end of the whole run)
      g.assign (mkExpectedPropHint pf ty)
    replaceMainGoal []
  catch e =>
    let why : String ← e.toMessageData.toString
    saved.restore
    g.withContext do
      note (return m!"FAILED {ty.getAppFn}: {why}")
      for d in ← getLCtx do
        if !d.isImplementationDetail && (← isProp d.type) && !d.type.isAppOf ``Env.Params then note (return m!"  HYP {d.type}")
    saved.restore
    replaceMainGoal [← g.replaceTargetDefEq (mkApp2 (mkConst ``AsIs) (toExpr why) ty)]

end TvmLean.Books

macro_rules
  | `(tactic| check_rule_prep [$_args,*]) => `(tactic| books_close)
macro_rules
  | `(tactic| engine_books) => `(tactic| books_close)
