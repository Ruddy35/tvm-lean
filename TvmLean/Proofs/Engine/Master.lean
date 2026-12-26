import TvmLean.Proofs.Engine.Case
import TvmLean.Proofs.Engine.Whose
import TvmLean.Proofs.Engine.Money
import TvmLean.Proofs.Engine.Words
import TvmLean.Proofs.Engine.Siblings
import TvmLean.Proofs.Engine.Named
import TvmLean.Proofs.Engine.Answers
import TvmLean.Proofs.Check.Rules
import TvmLean.Proofs.Check.Standard

/-!
# The engine: of whom a message is

`proveMaster`: a proof of `Tx.Authorised who e old` from what the path knows: the sender compared with an address of the data, a signature
checked with a key of the data. Asked at every message sent, every code installed, every change of the data, it looks only at the
conditions that speak of the sender or of a signature, and once at each set of them.
-/

namespace TvmLean.Engine

open TvmLean Framed Check TvmLean.Tx
open Lean Meta Elab Tactic

register_option engine.masters : Bool := {
  defValue := false
  descr := "what is not shown to be told by a master is listed in the log, with what the path knows of the sender and of signatures, \
    and taken for shown: for `contract-check --masters`, which looks for the masters. Such a module proves nothing" }

/-! ## Where a value was read

A slice of the data or of a message by the way it was read: the reference it is in and the parts before it, as `Tx.Place` has them. -/

/-- A place: the cell (`data`, `msg`, `body`, a reference of one), the parts before it. -/
structure ReadAt where
  cell : String
  parts : Array String := #[]
  deriving BEq

def ReadAt.str (r : ReadAt) : String := s!"{r.cell}[{", ".intercalate r.parts.toList}]"

/-- `k` more bits after the parts. -/
def ReadAt.skip (r : ReadAt) (k : Nat) : ReadAt :=
  if k == 0 then r else match r.parts.back? with
    | some p => match (p.dropPrefix? "bits ").bind (·.toString.toNat?) with
      | some j => { r with parts := r.parts.pop.push s!"bits {j + k}" }
      | none => { r with parts := r.parts.push s!"bits {k}" }
    | none => { r with parts := #[s!"bits {k}"] }

/-- An amount whose 4 bits of length are the last of the parts. -/
def ReadAt.coins (r : ReadAt) : ReadAt :=
  match r.parts.back? with
  | some p => match (p.dropPrefix? "bits ").bind (·.toString.toNat?) with
    | some j => { r with parts := (if j ≤ 4 then r.parts.pop else r.parts.pop.push s!"bits {j - 4}").push "coins" }
    | none => { r with parts := r.parts.push "?" }
  | none => { r with parts := #["?"] }

/-- The names of the cells of the environment: the data, the message, its body. -/
structure Named where
  cells : Array (Expr × String)
  loaded : Array (Expr × Expr)
  /-- The bits of the sender's address, as the environment has them. -/
  src : Expr
  /-- The slice of the body. -/
  body : Expr
  /-- The accounts `REWRITESTDADDR` read of the sender's address. -/
  accounts : Array Expr := #[]

mutual

def cellAt (N : Named) (fuel : Nat) (c : Expr) : Option ReadAt := do
  let fuel + 1 := fuel | none
  if let some (_, n) := N.cells.find? (·.1 == c) then return { cell := n }
  if let some (_, x) := N.loaded.find? (·.1 == c) then return ← cellAt N fuel x
  match c.getAppFnArgs with
  | (``getElem!, a) =>
    let k ← (a[7]?).bind (·.nat?)
    let xs ← a[6]?
    let r ← if xs.isAppOfArity ``Cell.refs 1 then cellAt N fuel xs.appArg!
      else (N.cells.find? fun (c, _) => c.isAppOfArity ``Cell.mk 4 && c.getArg! 1 == xs).map fun (_, n) => { cell := n }
    return { cell := s!"{r.cell}.{k}" }
  | (``Slice.cell, #[s]) => return { cell := (← sliceAt N fuel s).cell }
  | (``resolvedCell, #[_, _, x]) => cellAt N fuel x
  | _ => none

/-- The place a slice starts at. -/
def sliceAt (N : Named) (fuel : Nat) (s : Expr) : Option ReadAt := do
  let fuel + 1 := fuel | none
  if s == N.body then return { cell := "body" }
  match s.getAppFnArgs with
  | (``Slice.mk, #[c, p, _]) => posAt N fuel (← cellAt N fuel c) p
  | (``Slice.ofCell, #[c]) => cellAt N fuel c
  | _ => none

/-- The place at the position `p` of a cell. -/
def posAt (N : Named) (fuel : Nat) (r : ReadAt) (p : Expr) : Option ReadAt := do
  let fuel + 1 := fuel | none
  if let some k := p.nat? then return r.skip k
  match p.getAppFnArgs with
  | (``addrEnd, #[_, q, _]) => let r ← posAt N fuel r q; return { r with parts := r.parts.push "addr" }
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    let r ← posAt N fuel r a
    if let some k := b.nat? then return r.skip k
    match b.getAppFnArgs with
    | (``HMul.hMul, #[_, _, _, _, g, _]) => if g.isAppOf ``gramsLen then return r.coins else none
    | _ => none
  | (``Slice.bitPos, #[s]) => sliceAt N fuel s
  | _ => none

end

/-- Bits as they were read: `(place, width)`. -/
def bitsAt (N : Named) (e : Expr) : Option String := do
  match e.getAppFnArgs with
  | (``Slice.readBits, #[s, n]) =>
    if let (``Slice.mk, #[c, _, _]) := s.getAppFnArgs then
      let c := match c.getAppFnArgs with
        | (``Slice.cell, #[t]) => match t.getAppFnArgs with | (``Slice.ofCell, #[c]) => c | _ => c
        | _ => c
      if let (``Slice.prefixCell, #[s', r]) := c.getAppFnArgs then
        if (r.getArg! 1).isAppOf ``addrEnd then return s!"addr {(← sliceAt N 100 s').str}"
      if let (``Cell.mkOrdinary, #[b, _]) := c.getAppFnArgs then
        if b == N.src then return "addr msg[bits 4]"
        return ← bitsAtSmall b
    return s!"{(← sliceAt N 100 s).str} {(n.nat?.map toString).getD "?"}"
  | _ => bitsAtSmall e
where
  bitsAtSmall (e : Expr) : Option String := do
    let (``Slice.readBits, #[s, n]) := e.getAppFnArgs | none
    return s!"{(← sliceAt N 100 s).str} {(n.nat?.map toString).getD "?"}"

/-- What a condition of the path says of whom the message is: of the sender, a signature, the operation (the first 32 bits of the body), whether it
is a bounced one. -/
def masterFact? (N : Named) (ty : Expr) : (fuel : Nat := 100) → Option String
  | 0 => none
  | fuel + 1 => do
    let sender := "addr msg[bits 4]"
    let says (e : Expr) : Bool := (e.find? fun x => N.accounts.contains x || x.isAppOf ``chkSignU || x.isAppOf ``chkSignS || (x.isAppOfArity ``BEq.beq 4 &&
      (bitsAt N (x.getArg! 2) == some sender || bitsAt N (x.getArg! 3) == some sender))).isSome
    if says ty then if let some (ty', _) := bitsForm? ty then return ← masterFact? N ty' fuel
    match ty.getAppFnArgs with
    | (``Not, #[p]) =>
      let plain (s : String) : Bool := !s.startsWith "not (" && s != "a condition on the sender or a signature, not read"
      let inner : Option String := do
        match p.getAppFnArgs with
        | (``Not, #[q]) => masterFact? N q fuel
        | (``Ne, #[ty, x, y]) =>
          let bits (q : Expr) : Option String := do masterFact? N (← bitsForm? q).1 fuel
          let eq := mkApp3 (mkConst ``Eq p.getAppFn.constLevels!) ty x y
          bits eq <|> masterFact? N eq fuel
        | (``Eq, #[ty, x, y]) => do masterFact? N (← bitsForm? (mkApp3 (mkConst ``Ne p.getAppFn.constLevels!) ty x y)).1 fuel
        | (``And, #[p, q]) =>
          let a ← masterFact? N (mkNot p) fuel
          let b ← masterFact? N (mkNot q) fuel
          guard (plain a && plain b)
          return s!"({a} or {b})"
        | (``Or, #[p, q]) => match masterFact? N (mkNot p) fuel, masterFact? N (mkNot q) fuel with
          | some a, some b => if plain a then (if plain b then some s!"({a} and {b})" else some a) else if plain b then some b else none
          | some a, none | none, some a => if plain a then some a else none
          | none, none => none
        | _ => none
      match inner with
      | some s => return s
      | none => return s!"not ({← masterFact? N p fuel})"
    | (``LE.le, #[_, _, x, y]) => if emptyBody? N.body x y then return "operation 0" else none
    | (``Ne, #[_, x, y]) =>
      -- the flag of a bounced message, of the four bits before the address
      guard (y.int? == some 0 || y.nat? == some 0)
      let some v := x.find? fun e => e.isAppOfArity ``bitsToNat 1 | none
      let k := bitsAt N v.appArg!
      guard ((k == some "msg[] 4" && (x.find? (·.isAppOf ``HAnd.hAnd)).isSome) || k == some "msg[bits 3] 1")
      return "bounced"
    | (``Or, #[p, q]) =>
      if !says p && !says q then none else
      return s!"({(masterFact? N p fuel).getD "something else"} or {(masterFact? N q fuel).getD "something else"})"
    | (``And, #[p, q]) => match masterFact? N p fuel, masterFact? N q fuel with
      | some a, some b => return s!"({a} and {b})"
      | some a, none | none, some a => return a
      | none, none => none
    | (``Eq, #[_, x, y]) =>
      if y.isConstOf ``Bool.true then
        if x.isAppOf ``chkSignU || x.isAppOf ``chkSignS then
          let key := x.getArg! 2
          let some k := key.find? (·.isAppOfArity ``Slice.readBits 2) | return "signed with a key not of the data"
          return s!"signed with {(bitsAt N k).getD "a key not of the data"}"
        if x.isAppOfArity ``BEq.beq 4 then
          let l := bitsAt N (x.getArg! 2)
          let r := bitsAt N (x.getArg! 3)
          guard (l == some sender || r == some sender)
          return s!"sender = {(if l == some sender then r else l).getD "an address not of the data"}"
      -- the account of the sender, a number
      if let some other := (if N.accounts.contains x then some y else if N.accounts.contains y then some x else none) then
        let place := (other.find? (·.isAppOfArity ``Slice.readBits 2)).bind (bitsAt N ·)
        return s!"the sender's account = {place.getD "a number not of the data"}"
      if let (``Int.ofNat, #[v]) := x.getAppFnArgs then if let some n := y.int? then
        if v.isAppOfArity ``bitsToNat 1 && bitsAt N v.appArg! == some "body[] 32" then return s!"operation {n}"
      if says ty then return "a condition on the sender or a signature, not read" else none
    | _ => if says ty then return "a condition on the sender or a signature, not read" else none

/-- Whether a fact says who the message is of, and not only who it is not of: it tells states apart. -/
def positive (s : String) : Bool := !s.startsWith "not (" && s != "a condition on the sender or a signature, not read"

/-- The conditions of the path that speak of the sender or of a signature: the hypotheses, with what they say. -/
def masterFacts (cache : IO.Ref (Std.HashMap Expr (Option String))) (old : Std.HashSet FVarId) (cells : Array (Expr × String))
    (e src body : Expr) : MetaM (Array (Expr × String)) := do
  let mut out := #[]
  let mut loaded := #[]
  let mut cells := cells
  let mut accounts := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || old.contains d.fvarId then continue
    let ty := d.type
    match ty.getAppFnArgs with
    -- (whether the address is the sender's is seen where it is asked whose the message is)
    | (``IsStd, #[_, _, _, a]) => accounts := accounts.push a; continue
    -- (a value found in a dictionary: at a key made of the sender's address?)
    | (``IsValueOf, #[_, _, n, _, k, _]) | (``IsRefOf, #[_, _, n, _, k, _]) =>
      if (k.find? fun x => accounts.contains x || x.isAppOf ``inMsgValue || some x == (cells.find? (·.2 == "msg")).map (·.1) || x == src).isSome then
        let bits := if n.isAppOfArity ``SVal.int 1 then (n.appArg!.int?.map toString).getD "?" else "?"
        out := out.push (d.toExpr, s!"sender looked up in a dictionary with keys of {bits} bits")
      continue
    | (``IsParamOf, #[_, i, o]) => if let (``SVal.int, #[i]) := i.getAppFnArgs then cells := cells.push (o, s!"parameter {(i.int?.map toString).getD "?"}")
                                   continue
    | (``Eq, #[_, o, r]) => if let (``Option.some, #[_, c]) := r.getAppFnArgs then if let some (_, n) := cells.find? (·.1 == o) then cells := cells.push (c, n)
    | _ => pure ()
    if let (``Loaded, #[c, c']) := ty.getAppFnArgs then loaded := loaded.push (c', c)
    let r ← match (← cache.get)[ty]? with
      | some r => pure r
      | none => do
        -- (most conditions speak of neither the message nor a signature)
        let msg? := (cells.find? (·.2 == "msg")).map (·.1)
        let r ← if ty.isAppOfArity ``Tx.Who.Is 3 then pure ((whoJson ty.appArg!).map fun j => s!"named {j.compress}") else
          if (ty.find? fun x => x == body || x == src || some x == msg? || accounts.contains x || x.isAppOf ``chkSignU || x.isAppOf ``chkSignS).isNone then pure none else
         match ← opBitsBy { e, old := src, header? := none } d.toExpr ty with
          | some (n, _) => pure (some s!"operation {n}")
          | none => pure (masterFact? { cells, loaded, src, body, accounts } ty)
        cache.modify (·.insert ty r)
        pure r
    if let some r := r then unless out.any (·.2 == r) do out := out.push (d.toExpr, r)
  return out

/-- Whether the masters are looked for. -/
def listMasters : MetaM Bool := return engine.masters.get (← getOptions) || (← IO.getEnv "ENGINE_MASTERS").isSome

/-- What a reserve is asked (`ActsBy.hold`): the size of its amount, and that this is the balance before the message at least; else `next`. -/
def reserved? (p : Expr) (next : Expr → MetaM (Option Expr)) : MetaM (Option Expr) := do
  if p.isAppOfArity ``LT.lt 4 then
    for d in ← getLCtx do
      if !d.isImplementationDetail && d.type == p then return some d.toExpr
    return ← omegaLinked? p
  let (``LE.le, #[_, _, a, b]) := p.getAppFnArgs | next p
  let (``HAdd.hAdd, #[_, _, _, _, v, x]) := b.getAppFnArgs | next p
  let q ← mkLe (← whnfR a) (← mkAdd (← whnfR v) x)
  -- (the greater of two amounts: by cases)
  let h ← match ← omegaLinked? q with
    | some h => pure (some h)
    | none => do
      let saved ← Meta.saveState
      try
        let g ← mkFreshExprSyntheticOpaqueMVar q
        let left ← (Tactic.run g.mvarId! do
          Tactic.withoutRecover <| Tactic.evalTactic (← `(tactic| (simp only [Int.ofNat_eq_coe]; (repeat' split) <;> omega)))).run'
        let pf ← instantiateMVars g
        unless left.isEmpty && !pf.hasSorry && !pf.hasExprMVar do throwError "left"
        return some (mkExpectedPropHint pf p)
      catch _ =>
        saved.restore
        pure none
  if h.isNone && (← IO.getEnv "ENGINE_MASTERS") == some "2" then
    logLine s!"[not reserved] {((← ppExpr q).pretty 1000000).take 1500}"
    for d in ← getLCtx do
      if !d.isImplementationDetail && (← isProp d.type) && d.type.sizeWithoutSharing < 200 then logLine s!"    [hyp] {((← ppExpr d.type).pretty 1000000).take 300}"
  return h.map (mkExpectedPropHint · p)

/-- See the module docstring: the prover, and the conditions that tell two states apart when the masters are looked for. `args`: the hints. -/
def proveMaster (_args : Array Syntax) (_SH : StepSimp) (old : Std.HashSet FVarId) (goal : Expr) : MetaM ((Expr → MetaM (Option Expr)) × MetaM (Array Expr) × ((FVarId → Bool) → MetaM (Array (Expr × Expr))) × MetaM About) := do
  let cache ← IO.mkRef {}
  let said ← IO.mkRef (∅ : Std.HashSet String)
  -- the sender of the environment of the run
  let some e := goal.find? (·.isAppOfArity ``Tx.Env.mk 20) | return (fun _ => return none, return #[], fun _ => return #[], throwError "engine: no environment")
  let msg := e.getArg! 1
  let src ← envReduce (mkApp (mkConst ``Tx.Env.sender) e)
  let body ← whnfR (e.getArg! 4)
  let mut cells := #[(msg, "msg"), (mkApp (mkConst ``Slice.cell) body, "body")]
  if let (``KeepsActs, #[_, A, _]) := goal.getAppFnArgs then
    if let some w := A.find? (·.isAppOf ``Tx.Guarded) then cells := cells.push (w.getArg! 8, "data")
  let facts : MetaM (Array Expr) := do
    unless ← listMasters do return #[]
    return ((← masterFacts cache old cells e src body).filterMap fun f => if positive f.2 then some (mkStrLit f.2) else none).qsort Expr.lt
  let old' := cells.findSome? fun (c, n) => if n == "data" then some c else none
  let about : MetaM About := do
    let header? := (← getLCtx).findDecl? fun d =>
      if !d.isImplementationDetail && d.type.isAppOfArity ``IntHeader 2 then some (d.type.getArg! 0, d.type.getArg! 1, d.toExpr) else none
    let A : About := { e, old := old'.getD (mkConst ``Cell.empty), header? }
    let tried {α : Type} (what : String) (no : α) (x : MetaM α) : MetaM α := do
      try x catch e =>
        if (← IO.getEnv "ENGINE_MASTERS") == some "2" then logLine s!"[{what}] {((← e.toMessageData.toString).take 1500)}"
        return no
    return { A with
      sibling := fun x y hx h => tried "sibling" none (siblingOf A x y hx h)
      account := fun h ty => tried "account" #[] (accountBy A h ty)
      listed := fun h ty => tried "list" #[] (listedBy A h ty)
      keyed := fun ks key h s => tried "key" #[] (keyBy A ks key h s) }
  let carried ← IO.mkRef false
  let answered ← IO.mkRef false
  -- the message sent that is asked of, in words
  let sent ← IO.mkRef Json.null
  let described ← IO.mkRef ({} : Std.HashMap Expr Json)
  -- what a hypothesis says is worked out once: a proof is good where its hypotheses are, and that there is none where there are no more of them than then
  let known ← IO.mkRef ({} : Std.HashMap Expr (Option Expr × Nat))
  let whos ← IO.mkRef ({} : Std.HashMap Expr (Array Expr × Array (Array Expr) × Nat × Nat))
  let once (key : Expr) (x : MetaM (Option Expr)) : MetaM (Option Expr) := do
    let lctx ← getLCtx
    if let some (r, n) := (← known.get)[key]? then
      match r with
      | some pf => if !(anyFVar pf fun x => !lctx.contains x) then return some pf
      | none => if lctx.numIndices ≤ n then return none
    let r ← x
    known.modify (·.insert key (r, lctx.numIndices))
    return r
  let whoOf (A : About) (h : Expr) : MetaM (Array Expr × Array (Array Expr)) := do
    let ty ← inferType h
    let n := (← getLCtx).numIndices
    -- (that nobody is named by it is looked at again where more is known, a few times: it takes long, and is asked at every end for every message and list)
    let tries := ((← whos.get)[ty]?.map (·.2.2.2)).getD 0
    if let some (w, l, n', _) := (← whos.get)[ty]? then
      if !w.isEmpty || !l.isEmpty || n ≤ n' || tries ≥ 3 then return (w, l)
    let w := (← whoseBy A h ty).map (·.1)
    let l := ((← eitherOf A ty).getD #[])
    let l := if l.size < 2 then #[] else l
    whos.modify (·.insert ty (w, l, n, tries + 1))
    return (w, l)
  -- the names that rest on what the run has read
  let names ← IO.mkRef ({} : Std.HashMap Expr (Array (Expr × Expr)))
  let named (roots : FVarId → Bool) : MetaM (Array (Expr × Expr)) := do
    let mut out := #[]
    let lctx ← getLCtx
    for (h, s) in ← masterFacts cache old cells e src body do
      unless positive s do continue
      let ty ← inferType h
      unless anyFVar ty (!roots ·) do continue
      let l ← match (← names.get)[ty]? with
        | some l => pure l
        | none => do
          let A ← about
          let l := (← whoseBy A h ty).map fun (w, pf) => (mkApp3 (mkConst ``Tx.Who.Is) A.e A.old w, pf)
          names.modify (·.insert ty l)
          pure l
      for (p, pf) in l do
        if anyFVar p (!roots ·) || anyFVar pf (!lctx.contains ·) || out.any (·.1 == p) then continue
        if (← hyp? p).isNone then out := out.push (p, pf)
    return out
  let told (p : Expr) : MetaM (Option Expr) := do
    let p ← instantiateMVars p
    if let some h ← plainly? p then return some h
    unless p.isAppOfArity ``Tx.Authorised 3 do return none
    let A ← about
    let facts ← Check.timed "facts" (masterFacts cache old cells e src body)
    unless ← listMasters do
      if let some m := memberOf (mkConst ``Tx.Who.anybody) (p.getArg! 0) then
        return some (mkAppN (mkConst ``authorised_of) #[A.old, A.e, p.getArg! 0, mkConst ``Tx.Who.anybody, m, mkApp2 (mkConst ``isAnybody) A.old A.e])
      if let some (w, h) ← clockBy A then
        if let some m := memberOf w (p.getArg! 0) then return some (mkAppN (mkConst ``authorised_of) #[A.old, A.e, p.getArg! 0, w, m, h])
      for (kind, who) in [(``MsgKind.external, ``Tx.Who.anyExternal), (``MsgKind.internal, ``Tx.Who.anyInternal)] do
        if (e.getArg! 0).isConstOf kind then if let some m := memberOf (mkConst who) (p.getArg! 0) then
          let h := mkExpectedPropHint (← mkEqRefl (mkConst kind)) (mkApp3 (mkConst ``Tx.Who.Is) A.e A.old (mkConst who))
          return some (mkAppN (mkConst ``authorised_of) #[A.old, A.e, p.getArg! 0, mkConst who, m, h])
      for (h, s) in facts do
        if positive s then if let some r ← once (mkApp p h) (do authorisedBy A (p.getArg! 0) h (← inferType h)) then return some r
      return none
    let mut who := #[]
    let mut either := #[]
    if let some (w, _) ← Check.timed "clock" (clockBy A) then who := who.push w
    for (h, s) in facts do
      if positive s then
        let (w, l) ← Check.timed "whose" (whoOf A h)
        who := who ++ w
        if either.isEmpty then either := l
    -- which of the lists `D`, `S`, `K`, `T`, `B` of `Tx.Guarded` it is for: that run is with `[.op 1]`, `[.op 2]`, `[.op 3]`, `[.op 4]`, `[.op 5]`
    let what := match (p.getArg! 0).find? (·.isAppOfArity ``Tx.Who.op 1) with
      | some w => match w.appArg!.nat? with | some 1 => "data" | some 2 => "send" | some 3 => "code" | some 5 => "back" | some 6 => "inside" | _ => "more"
      | none => "?"
    let stays ← staysNow.get
    let carries ← carried.get
    let back ← answered.get
    let words ← sent.get
    let new ← if what == "data" then dataJson A body (← newDataNow.get) else pure Json.null
    let free ← freeNow.get
    let j := Json.mkObj [("what", what),
      ("kind", kindStr e),
      ("who", Json.arr (who.filterMap whoJson)), ("either", Json.arr (either.map fun l => Json.arr (l.filterMap whoJson))), ("facts", toJson (facts.map (·.2))), ("place", ← place.get)] |>.mergeObj <|
      Json.mkObj (match free with | some why => (match why with | (w, at') => [("free", Json.str (if at' == "" then w else s!"{w}, at {at'}")), ("stop", Json.str at')]) | none => []) |>.mergeObj <|
      Json.mkObj (if what == "data" then [("stays", if free.isSome then Json.null else stays), ("new", if free.isSome then Json.null else new)] else if what == "send" then [("carries", toJson carries), ("answers", toJson back), ("sent", words)] else [])
    let line := s!"[masters] {j.compress}"
    unless (← said.get).contains line do
      said.modify (·.insert line)
      logLine line
      -- `ENGINE_MASTERS=2`: with the addresses the sender is compared with that are none of the data's, and signatures not read
      if (← IO.getEnv "ENGINE_MASTERS") == some "2" then
        for (h, f) in facts do
          if positive f && ((f.splitOn "not of the data").length > 1 || f.startsWith "signed" && (← whoseBy A h (← inferType h)).isEmpty) then logLine s!"    [address] {((← ppExpr (← inferType h)).pretty 1000000).take 6000}"
      -- `ENGINE_MASTERS=2`: with the other hypotheses of a path of which nothing is known, `ENGINE_MASTERS=3`: of every path
      let level ← IO.getEnv "ENGINE_MASTERS"
      if level == some "2" && who.isEmpty || level == some "3" then
        for d in ← getLCtx do
          if d.isImplementationDetail || old.contains d.fvarId || !(← isProp d.type) || d.type.sizeWithoutSharing > 400 then continue
          logLine s!"    [hyp] {((← ppExpr d.type).pretty 1000000).take 600}"
    return some (← mkSorry p false)
  -- of a message sent: told by one of `S`; by one of `B`, or it goes back to whoever wrote; by one of `T`, or it carries no more than came
  let value ← whnfR (e.getArg! 5)
  let prove (p : Expr) : MetaM (Option Expr) := do
    let p ← instantiateMVars p
    let (``And, #[a, ab]) := p.getAppFnArgs | reserved? p told
    let (``And, #[r, b]) := ab.getAppFnArgs | told p
    let (``Or, #[u, w]) := r.getAppFnArgs | told p
    let (``Or, #[t, c]) := b.getAppFnArgs | told p
    let (``Or, #[held, c']) := c.getAppFnArgs | told p
    let (``Tx.Carries, #[_, mode, msg]) := c'.getAppFnArgs | told p
    let carries : MetaM (Option Expr) := do
      let some (_, l, r) := held.eq? | return none
      if l == r then return some (mkApp3 (mkConst ``Or.inr) t c (mkApp3 (mkConst ``Or.inl) held c' (← mkEqRefl l)))
      return (← once (mkApp2 (mkConst ``Tx.Carries) mode msg) do Check.timed "carries" (carriesBy (← about).header? e value mode msg)).map fun h => mkApp3 (mkConst ``Or.inr) t c (mkApp3 (mkConst ``Or.inr) held c' h)
    let answers : MetaM (Option Expr) := do
      return (← once w do Check.timed "answers" (answersBy (← about) mode msg)).map (mkApp3 (mkConst ``Or.inr) u w)
    let elsewhere : MetaM (Option Expr) := do return (← told u).map (mkApp3 (mkConst ``Or.inl) u w)
    let more : MetaM (Option Expr) := do return (← told t).map (mkApp3 (mkConst ``Or.inl) t c)
    let hb? ← if ← listMasters then do
        let h ← carries
        carried.set h.isSome
        let key := mkApp2 (mkConst ``Tx.Carries) mode msg
        let j ← match (← described.get)[key]? with
          | some j => pure j
          | none => do
            let j ← Check.timed "message in words" (messageJson (← about) body mode msg)
            described.modify (·.insert key j)
            pure j
        sent.set j
        if h.isNone && (← IO.getEnv "ENGINE_MASTERS") == some "2" then
          logLine s!"[not carried] mode {← ppExpr mode} {((← ppExpr msg).pretty 1000000).take 5000}"
        if h.isSome then pure h else more
      else do
        let h ← more
        if h.isSome then pure h else carries
    let some hb := hb? | return none
    -- (what is needed of the message itself is asked first where nobody has to be named for it)
    let hr? ← if ← listMasters then do
        let h ← answers
        answered.set h.isSome
        if h.isSome then pure h else elsewhere
      else do
        let h ← elsewhere
        if h.isSome then pure h else answers
    let some hr := hr? | return none
    let some ha ← told a | return none
    return some (mkApp4 (mkConst ``And.intro) a ab ha (mkApp4 (mkConst ``And.intro) r b hr hb))
  return (prove, facts, named, about)

end TvmLean.Engine
