import TvmLean.Proofs.Check.MapReport
import TvmLean.Proofs.DecEq

/-!
# Concrete runs against a behaviour map

The theorem of a map (TvmLean/Proofs/Check/Map.lean) says that every run that commits is on a path. This
module tests what the theorem does not say, and that the words mean what they should: `#contract_map_check`
runs the model on concrete messages and looks up which paths' conditions hold of them. Each path becomes a
function (`endFun`): it takes the inputs, computes the variables the equations of the path give
(`Except.ok rest`, the fields of the cells whose layout the path knows, `c.bits = field ++ ... ++ rest`), decides the conditions in turn, and gives the exit code, the
data and the actions of its outcome; a loop is run (`runLoop`). A run that commits must be on exactly one path, with the
committed `c4` and `c5` and the exit code; a path that takes a run that does not commit is counted (the map keeps
no conditions on the gas). A path with a variable no equation gives is `unknown`.
-/

namespace TvmLean.Check.Conc

/-- An outcome a path gives: exit code, data, actions; or a path that cannot tell. -/
inductive Out where
  | final (exit : Int) (c4 c5 : Cell)
  | unknown
  deriving Inhabited

/-- What an end of a path makes of its arguments. -/
inductive Res (T : Type) where
  | no
  | unknown
  | done (exit : Int) (c4 c5 : Cell)
  | again (t : T)
  | many (l : List Out)

/-- `k` if the condition `b` holds. -/
def Res.guard {T : Type} (b : Bool) (k : Unit → Res T) : Res T := if b then k () else .no

/-- `k` of the value, if there is one. -/
def Res.bind {T α : Type} (o : Option α) (k : α → Res T) : Res T :=
  match o with
  | some a => k a
  | none => .no

/-- The outcomes of a loop's ends from the state `t`: every end whose conditions hold, at most `fuel` rounds. -/
def runLoop {T : Type} (ends : List (T → Res T)) : Nat → T → List Out
  | 0, _ => [.unknown]
  | fuel + 1, t => ends.flatMap fun e =>
    match e t with
    | .no => []
    | .unknown => [.unknown]
    | .done x a b => [.final x a b]
    | .again t' => runLoop ends fuel t'
    | .many l => l

/-- The outcomes of the paths of a map on the inputs `t`, by their number. -/
def runPaths {T : Type} (ends : List (Nat × (T → Res T))) (t : T) : List (Nat × Out) :=
  ends.flatMap fun (i, e) => (runLoop [e] 1 t).map (i, ·)

/-! The parts of a value a pattern names. -/
def int? : Value → Option IntVal | .int x => some x | _ => none
def num? : IntVal → Option Int | .num x => some x | _ => none
def tuple? : Value → Option (Array Value) | .tuple x => some x | _ => none
def cell? : Value → Option Cell | .cell x => some x | _ => none
def slice? : Value → Option Slice | .slice x => some x | _ => none
def builder? : Value → Option Builder | .builder x => some x | _ => none
def isNull : Value → Bool | .null => true | _ => false
def ok? {α : Type} : Except Excno α → Option α | .ok x => some x | _ => none

/-- `n` bits of the cell `c` from `p`, as a number: a field of the data. -/
def field (c : Cell) (p n : Nat) : Nat := bitsToNat (c.bits.extract p (p + n))

deriving instance DecidableEq for Layout.Addr

/-- The standard address in the first 267 bits of `b`. -/
def addrOf (b : BitString) : Layout.Addr :=
  { workchain := bitsToIntSignedTwos (b.extract 3 11), hash := bitsToNat (b.extract 11 267) }

/-- The first bits of `b` that are an address as `LDMSGADDR` of the version `gv` reads it, if there is one. -/
def anyAddrOf (gv : Nat) (b : BitString) : Option BitString :=
  match Slice.skipMessageAddr (Slice.ofCell (Cell.mkOrdinary b #[])) gv with
  | .ok t => some (b.extract 0 t.bitPos)
  | .error _ => none

/-- What the instruction `i` leaves on the stack for the entries `args` (`Framed.Found`), without libraries. -/
def give (i : Instr) (args : List Value) : Option (List Value) :=
  let st := start Cell.empty Cell.empty args.toArray (.tuple #[]) 1000000000 1000000000 0 14 #[] 512 none #[]
  match ExceptT.run (execInstr i) st with
  | (.ok _, st) => some st.stack.toList
  | _ => none

end TvmLean.Check.Conc

namespace TvmLean.Check.Conc

open Lean Meta Report
open TvmLean.Check (litArray?)

/-- The type of the arguments of a node: their product. -/
def tupleTy (tys : Array Expr) : MetaM Expr :=
  tys.foldrM (fun t acc => mkAppM ``Prod #[t, acc]) (mkConst ``Unit)

/-- The tuple of `es`. -/
def mkTuple (es : Array Expr) : MetaM Expr :=
  es.foldrM (fun e acc => mkAppM ``Prod.mk #[e, acc]) (mkConst ``Unit.unit)

/-- The `n` parts of the tuple `t`. -/
def parts (t : Expr) (n : Nat) : MetaM (Array Expr) := do
  let mut out := #[]
  let mut t := t
  for _ in [0:n] do
    out := out.push (← mkAppM ``Prod.fst #[t])
    t ← mkAppM ``Prod.snd #[t]
  return out

/-- Something a path asks of its arguments: a term with variables of the path that is a value, or a
condition. -/
inductive Ask where
  | is (pat val : Expr)
  | holds (p : Expr)
  /-- Bits or references that are the parts one after another. -/
  | parts (ps : List Expr) (val : Expr)
  deriving Inhabited

/-- The function that gives the part of a value under the constructor at the head of `pat`, and the part. -/
def peel? (pat : Expr) : Option (Name × Expr) :=
  match pat.getAppFn with
  | .const ``Value.int _ => some (``int?, pat.appArg!)
  | .const ``IntVal.num _ => some (``num?, pat.appArg!)
  | .const ``Value.tuple _ => some (``tuple?, pat.appArg!)
  | .const ``Value.cell _ => some (``cell?, pat.appArg!)
  | .const ``Value.slice _ => some (``slice?, pat.appArg!)
  | .const ``Value.builder _ => some (``builder?, pat.appArg!)
  | .const ``Except.ok _ => some (``ok?, pat.appArg!)
  | _ => none

/-- A term with the definitions of the data's description (`d.encode`, `d.bits`) unfolded down to its
bits and references. -/
def unfoldData : (depth : Nat) → Expr → MetaM Expr
  | 0, e => pure e
  | d + 1, e => do
    if e.isAppOfArity ``Cell.mkOrdinary 2 then
      return mkApp2 e.getAppFn (← unfoldData d (e.getArg! 0)) (e.getArg! 1)
    if e.isAppOfArity ``HAppend.hAppend 6 then
      return mkAppN e.getAppFn #[e.getArg! 0, e.getArg! 1, e.getArg! 2, e.getArg! 3, ← unfoldData d (e.getArg! 4), ← unfoldData d (e.getArg! 5)]
    if let .const n _ := e.getAppFn then
      unless [``natToBits, ``twosBits, ``Slice.readBits, ``List.toArray, ``Cell.bits, ``Array.extract, ``Cell.empty].contains n do
        if let some e' ← unfoldDefinition? e then return ← unfoldData d e'.headBeta
    return e

/-- The value of the variable `d` of a structure that the data cell `pat` (`d.encode`) describes, read from
the cell `val`: its fields are the numbers `natToBits d.f n` stores. -/
def readData? (pat val : Expr) (d : FVarId) : MetaM (Option Expr) := do
  let pat ← unfoldData 32 pat
  unless pat.isAppOfArity ``Cell.mkOrdinary 2 do return none
  let segs := Report.appended (pat.getArg! 0)
  let ty ← whnfR (← d.getType)
  let .const S _ := ty.getAppFn | return none
  unless isStructure (← getEnv) S do return none
  let mut found : Array (Name × Expr) := #[]
  let mut pos := 0
  for s in segs do
    let some n := (← lenOf s).map Int.toNat | return none
    if s.isAppOfArity ``natToBits 2 then
      let v := strip (s.getArg! 0)
      if v.getAppNumArgs == 1 && v.appArg! == mkFVar d then
        found := found.push (v.getAppFn.constName!, ← mkAppM ``field #[val, mkNatLit pos, mkNatLit n])
    pos := pos + n
  let mut args := #[]
  for f in getStructureFields (← getEnv) S do
    let some (_, e) := found.find? (·.1 == S ++ f) | return none
    args := args.push e
  return some (← mkAppM (S ++ `mk) args)

/-- The function of a path (see the module docstring): what it asks in turn (`asks`), with the variables
`known`, then the outcome `last`. Of the type `Res T`. -/
def compile (T : Expr) (last : Array FVarId → MetaM Expr) :
    (depth : Nat) → (asks : List Ask) → (known : Array FVarId) → MetaM Expr
  | 0, _, _ => throwError "contract_map_check: too long a path"
  | depth + 1, asks, known => do
    let closed (e : Expr) : Bool := (collectFVars {} e).fvarIds.all known.contains
    if asks.isEmpty then return ← last known
    for (a, i) in asks.zipIdx do
      let rest := asks.eraseIdx i
      let guardOn (p : Expr) : MetaM Expr := do
        -- (stack entries have no decidable equality: the parameters under two names)
        if let some (α, x, y) := p.eq? then
          if (α.isConstOf ``Value || α.isAppOfArity ``Array 1 && α.appArg!.isConstOf ``Value) && x.isFVar then
            if y.isFVar || y.isAppOf ``Prod.fst then return ← compile T last depth rest known
        let b ← mkDecide p
        let k ← withLocalDeclD `u (mkConst ``Unit) fun u => do mkLambdaFVars #[u] (← compile T last depth rest known)
        return mkApp3 (mkConst ``Res.guard) T b k
      match a with
      | .holds p =>
        let p := p.consumeMData
        if p.isAppOfArity ``And 2 then
          return ← compile T last depth (asks.take i ++ [.holds (p.getArg! 0), .holds (p.getArg! 1)] ++ asks.drop (i + 1)) known
        -- what an instruction gave: run again
        if p.isAppOfArity ``Framed.Found 3 then
          unless closed (p.getArg! 1) do continue
          let some (ty, outs) := (p.getArg! 2).listLit? | continue
          let l ← mkAppM ``List #[ty]
          let k ← withLocalDeclD `l l fun x => do
            let is ← outs.zipIdx.mapM fun (o, j) => return Ask.is o (← mkAppM ``getElem! #[x, mkNatLit j])
            let b ← mkDecide (← mkEq (← mkAppM ``List.length #[x]) (mkNatLit outs.length))
            let k ← withLocalDeclD `u (mkConst ``Unit) fun u => do
              mkLambdaFVars #[u] (← compile T last depth (is ++ rest) (known.push x.fvarId!))
            mkLambdaFVars #[x] (mkApp3 (mkConst ``Res.guard) T b k)
          return ← mkAppOptM ``Res.bind #[T, l, ← mkAppM ``give #[p.getArg! 0, p.getArg! 1], k]
        if p.isAppOfArity ``Layout.MsgAddrOk 2 then
          if closed p then
            return ← guardOn (← mkEq (← mkAppM ``anyAddrOf #[p.getArg! 0, p.getArg! 1]) (← mkAppM ``Option.some #[p.getArg! 1]))
          continue
        if let some (_, x, y) := p.eq? then
          if x == y then return ← compile T last depth rest known
        let p ← if p.isAppOfArity ``Layout.Addr.Ok 1 then pure ((← unfoldDefinition? p).getD p) else pure p
        if closed p then return ← guardOn p
        if let some (_, x, y) := p.eq? then
          if closed x then return ← compile T last depth (asks.set i (.is y x)) known
          if closed y then return ← compile T last depth (asks.set i (.is x y)) known
      | .is pat val =>
        unless closed val do continue
        let pat := pat.consumeMData
        -- (a stack entry has no decidable equality: by its constructor)
        let entry := (← whnfR (← inferType pat)).isConstOf ``Value
        if entry && pat.isConstOf ``Value.null then return ← guardOn (← mkEq (← mkAppM ``isNull #[val]) (mkConst ``Bool.true))
        if closed pat && !(entry && (peel? pat).isSome) then return ← guardOn (← mkEq pat val)
        if pat.isFVar then
          let k ← mkLambdaFVars #[pat] (← compile T last depth rest (known.push pat.fvarId!))
          return mkApp k val
        let step (o : Expr) (sub : Expr) : MetaM Expr := do
          let ty ← inferType sub
          let k ← withLocalDeclD `y ty fun y => do
            mkLambdaFVars #[y] (← compile T last depth (.is sub y :: rest) (known.push y.fvarId!))
          mkAppOptM ``Res.bind #[T, ty, o, k]
        if let some (f, sub) := peel? pat then return ← step (← mkAppM f #[val]) sub
        if pat.isAppOfArity ``Option.some 2 then return ← step val pat.appArg!
        if pat.isAppOfArity ``Slice.mk 3 then
          let proj (f : Name) : MetaM Expr := mkAppM f #[val]
          return ← compile T last depth ([.is (pat.getArg! 0) (← proj ``Slice.cell), .is (pat.getArg! 1) (← proj ``Slice.bitPos),
            .is (pat.getArg! 2) (← proj ``Slice.refPos)] ++ rest) known
        if (← whnfR (← inferType pat)).isAppOfArity ``Array 1 then
          let ps := (appended pat).toList
          if ps.length > 1 || [``natToBits, ``twosBits, ``Layout.Addr.bits, ``List.toArray].any ps.head!.isAppOf then
            return ← compile T last depth (asks.set i (.parts ps val)) known
        -- the data by its description
        if (← inferType pat).isConstOf ``Cell then
          let fvs := (collectFVars {} pat).fvarIds.filter (!known.contains ·)
          if let #[d] := fvs then
            if let some v ← readData? pat val d then
              let k ← mkLambdaFVars #[mkFVar d] (← compile T last depth (.is pat val :: rest) (known.push d))
              return mkApp k v
      | .parts ps val =>
        unless closed val do continue
        let p :: more := ps | return ← guardOn (← mkEq (← mkAppM ``Array.size #[val]) (mkNatLit 0))
        -- the first part of the length `n`, what it says of the bits, the condition that it is there
        let cut (n : Expr) (is : List Ask) (ok : Expr) : MetaM Expr := do
          let left ← mkAppM ``Array.extract #[val, n, ← mkAppM ``Array.size #[val]]
          let p ← mkAppM ``And #[← mkAppM ``LE.le #[n, ← mkAppM ``Array.size #[val]], ok]
          let b ← mkDecide p
          let k ← withLocalDeclD `u (mkConst ``Unit) fun u => do
            mkLambdaFVars #[u] (← compile T last depth (is ++ [.parts more left] ++ rest) known)
          return mkApp3 (mkConst ``Res.guard) T b k
        let yes := mkConst ``True
        let front (n : Expr) : MetaM Expr := mkAppM ``Array.extract #[val, mkNatLit 0, n]
        if p.isFVar && !known.contains p.fvarId! then
          if more.isEmpty then return ← compile T last depth (.is p val :: rest) known
          -- its length by another condition, or that of an address
          let mut n? : Option Expr := none
          let mut addr? : Option Expr := none
          for a in rest do
            let eq? : Option (Expr × Expr) := match a with
              | .holds q => (q.eq?).map fun (_, x, y) => (x, y)
              | .is x y => some (x, y)
              | _ => none
            if let some (x, y) := eq? then
              if x.isAppOfArity ``Array.size 2 && x.appArg! == p && closed y then n? := some y
            if let .holds q := a then
              if q.isAppOfArity ``Layout.MsgAddrOk 2 && q.appArg! == p && closed (q.getArg! 0) then addr? := some (q.getArg! 0)
          if let some n := n? then return ← cut n [.is p (← front n)] yes
          if let some gv := addr? then
            let k ← withLocalDeclD `y (← inferType p) fun y => do
              let left ← mkAppM ``Array.extract #[val, ← mkAppM ``Array.size #[y], ← mkAppM ``Array.size #[val]]
              mkLambdaFVars #[y] (← compile T last depth (.is p y :: .parts more left :: rest) (known.push y.fvarId!))
            return ← mkAppOptM ``Res.bind #[T, ← inferType p, ← mkAppM ``anyAddrOf #[gv, val], k]
          continue
        if let some l := litArray? p then
          let is ← l.zipIdx.mapM fun (x, k) => do return Ask.is x (← mkAppM ``getElem! #[val, mkNatLit k])
          return ← cut (mkNatLit l.length) is yes
        if p.isAppOfArity ``natToBits 2 && closed (p.getArg! 1) then
          return ← cut (p.getArg! 1) [.is (p.getArg! 0) (← mkAppM ``bitsToNat #[← front (p.getArg! 1)])] yes
        if p.isAppOfArity ``twosBits 2 && closed (p.getArg! 1) then
          return ← cut (p.getArg! 1) [.is (p.getArg! 0) (← mkAppM ``bitsToIntSignedTwos #[← front (p.getArg! 1)])] yes
        if p.isAppOfArity ``Layout.Addr.bits 1 then
          let tag ← mkEq (← front (mkNatLit 3)) (toExpr #[true, false, false])
          return ← cut (mkNatLit 267) [.is p.appArg! (← mkAppM ``addrOf #[val])] tag
        if closed p then
          let n ← mkAppM ``Array.size #[p]
          return ← cut n [] (← mkEq (← front n) p)
    return mkApp (mkConst ``Res.unknown) T

/-- The end of a path of type `type` (`∀ (inputs) (variables, conditions), outcome`, `np` inputs) as a function of
the tuple of the arguments of its predicate; `loopOf`: the function of a loop. -/
def endFun (kind : LeafKind) (type : Expr) (np nb nargs : Nat) (T : Expr) (loopOf : Name → MetaM Expr) : MetaM Expr :=
  withLocalDeclD `t T fun t => do
  forallBoundedTelescope type (some (np + nb)) fun fs body => forallTelescope body fun es concl => do
    let args := concl.getAppArgs
    let pats := args.extract 0 nargs
    let vals ← parts t nargs
    let mut asks : List Ask := (pats.zip vals).toList.map fun (p, v) => .is p v
    for f in fs do
      let ty ← instantiateMVars (← inferType f)
      if ← isProp ty then asks := asks ++ [.holds ty]
    let isCall := kind matches .call _ | .again
    unless isCall do
      for e in es do
        let ty ← inferType e
        if ← isProp ty then asks := asks ++ [.holds ty]
    let last (known : Array FVarId) : MetaM Expr := do
      let closed (e : Expr) : Bool := (collectFVars {} e).fvarIds.all known.contains
      let unknown := mkApp (mkConst ``Res.unknown) T
      match kind with
      | .commit =>
        let out := args.extract nargs args.size
        unless out.all closed do return unknown
        return mkAppN (mkConst ``Res.done) (#[T] ++ out)
      | .call _ | .again =>
        let h ← inferType es[3]!
        let args' := h.getAppArgs.extract 0 (h.getAppNumArgs - 3)
        unless args'.all closed do return unknown
        let tup ← mkTuple args'
        match kind with
        | .call n => return mkApp2 (mkConst ``Res.many) T (mkApp (← loopOf n) tup)
        | _ => return mkApp2 (mkConst ``Res.again) T tup
      | _ => return unknown
    mkLambdaFVars #[t] (← compile T last 10000 asks #[t.fvarId!])

/-- The function of the loop `name` on the tuple of its arguments: the outcomes it may end with. -/
def loopFun (loops : Array (MapNode × Array MapPath)) : (depth : Nat) → Name → MetaM Expr
  | 0, _ => throwError "contract_map_check: loops too deep"
  | depth + 1, name => do
    let some (node, ends) := loops.find? (·.1.name == name) | throwError "contract_map_check: no loop {name}"
    let nargs := node.nparams + node.nidx
    let tys ← forallBoundedTelescope (← getConstInfo name).type (some nargs) fun xs _ => xs.mapM inferType
    let T ← tupleTy tys
    let mut fs := #[]
    for p in ends do
      if p.kind == .fail then continue
      fs := fs.push (← endFun p.kind p.type node.nparams p.binders.size nargs T (loopFun loops depth))
    let list ← mkListLit (← mkArrow T (mkApp (mkConst ``Res) T)) fs.toList
    withLocalDeclD `t T fun t => do
      mkLambdaFVars #[t] (mkApp4 (mkConst ``runLoop) T list (mkNatLit 1000) t)

/-- The function of the paths of `run`: of the tuple of its inputs, the outcomes of the paths whose conditions
hold, by the number of the path. -/
def pathsFun (run : MapRun) : MetaM Expr := do
  let loops ← Report.loopRuns run
  let np := run.params.size
  let tys ← forallBoundedTelescope (← getConstInfo run.path).type (some np) fun xs _ => xs.mapM inferType
  let T ← tupleTy tys
  let mut fs := #[]
  let mut i := 0
  for p in run.paths do
    if p.kind == .fail then continue
    i := i + 1
    let f ← endFun p.kind p.type np p.binders.size np T (loopFun loops 100)
    fs := fs.push (← mkAppM ``Prod.mk #[mkNatLit i, f])
  let elt ← mkAppM ``Prod #[mkConst ``Nat, ← mkArrow T (mkApp (mkConst ``Res) T)]
  withLocalDeclD `t T fun t => do
    mkLambdaFVars #[t] (mkApp3 (mkConst ``runPaths) T (← mkListLit elt fs.toList) t)

end TvmLean.Check.Conc

/-! ## The runs -/

namespace TvmLean.Check.Conc

/-- One run: the message, the data, the environment. -/
structure Case where
  env : Tx.Env
  data : Cell
  params : Array Value
  note : String := ""

/-- The run of `code` on a case: the exit code and the state it ends in. -/
def Case.run (code : Cell) (c : Case) : Int × VmState :=
  let (gl, gm, gc) : Int × Int × Int := if c.env.kind == .external then (0, 1000000, 10000) else (1000000, 1000000, 0)
  let st := start code c.data c.env.stack (.tuple c.params) gl gm gc c.env.gv #[] 512 none #[]
  match VmState.run 100000 st with
  | .halt ec st => (ec, st)
  | .continue st => (0, st)

/-- A generator of numbers (a linear congruential one: the same cases for the same seed). -/
abbrev Gen := StateM Nat

def next (n : Nat) : Gen Nat := do
  let s ← get
  let s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  set s
  return (s / 2 ^ 24) % (max n 1)

def pick {α : Type} [Inhabited α] (a : Array α) : Gen α := return a[← next a.size]!

def bitsOf (n k : Nat) : BitString := (Array.range k).map fun i => n.testBit (k - 1 - i)

def randBits (k : Nat) : Gen BitString := do
  let mut b := #[]
  for _ in [0:k] do b := b.push ((← next 2) == 1)
  return b

/-- A standard address: workchain 0, any hash. -/
def randAddr : Gen BitString := return #[true, false, false] ++ bitsOf 0 8 ++ (← randBits 256)

/-- An amount as `Grams`. -/
def randCoins : Gen BitString := do
  let n ← next 5
  let v ← randBits (8 * n)
  return bitsOf n 4 ++ v

/-- The standard addresses that stand in the bits `b`. -/
def addrsIn (b : BitString) : Array BitString := Id.run do
  let mut out := #[]
  for p in [0:b.size] do
    if p + 267 ≤ b.size && b.extract p (p + 11) == #[true, false, false] ++ bitsOf 0 8 then
      out := out.push (b.extract p (p + 267))
  return out

/-- A body: an opcode the map compares with (`ops`), or any, then fields of the usual kinds. -/
def randBody (ops : Array Nat) (addrs : Array BitString) : Gen Cell := do
  let mut b : BitString := #[]
  if (← next 10) != 0 then
    -- also opcodes the map does not have: a path it lacks is found by them
    match ← next 6 with
    | 0 => b ← randBits 32
    | 1 => b := bitsOf (← next 16) 32
    | _ => if ops.isEmpty then b ← randBits 32 else b := bitsOf (← pick ops) 32
    for _ in [0:← next 4] do
      let f ← match ← next 6 with
        | 0 => randBits 32
        | 1 => randBits 64
        | 2 => randCoins
        | 3 => randBits (← next 40)
        | _ => if addrs.isEmpty || (← next 2) == 0 then randAddr else pick addrs
      b := b ++ f
  let mut refs := #[]
  for _ in [0:(← next 5) / 2] do refs := refs.push (Cell.mkOrdinary (← randBits (← next 100)) #[])
  return Cell.mkOrdinary (b.extract 0 (min b.size 1023)) refs

/-- The parameters `c7[0]` of a run of `code` in the environment `e`, as many as its global version has (`Env.Params`). -/
def paramsOf (e : Tx.Env) (code : Cell) : Array Value :=
  let n (x : Nat) : Value := .int (.num (Int.ofNat x))
  let base : Array Value := #[n 0x076ef1ea, n 0, n 0, n e.now, n e.blockLt, n e.lt, n 12345, Tx.balanceTuple e.balance e.balanceExtra,
    .slice (Slice.ofCell e.myAddr), .cell e.configRoot]
  let v4 := #[.cell code, Tx.balanceTuple e.value e.valueExtra, n e.storageFees, e.prevBlocks]
  let v6 := #[Value.null, n e.duePayment, .null]
  base ++ (if e.gv ≥ 4 then v4 else #[]) ++ (if e.gv ≥ 6 then v6 else #[]) ++ (if e.gv ≥ 11 then #[.tuple e.inMsgParams] else #[])

/-- The case of the message `msg` as the transaction reads it (`Tx.readInMsg`), if it does. -/
def caseOf (code msg data : Cell) (me : BitString) (val balance now gv : Nat) : Option Case := do
  let m ← Tx.readInMsg msg
  let my := Cell.mkOrdinary me
  let e : Tx.Env := {
    kind := if m.external then .external else .internal
    msg := msg
    info := m.info
    init := m.init
    body := m.body
    value := val
    balance := balance
    now := now
    blockLt := 1000000
    lt := 1000001
    addr := me.extract 11 267
    myAddr := my
    myAddrExact := my
    configRoot := Cell.empty
    gv := gv }
  return { env := e, data, params := paramsOf e code }

/-- The bits or references of the cell `c` changed a little. -/
def mutate (c : Cell) : Gen Cell := do
  match ← next 5 with
  | 0 | 1 =>
    if c.bits.isEmpty then return c
    let i ← next c.bits.size
    return Cell.mkOrdinary (c.bits.set! i (!c.bits[i]!)) c.refs
  | 2 => return Cell.mkOrdinary (c.bits.extract 0 (← next (c.bits.size + 1))) c.refs
  | 3 => return Cell.mkOrdinary c.bits c.refs.pop
  | _ => return Cell.mkOrdinary (c.bits.push true) c.refs

/-- An internal message: a body of `bodies` (as it is, or changed a little) or a random one, from an address of the data or of
`addrs`, or any. -/
def internalCase (code : Cell) (ops : Array Nat) (datas bodies : Array Cell) (addrs : Array BitString) (nows gvs : Array Nat) :
    Gen (Option Case) := do
  let data ← pick datas
  let own := addrsIn data.bits ++ addrs
  let src ← if own.isEmpty || (← next 2) == 0 then randAddr else pick own
  let me ← randAddr
  let bounced := (← next 12) == 0
  let val ← next 5000000000
  let now ← pick nows
  let bodyC ← if bodies.isEmpty || (← next 4) == 0 then randBody ops own else do
    let b ← pick bodies
    if (← next 4) == 0 then mutate b else pure b
  let vb := (natLenBits val + 7) / 8
  let head : BitString := #[false, true, true, bounced] ++ src ++ me ++ bitsOf vb 4 ++ bitsOf val (8 * vb) ++ #[false] ++
    bitsOf 0 4 ++ bitsOf 0 4 ++ bitsOf 1000000 64 ++ bitsOf now 32 ++ #[false]
  let inl := head.size + 1 + bodyC.bits.size ≤ 1023 && (← next 2) == 0
  let msg := if inl then Cell.mkOrdinary (head ++ #[false] ++ bodyC.bits) bodyC.refs else Cell.mkOrdinary (head ++ #[true]) #[bodyC]
  return caseOf code msg data me val (val + 1000000000) now (← pick gvs)

/-- An external message with the body `bodyC`. -/
def externalCase (code bodyC data : Cell) (now gv : Nat) : Gen (Option Case) := do
  let me ← randAddr
  let msg := Cell.mkOrdinary (#[true, false, false, false] ++ me ++ bitsOf 0 4 ++ #[false, true]) #[bodyC]
  return caseOf code msg data me 0 1000000000 now gv

/-- The body of an external message (`ext_in_msg_info$10`, no source, a standard destination, no
`StateInit`). -/
def bodyOfExternal (m : Cell) : Option Cell :=
  let len := bitsToNat (m.bits.extract 271 275)
  let p := 275 + 8 * len
  if m.bits.extract 0 7 != #[true, false, false, false, true, false, false] || m.bits[p]! then none
  else if m.bits[p + 1]! then m.refs[0]?
  else some (Cell.mkOrdinary (m.bits.extract (p + 2) m.bits.size) m.refs)

/-- What a check counts. -/
structure Tally where
  runs : Nat := 0
  committed : Nat := 0
  /-- By path: the runs that commit on it. -/
  paths : List (Nat × Nat) := []
  /-- Runs that do not commit but satisfy the conditions of a path (out of gas, a commit that fails). -/
  loose : Nat := 0
  /-- Committed runs with a path that cannot tell (`Out.unknown`), otherwise as they should be. -/
  unknown : Nat := 0
  bad : List String := []
  deriving Inhabited

/-- A run compared with the paths `f` gives for it. -/
def Tally.add (t : Tally) (code : Cell) (c : Case) (f : Case → List (Nat × Out)) : Tally := Id.run do
  let (ec, st) := c.run code
  let found := f c
  let mut t := { t with runs := t.runs + 1 }
  let sure := found.filterMap fun (i, o) => match o with | .final x a b => some (i, x, a, b) | .unknown => none
  let unsure := found.length - sure.length
  -- a loop over what came out of a dictionary: its ways out are known, its rounds are not (nothing says how many)
  let half := found.any fun (i, o) => match o with | .unknown => sure.any (·.1 == i) | .final .. => false
  if st.cstate.committed then
    t := { t with committed := t.committed + 1 }
    match sure with
    | [(i, x, a, b)] =>
      if x == ec && a == st.cstate.c4 && b == st.cstate.c5 then
        let k := ((t.paths.lookup i).getD 0) + 1
        t := { t with paths := (i, k) :: t.paths.filter (·.1 != i), unknown := t.unknown + (if unsure > 0 then 1 else 0) }
      else if half then t := { t with unknown := t.unknown + 1 }
      else t := { t with bad := s!"path {i}: another outcome (exit {x}, run {ec}; c4 {a == st.cstate.c4}, c5 {b == st.cstate.c5}) {c.note}" :: t.bad }
    -- (a path with a variable its equations do not give, as what came out of a dictionary: nothing to compare)
    | [] => if unsure > 0 then t := { t with unknown := t.unknown + 1 } else
        t := { t with bad := s!"a run that commits (exit {ec}) on no path {c.note}" :: t.bad }
    | l => t := { t with bad := s!"a run that commits on {l.length} paths {l.map (·.1)} {c.note}" :: t.bad }
  else if !sure.isEmpty then t := { t with loose := t.loose + 1 }
  return t

end TvmLean.Check.Conc

namespace TvmLean.Check.Conc

open Lean Meta Elab Command Report

/-- The input `n` of a map (`tools/contract-map`) of the environment `e`, the data `d` and the parameters `ps`. -/
def inputOf (e d ps : Expr) (n : Name) : MetaM Expr := do
  let info ← mkAppM ``Tx.Env.info #[e]
  let hdr ← mkAppM ``Tx.IntMsgInfo.value #[info]
  match n with
  | `data => return d
  | `params => return ps
  | `valueHdr => mkAppM ``Tx.Currencies.grams #[hdr]
  | `extraHdr => mkAppM ``Tx.Currencies.extra #[hdr]
  | `canonicalHdr => mkAppM ``Tx.Currencies.gramsCanonical #[hdr]
  | n =>
    if (← getEnv).contains (``Tx.IntMsgInfo ++ n) && n != `value then mkAppM (``Tx.IntMsgInfo ++ n) #[info]
    else if (← getEnv).contains (``Tx.Env ++ n) then mkAppM (``Tx.Env ++ n) #[e]
    else throwError "contract_map_check: the input {n} of the map is not of the environment"

/-- `pathsFun` of the environment, the data and the parameters. -/
def envPathsFun (run : MapRun) : MetaM Expr := do
  let f ← pathsFun run
  withLocalDeclD `e (mkConst ``Tx.Env) fun e => do
    withLocalDeclD `d (← mkAppM ``Option #[mkConst ``Cell]) fun d => do
      withLocalDeclD `ps (← mkAppM ``Array #[mkConst ``Value]) fun ps => do
        mkLambdaFVars #[e, d, ps] (mkApp f (← mkTuple (← run.params.mapM (inputOf e d ps))))

unsafe def evalPathsUnsafe (e : Expr) : MetaM (Tx.Env → Option Cell → Array Value → List (Nat × Out)) := do
  let out ← mkAppM ``List #[← mkAppM ``Prod #[mkConst ``Nat, mkConst ``Out]]
  let ty ← mkArrow (mkConst ``Tx.Env) (← mkArrow (← mkAppM ``Option #[mkConst ``Cell]) (← mkArrow (← mkAppM ``Array #[mkConst ``Value]) out))
  evalExpr (Tx.Env → Option Cell → Array Value → List (Nat × Out)) ty e (safety := .unsafe)

/-- `envPathsFun` compiled. -/
@[implemented_by evalPathsUnsafe] opaque evalPaths (e : Expr) : MetaM (Tx.Env → Option Cell → Array Value → List (Nat × Out))

/-- The bytes of a hexadecimal string. -/
def hexBytes (s : String) : ByteArray := Id.run do
  let d (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87
  let cs := s.toList.toArray
  let mut out := ByteArray.empty
  for i in [0:cs.size / 2] do out := out.push (UInt8.ofNat (16 * d cs[2 * i]! + d cs[2 * i + 1]!))
  return out

/-- The first root of a BOC in hexadecimal. -/
def cellOfHex (s : String) : Except String Cell :=
  match stdBocDeserializeMulti (hexBytes s) with
  | .ok roots => match roots[0]? with | some c => .ok c | none => .error "an empty BOC"
  | .error _ => .error "not a BOC"

/-- The opcodes the conditions of a map compare the body with: literals of 32 bits. -/
def opsIn : (depth : Nat) → Json → Array Nat → Array Nat
  | 0, _, out => out
  | d + 1, .arr xs, out =>
    match xs with
    | #[.str "lit", .str s] =>
      if s.length == 32 then
        let n := s.foldl (fun a c => 2 * a + (if c == '1' then 1 else 0)) 0
        if out.contains n then out else out.push n
      else out
    | #[.str "=", .arr #[.str "f", .str "body", .str "0", .str "u", _], .arr #[.str "n", n]] =>
      match n.getNat?.toOption with
      | some n => if out.contains n then out else out.push n
      | none => out
    | _ => xs.foldl (fun out x => opsIn d x out) out
  | d + 1, .obj kvs, out => kvs.foldl (fun out k v => if k == "outcome" then out else opsIn d v out) out
  | _, _, out => out

/-- `#contract_map_check code "json"`: the maps of the module for messages against runs of `code`. The JSON: `n` cases of
each map, `seed`, `data` (BOCs in hexadecimal: the data to run from), `messages` (external messages whose bodies are used,
as they are and changed a little), `now` (times). Fails if a run that commits is not on exactly one path with its outcome. -/
elab "#contract_map_check " codeId:ident spec:str : command => liftTermElabM do
  let j ← ofExcept (Json.parse spec.getString)
  let nat (k : String) (d : Nat) : Nat := ((j.getObjVal? k).toOption.bind (·.getNat?.toOption)).getD d
  let strs (k : String) : Array String :=
    (((j.getObjVal? k).toOption.bind (·.getArr?.toOption)).getD #[]).filterMap (·.getStr?.toOption)
  let datas ← (strs "data").mapM fun s => ofExcept (cellOfHex s)
  let bodies ← (strs "messages").mapM fun s => do
    let some b := bodyOfExternal (← ofExcept (cellOfHex s)) | throwError "contract_map_check: a message it does not read"
    return b
  let inBodies ← (strs "bodies").mapM fun s => ofExcept (cellOfHex s)
  let addrs ← (strs "addresses").mapM fun s => do
    return #[true, false, false] ++ bitsOf 0 8 ++ (← ofExcept (cellOfHex s)).bits.extract 0 256
  let nows := ((((j.getObjVal? "now").toOption.bind (·.getArr?.toOption)).getD #[]).filterMap (·.getNat?.toOption)).push 1700000000
  let code ← Exec.evalCell (mkConst (← resolveGlobalConstNoOverload codeId))
  for run in mapExt.getState (← getEnv) do
    let kind := run.ns.getString!
    unless ["ext", "extOld", "int", "intOld"].contains kind do continue
    let ext := kind.startsWith "ext"
    let gvs := if kind.endsWith "Old" then #[0, 1, 2, 3] else #[4, 8, 9, 11, 12, 13, 14, 16]
    let e ← instantiateMVars (← envPathsFun run)
    let f ← evalPaths e
    let ops := opsIn 200 (← runJson run) #[]
    let mut t : Tally := {}
    let mut s := nat "seed" 1
    for i in [0:nat "n" 100] do
      let gen : Gen (Option Case) := do
        if ext then
          let b ← if bodies.isEmpty || (← next 8) == 0 then randBody ops #[] else pick bodies
          let b ← if (← next 3) == 0 then mutate b else pure b
          externalCase code b (← pick datas) (← pick nows) (← pick gvs)
        else internalCase code ops datas inBodies addrs nows gvs
      let (c?, s') := gen.run s
      s := s'
      let some c := c? | throwError "contract_map_check: a message made here that the transaction does not read"
      t := t.add code { c with note := s!"(case {i})" } fun c => f c.env (some c.data) c.params
    let m := m!"{kind}: {t.runs} runs, {t.committed} commit; by path: {(t.paths.toArray.qsort (·.1 < ·.1)).toList}; \
      runs that do not commit but meet a path's conditions: {t.loose}; runs whose path this check cannot decide: {t.unknown}"
    if t.bad.isEmpty then logInfo m
    else logError m!"{m}\n{t.bad.length} runs not as the map says:\n{"\n".intercalate (t.bad.take 10)}"

/-- `#contract_map_try code "cases.json" "out.json"`: the maps of the module against the runs that `tools/contract-map/cases.py` built out
of the conditions of their paths (`{"int": [{"path", "msg", "data", "me", "value", "balance", "now", "gv"}, ...], ...}`). The output: for each
case the path it was made for, whether the run commits, the paths whose conditions hold of it, and whether the one path
there is gives its outcome. Fails if a run that commits is not on exactly one path with its outcome. -/
elab "#contract_map_try " codeId:ident cases:str out:str : command => liftTermElabM do
  let j ← ofExcept (Json.parse (← IO.FS.readFile cases.getString))
  let code ← Exec.evalCell (mkConst (← resolveGlobalConstNoOverload codeId))
  let mut all : List (String × Json) := []
  for run in mapExt.getState (← getEnv) do
    let kind := run.ns.getString!
    let some cs := (j.getObjVal? kind).toOption.bind (·.getArr?.toOption) | continue
    if cs.isEmpty then continue
    let f ← evalPaths (← instantiateMVars (← envPathsFun run))
    let mut res : Array Json := #[]
    let mut hit : Std.HashSet Nat := {}
    let mut t : Tally := {}
    for c in cs do
      let str (k : String) : MetaM String := ofExcept (c.getObjValAs? String k)
      let nat (k : String) : MetaM Nat := ofExcept (c.getObjValAs? Nat k)
      let me : BitString := (← str "me").toList.toArray.map (· == '1')
      let path ← nat "path"
      let some k := caseOf code (← ofExcept (cellOfHex (← str "msg"))) (← ofExcept (cellOfHex (← str "data"))) me (← nat "value") (← nat "balance")
          (← nat "now") (← nat "gv") | throwError "contract_map_try: a message the transaction does not read"
      let g := fun c : Case => f c.env (some c.data) c.params
      let t' := t.add code { k with note := s!"(made for path {path})" } g
      let committed := decide (t'.committed > t.committed)
      let on := (g k).map (·.1)
      let same := t'.bad.length == t.bad.length
      if committed && same && on.contains path then hit := hit.insert path
      t := t'
      res := res.push (Json.mkObj [("path", toJson path), ("commits", toJson committed), ("on", toJson on), ("same", toJson same)])
    all := (kind, Json.arr res) :: all
    let m := m!"{kind}: {t.runs} runs made for the paths, {t.committed} commit; paths taken: {hit.toArray.qsort (· < ·)}"
    if t.bad.isEmpty then logInfo m
    else logError m!"{m}\n{t.bad.length} runs not as the map says:\n{"\n".intercalate (t.bad.take 10)}"
  IO.FS.writeFile out.getString (Json.mkObj all).compress

end TvmLean.Check.Conc
