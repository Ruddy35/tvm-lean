import TvmLean.Proofs.Check.MapReport
import TvmLean.Proofs.DecEq

/-!
# Concrete runs against a behaviour map

The theorem of a map (TvmLean/Proofs/Check/Map.lean) says that every run that commits is on a path. This
module tests what the theorem does not say, and that the words mean what they should: `#contract_map_check`
runs the model on concrete messages and looks up which paths' conditions hold of them. Each path becomes a
function (`endFun`): it takes the inputs, computes the variables the equations of the path give
(`Except.ok rest`, the fields of the data), decides the conditions in turn, and gives the exit code, the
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
def ok? {α : Type} : Except Excno α → Option α | .ok x => some x | _ => none

/-- `n` bits of the cell `c` from `p`, as a number: a field of the data. -/
def field (c : Cell) (p n : Nat) : Nat := bitsToNat (c.bits.extract p (p + n))

end TvmLean.Check.Conc

namespace TvmLean.Check.Conc

open Lean Meta Report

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

/-- The value of the variable `d` of a structure that the data cell `pat` (`d.encode`) describes, read from
the cell `val`: its fields are the numbers `natToBits d.f n` stores. -/
def readData? (pat val : Expr) (d : FVarId) : MetaM (Option Expr) := do
  let pat ← unfoldData 32 pat
  unless pat.isAppOfArity ``Cell.mkOrdinary 2 do return none
  let segs ← segments {} 64 (pat.getArg! 0)
  let ty ← whnfR (← d.getType)
  let .const S _ := ty.getAppFn | return none
  unless isStructure (← getEnv) S do return none
  let mut found : Array (Name × Expr) := #[]
  let mut pos := 0
  for s in segs do
    let some n := s.len | return none
    if s.term.isAppOfArity ``natToBits 2 then
      let v := strip (s.term.getArg! 0)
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
        let b ← mkDecide p
        let k ← withLocalDeclD `u (mkConst ``Unit) fun u => do mkLambdaFVars #[u] (← compile T last depth rest known)
        return mkApp3 (mkConst ``Res.guard) T b k
      match a with
      | .holds p =>
        let p := p.consumeMData
        if p.isAppOfArity ``And 2 then
          return ← compile T last depth (asks.take i ++ [.holds (p.getArg! 0), .holds (p.getArg! 1)] ++ asks.drop (i + 1)) known
        if closed p then return ← guardOn p
        if let some (_, x, y) := p.eq? then
          if closed x then return ← compile T last depth (asks.set i (.is y x)) known
          if closed y then return ← compile T last depth (asks.set i (.is x y)) known
      | .is pat val =>
        unless closed val do continue
        let pat := pat.consumeMData
        if closed pat then return ← guardOn (← mkEq pat val)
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
        -- the data by its description
        if (← inferType pat).isConstOf ``Cell then
          let fvs := (collectFVars {} pat).fvarIds.filter (!known.contains ·)
          if let #[d] := fvs then
            if let some v ← readData? pat val d then
              let k ← mkLambdaFVars #[mkFVar d] (← compile T last depth (.is pat val :: rest) (known.push d))
              return mkApp k v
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
  let loops ← loopRuns run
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
  bal : Int
  val : Int
  msg : Cell
  body : Slice
  data : Cell
  c7 : Value
  gv : Nat
  note : String := ""

/-- The run of `code` on a case: the exit code and the state it ends in. -/
def Case.run (code : Cell) (ext : Bool) (c : Case) : Int × VmState :=
  let (gl, gm, gc) : Int × Int × Int := if ext then (0, 1000000, 10000) else (1000000, 1000000, 0)
  let st := start code c.data (computePhaseStack c.bal c.val c.msg c.body ext) c.c7 gl gm gc c.gv #[] 512 none #[]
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

/-- `c7` as the compute phase makes it (18 parameters), for the time and the sender. -/
def mkC7 (now : Nat) (src : BitString) (me : BitString) (bounced : Bool) (val bal : Int) : Value :=
  let n (x : Int) : Value := .int (.num x)
  let addr (b : BitString) : Value := .slice (Slice.ofCell (Cell.mkOrdinary b #[]))
  .tuple #[n 0x076ef1ea, n 0, n 0, n now, n 1000000, n 1000001, n 12345, .tuple #[n bal, .null], addr me, .null,
    .null, .tuple #[n val, .null], n 0, .null, .null, n 0, .null,
    .tuple #[n (-1), n (if bounced then -1 else 0), addr src, n 400000, n 1000000, n now, n val, n val, .null, .null]]

/-- An internal message. -/
def internalCase (ops : Array Nat) (datas : Array Cell) (nows gvs : Array Nat) : Gen Case := do
  let data ← pick datas
  let own := addrsIn data.bits
  let src ← if own.isEmpty || (← next 2) == 0 then randAddr else pick own
  let me ← randAddr
  let bounced := (← next 12) == 0
  let val ← next 5000000000
  let now ← pick nows
  let bodyC ← randBody ops own
  let vb := (natLenBits val + 7) / 8
  let head : BitString := #[false, true, true, bounced] ++ src ++ me ++ bitsOf vb 4 ++ bitsOf val (8 * vb) ++ #[false] ++
    bitsOf 0 4 ++ bitsOf 0 4 ++ bitsOf 1000000 64 ++ bitsOf now 32 ++ #[false]
  let inl := head.size + 1 + bodyC.bits.size ≤ 1023 && (← next 2) == 0
  let msg := if inl then Cell.mkOrdinary (head ++ #[false] ++ bodyC.bits) bodyC.refs else Cell.mkOrdinary (head ++ #[true]) #[bodyC]
  let body := if inl then { cell := msg, bitPos := head.size + 1, refPos := 0 } else Slice.ofCell bodyC
  return { bal := val + 1000000000, val, msg, body, data, c7 := mkC7 now src me bounced val (val + 1000000000),
           gv := ← pick gvs }

/-- An external message with the body `bodyC`. -/
def externalCase (bodyC : Cell) (data : Cell) (now gv : Nat) : Gen Case := do
  let me ← randAddr
  let msg := Cell.mkOrdinary (#[true, false, false, false] ++ me ++ bitsOf 0 4 ++ #[false, true]) #[bodyC]
  return { bal := 1000000000, val := 0, msg, body := Slice.ofCell bodyC, data,
           c7 := mkC7 now #[false, false] me false 0 1000000000, gv }

/-- The body of an external message (`ext_in_msg_info$10`, no source, a standard destination, no
`StateInit`). -/
def bodyOfExternal (m : Cell) : Option Cell :=
  let len := bitsToNat (m.bits.extract 271 275)
  let p := 275 + 8 * len
  if m.bits.extract 0 7 != #[true, false, false, false, true, false, false] || m.bits[p]! then none
  else if m.bits[p + 1]! then m.refs[0]?
  else some (Cell.mkOrdinary (m.bits.extract (p + 2) m.bits.size) m.refs)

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
def Tally.add (t : Tally) (code : Cell) (ext : Bool) (c : Case) (f : Case → List (Nat × Out)) : Tally := Id.run do
  let (ec, st) := c.run code ext
  let found := f c
  let mut t := { t with runs := t.runs + 1 }
  let sure := found.filterMap fun (i, o) => match o with | .final x a b => some (i, x, a, b) | .unknown => none
  let unsure := found.length - sure.length
  if st.cstate.committed then
    t := { t with committed := t.committed + 1 }
    match sure with
    | [(i, x, a, b)] =>
      if x == ec && a == st.cstate.c4 && b == st.cstate.c5 then
        let k := ((t.paths.lookup i).getD 0) + 1
        t := { t with paths := (i, k) :: t.paths.filter (·.1 != i), unknown := t.unknown + (if unsure > 0 then 1 else 0) }
      else t := { t with bad := s!"path {i}: another outcome (exit {x}, run {ec}; c4 {a == st.cstate.c4}, c5 {b == st.cstate.c5}) {c.note}" :: t.bad }
    | [] => t := { t with bad := s!"a run that commits (exit {ec}) on no path{if unsure > 0 then " it can tell" else ""} {c.note}" :: t.bad }
    | l => t := { t with bad := s!"a run that commits on {l.length} paths {l.map (·.1)} {c.note}" :: t.bad }
  else if !sure.isEmpty then t := { t with loose := t.loose + 1 }
  return t

end TvmLean.Check.Conc

namespace TvmLean.Check.Conc

open Lean Meta Elab Command Report

/-- The type of the function of the paths for a message. -/
abbrev MsgIn := Int × Int × Cell × Slice × Option Cell × Value × Nat × Unit

unsafe def evalPathsUnsafe (e : Expr) : MetaM (MsgIn → List (Nat × Out)) := do
  let ty ← mkArrow (← mkAppM ``Prod #[mkConst ``Int, ← mkAppM ``Prod #[mkConst ``Int, ← mkAppM ``Prod #[mkConst ``Cell,
    ← mkAppM ``Prod #[mkConst ``Slice, ← mkAppM ``Prod #[← mkAppM ``Option #[mkConst ``Cell],
      ← mkAppM ``Prod #[mkConst ``Value, ← mkAppM ``Prod #[mkConst ``Nat, mkConst ``Unit]]]]]]])
    (← mkAppM ``List #[← mkAppM ``Prod #[mkConst ``Nat, mkConst ``Out]])
  evalExpr (MsgIn → List (Nat × Out)) ty e (safety := .unsafe)

/-- `pathsFun` compiled. -/
@[implemented_by evalPathsUnsafe] opaque evalPaths (e : Expr) : MetaM (MsgIn → List (Nat × Out))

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

/-- The opcodes the words of a map compare the body with: `x{...}` of 32 bits. -/
def opsOf (j : Json) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for p in ((j.getObjVal? "paths").toOption.bind (·.getArr?.toOption)).getD #[] do
    for t in ((p.getObjVal? "trail").toOption.bind (·.getArr?.toOption)).getD #[] do
      let s := ((t.getObjVal? "text").toOption.bind (·.getStr?.toOption)).getD ""
      for q in (s.splitOn "x{").drop 1 do
        let h := (q.splitOn "}").headD ""
        if h.length == 8 then
          let n := bitsToNat ((hexBytes h).toList.toArray.flatMap fun b => bitsOf b.toNat 8)
          unless out.contains n do out := out.push n
  return out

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
  let nows := ((((j.getObjVal? "now").toOption.bind (·.getArr?.toOption)).getD #[]).filterMap (·.getNat?.toOption)).push 1700000000
  let code ← Exec.evalCell (mkConst (← resolveGlobalConstNoOverload codeId))
  for run in mapExt.getState (← getEnv) do
    let kind := run.ns.getString!
    unless ["ext", "extOld", "int", "intOld"].contains kind do continue
    let ext := kind.startsWith "ext"
    let gvs := if kind.endsWith "Old" then #[0, 1, 2, 3] else #[4, 8, 9, 11, 12, 13, 14, 16]
    let e ← instantiateMVars (← pathsFun run)
    let f ← evalPaths e
    let ops := opsOf (← runJson run)
    let mut t : Tally := {}
    let mut s := nat "seed" 1
    for i in [0:nat "n" 100] do
      let gen : Gen Case := do
        if ext then
          let b ← if bodies.isEmpty || (← next 8) == 0 then randBody ops #[] else pick bodies
          let b ← if (← next 3) == 0 then mutate b else pure b
          externalCase b (← pick datas) (← pick nows) (← pick gvs)
        else internalCase ops datas nows gvs
      let (c, s') := gen.run s
      s := s'
      t := t.add code ext { c with note := s!"(case {i})" } fun c => f (c.bal, c.val, c.msg, c.body, some c.data, c.c7, c.gv, ())
    let m := m!"{kind}: {t.runs} runs, {t.committed} commit; by path: {(t.paths.toArray.qsort (·.1 < ·.1)).toList}; \
      runs that do not commit but meet a path's conditions: {t.loose}; paths that could not tell: {t.unknown}"
    if t.bad.isEmpty then logInfo m
    else logError m!"{m}\n{t.bad.length} runs not as the map says:\n{"\n".intercalate (t.bad.take 10)}"

end TvmLean.Check.Conc
