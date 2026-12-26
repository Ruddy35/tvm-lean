import TvmLean.Proofs.Engine.Table
import TvmLean.Proofs.Check.FastStep
import TvmLean.Proofs.Fast.Run

/-!
# The engine: the search

Not trusted: it decodes the code (`buildCode`: a term `Code s` with the proofs of what the bits say, the facts of
`check_fast_step`), lets the kernel's evaluator compute what is left of a run (`run`), goes on at each fork and
hands over a proof term the kernel checks.
-/

namespace TvmLean.Engine

open Lean Meta Elab Tactic TvmLean Exec

theorem found_mk {idx : Int} {root : Cell} {n : Nat} {t : Slice} {u : Bool} (z : Bool) {key : BitString} {loads : List Cell}
    (hn : n ≤ 1023) (hkey : dictKeyBits? idx n u = some key) (hlook : dictLookupLoads root key = .ok (some t, loads)) :
    Found (.dictGetExec u false z) idx root n t := ⟨u, z, key, loads, rfl, hn, hkey, hlook⟩

/-- The cells that `dictLookupLoads` leaves are not computed: it compares each with the root, the whole code with itself. -/
theorem loads_of {root : Cell} {key : BitString} {r : Option Slice} {cells : Array Cell} (h : dictLookupWithCells (some root) key = .ok (r, cells)) :
    dictLookupLoads root key = .ok (r, (cells.filter (fun c => c != root)).toList) := by
  unfold dictLookupLoads; rw [h]

/-- Whether the search keeps a log, in the file that the environment variable `ENGINE_LOG` names. -/
def logging : BaseIO Bool := return (← IO.getEnv "ENGINE_LOG").isSome

def logLine (s : String) : IO Unit := do
  let some f ← IO.getEnv "ENGINE_LOG" | return
  let h ← IO.FS.Handle.mk f .append
  h.putStrLn s
  h.flush

/-- A line of the log; nothing is computed for it if there is none. -/
macro "trc " s:term:max : doElem => `(doElem| if (← logging) then logLine $s)

/-! What the search for the lists of `contract-check --standard` (`ENGINE_MASTERS`) looks at besides: at the instructions that check a signature or make the account pay for gas
the message did not bring, and at every state it comes to. For the log alone: the page says by it what an answer rests on beside its theorem (tools/contract-check/standard_rests.py). -/

/-- What is done before an instruction of `markOf?`, at every state (its goal), and where a state is met again, whose runs are not followed once more. What is kept of the way to a
state is put back by `save`, taken before the runs from it are followed. -/
structure Watch where
  mark : String → MetaM Unit
  state : Expr → MetaM Unit
  again : MetaM Unit
  save : MetaM (MetaM Unit)

initialize watch : IO.Ref (Option Watch) ← IO.mkRef none

/-- The marks of the instructions of `markOf?` that have run on the way to the state the search is at. -/
initialize marks : IO.Ref (Array String) ← IO.mkRef #[]

/-- `gas`: the account pays for more gas than the message brought TON for; `sign`: a signature is checked. -/
def markOf? : Instr → Option String
  | .tonEnvOp .accept | .tonEnvOp .setGasLimit => some "gas"
  | .cryptoOp .chkSignU | .cryptoOp .chkSignS => some "sign"
  | i => (Check.otherSignature? i).map fun _ => "sign"

/-- The mark of the instruction at the closed slice `s` of the code. -/
def markAt? (s : Expr) : MetaM (Option String) := do
  if s.hasFVar then return none
  match decodeCp0WithBits (← Check.codeValue s) with
  | .ok (i, _, _) => return markOf? i
  | _ => return none

theorem missing_mk {idx : Int} {root : Cell} {n : Nat} {u : Bool} (z : Bool) {key : BitString} {loads : List Cell}
    (hn : n ≤ 1023) (hkey : dictKeyBits? idx n u = some key) (hlook : dictLookupLoads root key = .ok (none, loads)) :
    Missing (.dictGetExec u false z) idx root n z := ⟨u, key, loads, rfl, hn, hkey, hlook⟩

/-- The pieces of code decoded, by their start and the key of the method where a piece jumps by it: constants of the environment of a
theorem. -/
initialize codeCache : IO.Ref (Std.HashMap (Expr × Option Int) (Expr × MadeLemmas)) ← IO.mkRef {}

/-- The constants of pieces that jump by the key of the method. -/
initialize keyedCode : IO.Ref NameSet ← IO.mkRef {}

/-- A constant of the environment for `v : ty`: the terms that name it stay small. -/
def auxDef (base : Name) (ty v : Expr) : MetaM Expr := do
  let name ← mkAuxDeclName base
  addDecl (.defnDecl { name, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe })
  return mkConst name

/-- `Dec` of the facts of a place. -/
def mkDec (s : Expr) (f : Check.CodeFacts) : Expr :=
  mkAppN (mkConst ``Dec.mk) #[s, f.instr, mkNatLit f.version, f.rest, f.bitsNe, f.verEq, f.dec]

structure BuildOpts where
  /-- The key of the method. -/
  key : Int := -1
  /-- A piece has at most so many instructions: a path may end before the next instruction that may leave the code,
  and the decoding is most of the time. -/
  max : Nat := 8

/-- An ordinary cell of the code as a slice. -/
def sliceOrd (t : Expr) : MetaM Expr := do
  let cell ← mkAppM ``Slice.cell #[t]
  let ord ← kernelEq (← mkAppM ``Cell.special #[cell]) (mkConst ``Bool.false)
  mkAppM ``And.intro #[ord, ← mkExpectedTypeHint (← mkEqRefl t) (← mkEq t (← mkAppM ``Slice.ofCell #[cell]))]

/-- The path of a constant of `cellCache` and `contCache`, for the log. -/
initialize cellPaths : IO.Ref (Std.HashMap Name Expr) ← IO.mkRef {}

/-- The constants made of the cells of continuations, by the terms the decoder gives. -/
initialize contCache : IO.Ref (Std.HashMap Expr (Expr × Expr × MadeLemmas)) ← IO.mkRef {}

/-- The code `t` of a `PUSHCONT` as the decoder gives it, `Slice.ofCell (Cell.mkOrdinary (bits read from the code) refs)`, of the value
`v`: as a cell of its own, a constant whose bits are written out, with the proof that it is `t`. The bits of a continuation in
a continuation would else be read again from those around it at every place. -/
def contCell? (t : Expr) (v : Slice) : MetaM (Option (Expr × Expr)) := do
  if let some (t', pf, made) := (← contCache.get)[t]? then if ← made.still then return some (t', pf)
  let (``Slice.ofCell, #[c]) := t.getAppFnArgs | return none
  let (``Cell.mkOrdinary, #[bits, refs]) := c.getAppFnArgs | return none
  let lit := toExpr v.cell.bits
  let h ← Check.timed "bits of a continuation" (Fast.fastRflProof (← mkEq bits lit))
  let cell ← auxDef `cont (mkConst ``Cell) (mkApp2 c.getAppFn lit refs)
  Check.cellValues.modify (·.insert cell ((← Check.defsHash cell), v.cell))
  let f ← withLocalDeclD `b (← inferType bits) fun b => do mkLambdaFVars #[b] (mkApp t.appFn! (mkApp2 c.getAppFn b refs))
  let t' := mkApp t.appFn! cell
  let pf ← mkExpectedTypeHint (← mkCongrArg f h) (← mkEq t t')
  cellPaths.modify (·.insert cell.constName! c)
  let made ← madeLemmas #[t', pf]
  contCache.modify (·.insert t (t', pf, made))
  return some (t', pf)

/-- The constants made of the cells of the code, by their paths. -/
initialize cellCache : IO.Ref (Std.HashMap Expr (Expr × MadeLemmas)) ← IO.mkRef {}

/-- An ordinary cell of the code, `root.refs[i]!.refs[j]!...`, as a constant equal to it by definition: its bits written out, its
references by their paths. Else every place of it would be read through the path from the root. -/
def cellAlias (c : Expr) : MetaM Expr := do
  if c.isConst || c.hasFVar then return c
  if let some (a, made) := (← cellCache.get)[c]? then if ← made.still then return a
  let v ← Check.timed "value of a cell" (Check.cellValue c)
  if v.special then return c
  let refs ← (List.range v.refs.size).mapM fun k => do
    mkAppOptM ``getElem! #[none, none, none, none, none, none, ← mkAppM ``Cell.refs #[c], mkNatLit k]
  let a ← auxDef `cell (mkConst ``Cell) (← mkAppM ``Cell.mkOrdinary #[toExpr v.bits, ← mkAppM ``List.toArray #[← mkListLit (mkConst ``Cell) refs]])
  Check.cellValues.modify (·.insert a ((← Check.defsHash a), v))
  let made ← madeLemmas #[a]
  cellCache.modify (·.insert c (a, made))
  cellPaths.modify (·.insert a.constName! c)
  return a

/-- The slice of the whole cell `c`, or a place of it, with the cell as `cellAlias` names it. -/
def sliceAlias (t : Expr) : MetaM Expr := do
  match t.getAppFnArgs with
  | (``Slice.ofCell, #[c]) => return mkApp t.appFn! (← cellAlias c)
  | (``Slice.mk, #[c, p, r]) => return mkApp3 t.getAppFn (← cellAlias c) p r
  | _ => return t

/-- The kind of an instruction that carries code: with the code and the proof of `SubKind.Is`; `v?` the instruction's value. -/
def subOf? (i : Expr) (v? : Option Instr := none) : MetaM (Option (Expr × Expr × Expr)) := do
  let k (n : Name) := mkConst n
  let ordC (c : Expr) : MetaM Expr := do kernelEq (← mkAppM ``Cell.special #[c]) (mkConst ``Bool.false)
  let sliceProof (t : Expr) : MetaM Expr := do
    let cell ← mkAppM ``Slice.cell #[t]
    mkAppM ``And.intro #[← ordC cell, ← mkExpectedTypeHint (← mkEqRefl t) (← mkEq t (← mkAppM ``Slice.ofCell #[cell]))]
  let refl (i : Expr) := mkEqRefl i
  let ref (c : Name) (t : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
    let t ← sliceAlias t
    let p ← mkAppM ``And.intro #[← sliceProof t, ← refl i]
    return some (k c, t, ← mkExpectedTypeHint p (← mkAppM ``SubKind.Is #[k c, i, t]))
  match i.getAppFnArgs with
  | (``Instr.pushCont, #[t]) =>
    if let some (.pushCont v) := v? then
      if let some (t', h) ← contCell? t v then
        return some (k ``SubKind.pushCont, t', ← mkExpectedTypeHint (← mkCongrArg i.appFn! h) (← mkAppM ``SubKind.Is #[k ``SubKind.pushCont, i, t']))
    return some (k ``SubKind.pushCont, t, ← mkExpectedTypeHint (← refl i) (← mkAppM ``SubKind.Is #[k ``SubKind.pushCont, i, t]))
  | (``Instr.pushRefCont, #[c]) =>
    let c ← cellAlias c
    let t ← mkAppM ``Slice.ofCell #[c]
    let p ← mkAppM ``And.intro #[← ordC c, ← mkAppM ``And.intro #[← refl i, ← refl t]]
    let ty ← mkAppM ``SubKind.Is #[k ``SubKind.pushRefCont, i, t]
    let ex ← withLocalDeclD `c (mkConst ``Cell) fun x => do
      mkLambdaFVars #[x] (← mkAppM ``And #[← mkEq (← mkAppM ``Cell.special #[x]) (mkConst ``Bool.false),
        ← mkAppM ``And #[← mkEq i (← mkAppM ``Instr.pushRefCont #[x]), ← mkEq t (← mkAppM ``Slice.ofCell #[x])]])
    let p ← mkAppOptM ``Exists.intro #[none, some ex, c, p]
    return some (k ``SubKind.pushRefCont, t, ← mkExpectedTypeHint p ty)
  | (``Instr.ifref, #[t]) => ref ``SubKind.ifref t
  | (``Instr.ifnotref, #[t]) => ref ``SubKind.ifnotref t
  | (``Instr.ifjmpref, #[t]) => ref ``SubKind.ifjmpref t
  | (``Instr.ifnotjmpref, #[t]) => ref ``SubKind.ifnotjmpref t
  | (``Instr.callRef, #[t]) => ref ``SubKind.callref t
  | (``Instr.jmpRef, #[t]) => ref ``SubKind.jmpref t
  | (``Instr.ifrefElse, #[t]) => ref ``SubKind.ifrefElse t
  | (``Instr.ifelseRef, #[t]) => ref ``SubKind.ifelseRef t
  | _ => return none

/-- The number of instructions decoded and the milliseconds it took. -/
initialize builtInstrs : IO.Ref Nat ← IO.mkRef 0

/-- Whether an instruction may leave the code after it: the decoded piece ends with it. -/
def leaves (i : Expr) : Bool :=
  let l := #[``Instr.if_, ``Instr.ifnot, ``Instr.ifjmp, ``Instr.ifnotjmp, ``Instr.ifelse, ``Instr.ifret, ``Instr.ifnotret, ``Instr.ret, ``Instr.dictGet, ``Instr.dictGetMinMax, ``Instr.dictGetNear, ``Instr.nullSwapIf, ``Instr.nullSwapIfNot,
    ``Instr.nullSwapIf2, ``Instr.nullSwapIfNot2, ``Instr.sdBeginsConst,
    ``Instr.retAlt, ``Instr.execute, ``Instr.jmpx, ``Instr.while_, ``Instr.contExt, ``Instr.throw, ``Instr.callDict, ``Instr.callxArgs,
    ``Instr.until]
  match i.getAppFn.constName? with
  | some ``Instr.contExt => i.appArg!.getAppFn.constName? != some ``ContExtInstr.condSel
  | some ``Instr.throwAny => true
  | some n => l.contains n
  | none => true

/-- The piece of code from the closed slice `s` to the next instruction that may leave it, the code it carries and
the code after it not decoded; `dict` the dictionary on the stack (`DICTPUSHCONST`). -/
def buildCode (o : BuildOpts) (s : Expr) (dict : Option (Expr × Nat) := none) (left : Nat := o.max) (fuel : Nat := 10000) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "buildCode: a code too long"
  if left == 0 && dict.isNone then return mkApp (mkConst ``Code.unk) s
  if left == o.max then
    for k in [none, some o.key] do
      if let some (c, made) := (← codeCache.get)[(s, k)]? then if ← made.still then return c
  let ty := mkApp (mkConst ``Code) s
  let sv ← Check.timed "value" (Check.codeValue s)
  let r ← do
    if sv.bitsRemaining == 0 then
      let e ← Check.timed "end of a cell" (Check.endFacts s)
      match e.next with
      | none => mkAppM ``Code.ret #[s, ← mkAppM ``And.intro #[e.bits, e.refs]]
      | some (c, hpos, special) =>
        let h := mkAppN (mkConst ``JmpRef.mk) #[s, c, e.bits, e.refs, hpos, ← mkEqRefl c, special]
        let c ← cellAlias c
        let h := mkExpectedPropHint h (mkApp2 (mkConst ``JmpRef) s c)
        mkAppM ``Code.jmpref #[s, c, h, mkApp (mkConst ``Code.unk) (← mkAppM ``Slice.ofCell #[c])]
    else
      -- (what is known of the message is asked right before such an instruction: it is the first of its piece)
      if left < o.max && (← watch.get).isSome then if let .ok (i, _, _) := decodeCp0WithBits sv then
        if (markOf? i).isSome then return mkApp (mkConst ``Code.unk) s
      builtInstrs.modify (· + 1)
      let f ← Check.timed "instruction" (Check.codeFacts s)
      let h := mkDec s f
      let v := mkNatLit f.version
      let v? := match decodeCp0WithBits sv with | .ok (i, _, _) => some i | _ => none
      match ← Check.timed "code carried" (subOf? f.instr v?) with
      | some (k, t, hk) =>
        let body := mkApp (mkConst ``Code.unk) t
        let push := k.isConstOf ``SubKind.pushCont || k.isConstOf ``SubKind.pushRefCont
        let next ← if push then buildCode o f.rest none (left - 1) fuel else pure (mkApp (mkConst ``Code.unk) f.rest)
        pure (mkAppN (mkConst ``Code.sub) #[s, f.rest, t, f.instr, k, v, h, hk, body, next])
      | none =>
        let unk (t : Expr) := mkApp (mkConst ``Code.unk) t
        match f.instr.getAppFnArgs, dict with
        | (``Instr.ifrefElseRef, #[a, b]), _ =>
          let a ← sliceAlias a
          let b ← sliceAlias b
          let h := mkExpectedPropHint h (mkApp4 (mkConst ``Dec) s (mkApp2 (mkConst ``Instr.ifrefElseRef) a b) v f.rest)
          pure (mkAppN (mkConst ``Code.sub2) #[s, f.rest, a, b, v, h, ← sliceOrd a, ← sliceOrd b, unk a, unk b, unk f.rest])
        | (``Instr.tonEnvOp, #[.const ``TonEnvInstr.commit _]), _ =>
          pure (mkAppN (mkConst ``Code.commit) #[s, f.rest, v, h, ← buildCode o f.rest none (left - 1) fuel])
        | (``Instr.dictGetExec, #[u, d, z]), some (root, n) =>
          if d.isConstOf ``Bool.true then throwError "buildCode: DICTGETEXEC" else
          let uns := u.isConstOf ``Bool.true
          let rootV := Slice.ofCell (← Check.cellValue root)
          let some key := dictKeyBits? o.key n uns | throwError "buildCode: the key"
          let .ok (val?, loads) := dictLookupWithCells (some rootV.cell) key | throwError "buildCode: the dictionary of the methods"
          let keyE := toExpr key
          let hkey ← kernelEq (← mkAppM ``dictKeyBits? #[toExpr o.key, mkNatLit n, u]) (← mkAppM ``Option.some #[keyE])
          let look ← mkAppM ``dictLookupWithCells #[← mkAppM ``Option.some #[root], keyE, mkConst ``Cell.rejectSpecial]
          let (valE?, hlook) ← Check.timed "methods" (lookupFact root rootV.cell look val? loads)
          let hn ← decideProof (← mkAppM ``LE.le #[mkNatLit n, mkNatLit 1023])
          let idx := toExpr o.key
          match valE? with
          | some valE =>
            let hf ← mkAppM ``found_mk #[z, hn, hkey, hlook]
            let valE ← sliceAlias valE
            let hf ← mkExpectedTypeHint hf (← mkAppM ``Found #[f.instr, idx, root, mkNatLit n, valE])
            pure (mkAppN (mkConst ``Code.tab) #[s, f.rest, valE, f.instr, v, h, idx, root, mkNatLit n, hf, mkApp (mkConst ``Code.unk) valE])
          | none =>
            let hf ← mkExpectedTypeHint (← mkAppM ``missing_mk #[z, hn, hkey, hlook]) (← mkAppM ``Missing #[f.instr, idx, root, mkNatLit n, z])
            pure (mkAppN (mkConst ``Code.miss) #[s, f.rest, f.instr, v, h, idx, root, mkNatLit n, z, hf, mkApp (mkConst ``Code.unk) f.rest])
        | _, _ =>
          let dict' ← match f.instr.getAppFnArgs with
            | (``Instr.dictPushConst, #[d, n]) => do pure (some (d, ← Exec.evalNat n))
            | _ => pure none
          let next ← if leaves f.instr then pure (mkApp (mkConst ``Code.unk) f.rest) else buildCode o f.rest dict' (left - 1) fuel
          pure (mkAppN (mkConst ``Code.op) #[s, f.rest, f.instr, v, h, next])
  let c ← Check.timed "constant" (auxDef `code ty r)
  let old ← keyedCode.get
  let keyed := (r.find? fun e => e.isConst && (e.isConstOf ``Code.tab || e.isConstOf ``Code.miss || old.contains e.constName!)).isSome
  if keyed then keyedCode.modify (·.insert c.constName!)
  if left == o.max then
    let made ← Check.timed "lemmas named" (madeLemmas #[c])
    codeCache.modify (·.insert (s, if keyed then some o.key else none) (c, made))
  return c
where
  /-- The lookup in the dictionary, the cells written as subterms of it: each cell loaded is the one before or one under it (the whole code is under the
  dictionary: not looked through). -/
  lookupFact (root : Expr) (rootV : Cell) (look : Expr) (val? : Option Slice) (loads : Array Cell) : MetaM (Option Expr × Expr) := do
    let mut at' : Expr × Cell := (root, rootV)
    let mut met : Array (Expr × Cell) := #[]
    for c in loads do
      let some next ← under at' c 3 | throwError "buildCode: a cell not found"
      at' := next
      met := met.push next
    let cellE (c : Cell) : MetaM Expr := do
      for (e, v) in met.reverse do if v == c then return e
      let some (e, _) ← under at' c 3 | throwError "buildCode: a cell not found"
      return e
    let valE? ← val?.mapM fun val => do
      return mkApp3 (mkConst ``Slice.mk) (← cellE val.cell) (mkNatLit val.bitPos) (mkNatLit val.refPos)
    let loadsE ← mkArrayLit (mkConst ``Cell) (met.map (·.1)).toList
    let o ← match valE? with
      | some e => mkAppM ``Option.some #[e]
      | none => pure (mkApp (mkConst ``Option.none [0]) (mkConst ``Slice))
    let rhs ← mkAppOptM ``Except.ok #[mkConst ``Excno, none, ← mkAppM ``Prod.mk #[o, loadsE]]
    return (valE?, ← mkAppM ``loads_of #[← Check.timed "methods by the kernel" (kernelEq look rhs)])
  /-- The cell `c`: that of `e`, or one under it, `n` references down at most. -/
  under (e : Expr × Cell) (c : Cell) : Nat → MetaM (Option (Expr × Cell))
    | 0 => return none
    | n + 1 => do
      if e.2 == c then return some e
      for i in [0:e.2.refs.size] do
        if let some r ← under (← mkAppOptM ``getElem! #[none, none, none, none, none, none, ← mkAppM ``Cell.refs #[e.1], mkNatLit i], e.2.refs[i]!) c n then return some r
      return none

end TvmLean.Engine
