import TvmLean.Proofs.Engine.Search
import TvmLean.Proofs.Engine.Kept
import TvmLean.Proofs.Engine.Counter
import TvmLean.Proofs.Engine.Reads
import TvmLean.Proofs.Engine.Fallback
import TvmLean.Proofs.Engine.EndLemmas

/-!
# The engine: a run of `contract-check` by the engine

`engine_case [hints]`: one statement `RunsKeep C P stack G` (or `RunsKeepActs`) as `ran_case` (TvmLean/Proofs/Check/Tactic.lean)
states and closes it, the runs by the search of the engine (`solve`).
-/

namespace TvmLean.Engine

open TvmLean Framed Check

/-- The property of the runs of `x` from that of its symbolic state. -/
theorem good_run {Γ : Ctx} {n : Nat} {s : SState} {x : VmState} (h : Later Γ (n + 1) s) (hs : x.stack = denStack s.stack)
    (hr : x.regs = s.regs) (hcc : x.cc = s.cc.den) (hcp : x.cp = 0) (hgv : x.globalVersion = Γ.gv) (hl : x.libraries = Γ.libs)
    (hm : x.maxLibraryLoads = Γ.mll) (hch : x.chainJumps = 0) (hR : x.librariesRefused = #[]) (hM : x.librariesMissed = #[])
    (hc : ∀ r : StepResult, r.state.cstate = x.cstate → Γ.P r) : Γ.P (VmState.runWith execInstr n x) :=
  h.good n (Nat.lt_succ_self n) x ⟨hs, hr, hcc, hcp, hgv, hl, hm, by rw [hch]; exact Nat.zero_le _, hc⟩ hR hM

theorem keeps_uncommitted {P : Option Cell → Prop} {st : VmState} (h : st.cstate.committed = false) (r : StepResult)
    (hr : r.state.cstate = st.cstate) : Keeps P r := fun hc => by rw [hr, h] at hc; cases hc

theorem keepsActs_uncommitted {P : Option Cell → Prop} {A : Cell → Cell → Prop} {st : VmState} (h : st.cstate.committed = false)
    (r : StepResult) (hr : r.state.cstate = st.cstate) : KeepsActs P A r := fun hc => by rw [hr, h] at hc; cases hc

open Lean Meta Elab Tactic Exec

/-- A value of the model as a symbolic one. -/
def symVal (v : Expr) (fuel : Nat := 100) : MetaM Expr := do
  let fuel + 1 := fuel | return mkApp (mkConst ``SVal.any) v
  let v ← whnfR v
  match v.getAppFnArgs with
  | (``Value.int, #[i]) =>
    let i ← whnfR i
    match i.getAppFnArgs with
    | (``IntVal.num, #[n]) => return mkApp (mkConst ``SVal.int) n
    | _ => return mkApp (mkConst ``SVal.any) v
  | (``Value.cell, #[c]) => return mkApp (mkConst ``SVal.cell) c
  | (``Value.slice, #[s]) =>
    return mkApp4 (mkConst ``SVal.slice) (← mkAppM ``Slice.cell #[s]) (← mkAppM ``Slice.bitPos #[s]) (mkNatLit 0) (← mkAppM ``Slice.refPos #[s])
  | (``Value.null, _) => return mkConst ``SVal.null
  | (``Value.tuple, #[a]) =>
    if let some l ← arrayElems? a then return mkApp (mkConst ``SVal.tuple) (← mkListLit (mkConst ``SVal) (← l.toList.mapM (symVal · fuel)))
    return mkApp (mkConst ``SVal.any) v
  | _ => return mkApp (mkConst ``SVal.any) v
where
  arrayElems? (a : Expr) : MetaM (Option (Array Expr)) := do
    match a.getAppFnArgs with
    | (``List.toArray, #[_, l]) => return (l.listLit?).map fun (_, l) => l.toArray
    | (``Array.mk, #[_, l]) => return (l.listLit?).map fun (_, l) => l.toArray
    | _ => return none

def stackElems (a : Expr) (fuel : Nat := 1000) : MetaM (Array Expr) := do
  let fuel + 1 := fuel | throwError "engine: the stack is not written out: {a}"
  match a.getAppFnArgs with
  | (``Array.push, #[_, s, v]) => return (← stackElems s fuel).push v
  | (``List.toArray, #[_, l]) =>
    let some (_, l) := l.listLit? | throwError "engine: the stack"
    return l.toArray
  | _ =>
    let a' ← whnfR a
    if a' != a then return ← stackElems a' fuel
    throwError "engine: the stack is not written out: {a}"

/-- What the rule `Tx.Guarded` a context `Γ` asks for is about: `k`, `F`, `M`, `D`, `S`, `T`, `K`, `B`, `e`, the data `old`. -/
def guard? (Γ : Expr) : Option (Array Expr) := do
  guard (Γ.isAppOf ``keepsActsCtx)
  let .lam _ _ (.lam _ _ b _) _ := Γ.getArg! 1 | none
  let (``And, #[a, r]) := b.headBeta.getAppFnArgs | none
  let a := a.headBeta
  let r := r.headBeta
  -- (with `Tx.CounterBy` beside it: `counter?`)
  let r := match r.getAppFnArgs with | (``And, #[x, y]) => if y.isAppOfArity ``Tx.CounterBy 10 then x else r | _ => r
  guard (a.isAppOfArity ``Acts 2 && a.appArg! == .bvar 0 && !a.appFn!.hasLooseBVars)
  guard (r.isAppOfArity ``Tx.Guarded 11 && r.appArg! == .bvar 0 && r.appFn!.appArg! == .bvar 1 && !r.appFn!.appFn!.hasLooseBVars)
  return #[a.appFn!.appArg!] ++ r.getAppArgs[0:9].toArray

/-- What the rule `Tx.CounterBy` beside `Tx.Guarded` is about: `s`, `w`, `q`, `w'`, `q'`, `W`. -/
def counter? (Γ : Expr) : Option (Array Expr) := do
  guard (Γ.isAppOf ``keepsActsCtx)
  let .lam _ _ (.lam _ _ b _) _ := Γ.getArg! 1 | none
  let (``And, #[_, r]) := b.headBeta.getAppFnArgs | none
  let (``And, #[_, y]) := r.headBeta.getAppFnArgs | none
  guard (y.isAppOfArity ``Tx.CounterBy 10 && !(y.getArg! 5).hasLooseBVars)
  return y.getAppArgs[0:6].toArray

/-- What the rules ask of the data that a loop keeps, beside `GuardData`'s lists: that they are an ordinary cell, with the counter also `Counts`. -/
def ofData (Γ : Expr) (a : Array Expr) : Expr := match counter? Γ with
  | some c => mkAppN (mkConst ``Counts) (c ++ #[a[8]!, a[9]!])
  | none => mkConst ``Ordinary

/-- An amount of the transaction itself (its balance, the value of the message), or a sum of a few: the same on every path. -/
def envAmount (e : Expr) (fuel : Nat := 2) : Bool :=
  match e.getAppFnArgs with
  | (``Int.ofNat, #[x]) => x.isFVar
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``HSub.hSub, #[_, _, _, _, a, b]) => match fuel with
    | 0 => false
    | fuel + 1 => envAmount a fuel && envAmount b fuel
  | _ => false

/-- For the rule `Tx.Guarded` a general state keeps what says whom the message is of: slices and cells, short numbers read (the operation, the flags), keys and hashes, the truth of comparisons of slices and of signatures; the balance and the value of the message, which a reserve is made of; amounts and counters are any. -/
def guardStays (v : Expr) : Bool :=
  let short (e : Expr) : Bool := match e.getAppFnArgs with
    | (``Int.ofNat, #[x]) => match x.getAppFnArgs with
      | (``bitsToNat, #[b]) => match b.getAppFnArgs with
        | (``Slice.readBits, #[_, n]) => (n.nat?.getD 1000) ≤ 32 || n.nat? == some 256
        | _ => false
      | (``cellHash, _) => true
      | _ => false
    | _ => false
  match v.getAppFnArgs with
  | (``SVal.int, #[n]) => short n || envAmount n
  | (``SVal.flag, #[p, _]) => (p.find? fun x => x.isAppOf ``BEq.beq || x.isAppOf ``chkSignU || x.isAppOf ``chkSignS || short x).isSome
  | (``SVal.tuple, _) => false
  | _ => true

/-- What the context `Γ` asks of the action list, if that is `SafeActs`, `Acts K` or `GuardActs S T K B e old` whatever the data are. -/
def actsPred? (Γ : Expr) : MetaM (Option Expr) := do
  if Γ.isAppOf ``keepsCtx then return some (mkConst ``SafeActs)
  if let some a := guard? Γ then
    -- `GuardActs`, unfolded
    let some A ← delta? (mkAppN (mkConst ``GuardActs) #[a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!]) | return none
    return some A
  unless Γ.isAppOf ``keepsActsCtx do return none
  let .lam _ _ (.lam _ _ b _) _ := Γ.getArg! 1 | return none
  let b := b.headBeta
  unless b.isAppOfArity ``Acts 2 && b.appArg! == .bvar 0 && !b.appFn!.hasLooseBVars do return none
  return some b.appFn!

/-- The kind of the transaction of the environment `e`, for the log. -/
def kindStr (e : Expr) : String :=
  if (e.getArg! 0).isConstOf ``Tx.MsgKind.internal then "int" else if (e.getArg! 0).isConstOf ``Tx.MsgKind.external then "ext" else "tt"

/-- The places of the file `ENGINE_FREE` (a line for each: the kind of the transaction, a tab, the place) for the environment `e?`. -/
def knownFree (e? : Option Expr) : MetaM (Std.HashSet String) := do
  let some f ← IO.getEnv "ENGINE_FREE" | return {}
  let some e := e? | return {}
  let mut out := {}
  for l in ← (try IO.FS.lines f catch _ => pure #[]) do
    if let [k, p] := l.splitOn "\t" then if k == kindStr e then out := out.insert p
  return out

/-- The current goal by the engine, what the search leaves by `S`; whether nothing is left. -/
def engineCore (S : Solver) : TacticM Bool := withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let r := t.appArg!
  let some (fuel, st) := (match r.getAppFnArgs with
    | (``VmState.runWith, #[_, f, s]) => some (f, s)
    | _ => none) | throwError "engine_run: not a run"
  let field (f : Name) : MetaM Expr := do
    projTerm (mkApp (mkConst (``VmState ++ f)) st)
  let gv ← field `globalVersion
  let mut lo := 0
  let mut hlo ← mkAppM ``Nat.zero_le #[gv]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    match d.type.getAppFnArgs with
    | (``LE.le, #[_, _, a, b]) => if b == gv then if let some k ← Meta.evalNat a |>.run then lo := k; hlo := d.toExpr
    | _ => pure ()
  let libs ← field `libraries
  let mll ← field `maxLibraryLoads
  let regs ← whnfCore (← field `regs)
  unless regs.isAppOfArity ``Regs.mk 7 do throwError "engine_run: the registers {regs}"
  let (Γ, hΓ, hcom) ← match t.getAppFnArgs with
    | (``Keeps, #[P, _]) => do
      let Γ := mkAppN (mkConst ``keepsCtx) #[P, gv, mkNatLit lo, libs, mll]
      pure (Γ, ← mkAppOptM ``keepsCtx_ok #[P, gv, mkNatLit lo, hlo, libs, mll], ← mkAppOptM ``keeps_uncommitted #[P, st])
    | (``KeepsActs, #[P, A, _]) => do
      let Γ := mkAppN (mkConst ``keepsActsCtx) #[P, A, gv, mkNatLit lo, libs, mll]
      pure (Γ, ← mkAppOptM ``keepsActsCtx_ok #[P, A, gv, mkNatLit lo, hlo, libs, mll], ← mkAppOptM ``keepsActs_uncommitted #[P, A, st])
    | _ => throwError "engine_run: the goal"
  -- the code
  let cc ← whnfR (← field `cc)
  let some code := (match cc.getAppFnArgs with | (``Continuation.ordinary, #[c, _, _, _]) => some c | _ => none) | throwError "engine_run: cc"
  let elems ← stackElems (← field `stack)
  let key ← match elems.back? with
    | some v => match (← symVal v).getAppFnArgs with
      | (``SVal.int, #[n]) => do
        let n ← kwhnf n
        match n.getAppFnArgs with
        | (``Int.ofNat, #[k]) => if let .lit (.natVal k) ← kwhnf k then pure (Int.ofNat k) else pure 0
        | (``Int.negSucc, #[k]) => if let .lit (.natVal k) ← kwhnf k then pure (Int.negSucc k) else pure 0
        | _ => pure 0
      | _ => pure 0
    | none => pure 0
  let t0 ← IO.monoMsNow
  let c := mkApp (mkConst ``Code.unk) code
  let stk ← mkListLit (mkConst ``SVal) (← elems.toList.reverse.mapM fun v => symVal v)
  let q (n : Int) := mkApp (mkConst ``SCont.quit) (toExpr n)
  let ccS := mkApp3 (mkConst ``SCont.code) code c (mkConst ``SRegs.none)
  let c7 ← stackElems regs.appArg!
  let c7 ← mkListLit (mkConst ``SVal) (← c7.toList.mapM fun v => symVal v)
  let c5 := if (regs.getArg! 5).isConstOf ``Cell.empty then mkConst ``emptyActs else regs.getArg! 5
  let s0 := mkAppN (mkConst ``SState.mk) #[stk, q 0, q 1, mkConst ``SCont.excQuit, ccS, regs.getArg! 4, c5, c7, ccS, mkNatLit 0]
  let n ← mkAppM ``Nat.succ #[fuel]
  let s0 ← normState s0
  segments.set 0
  decodeMs.set 0
  whnfMs.set 0
  omegaMs.set 0
  timers.set {}
  Check.partTimes.set {}
  loopFails.set {}
  -- the data that a loop keeps: the invariant itself, where nothing is asked of the actions that depends on the data
  let acts? ← actsPred? Γ
  let data? := acts?.map fun _ => match guard? Γ with
    | some a =>
      let q := .lam `c (mkConst ``Cell) (mkAppN (mkConst ``GuardData) #[ofData Γ a, a[1]!, a[2]!, a[3]!, a[8]!, a[9]!, .bvar 0]) .default
      (q, fun _ h => h)
    | none =>
      let q := .lam `c (mkConst ``Cell) (mkApp (Γ.getArg! 0) (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Cell) (.bvar 0))) .default
      let lem := if Γ.isAppOf ``keepsCtx then ``atEnd_data else ``atEndActs_data
      (q, fun c h => mkAppN (mkConst lem) (Γ.getAppArgs ++ #[c, h]))
  let roots := (← getLCtx).getFVarIds.foldl (·.insert ·) ({} : Std.HashSet FVarId)
  let anyData ← match data? with
    | some (q, _) => withLocalDeclD `c (mkConst ``Cell) fun c => return (← plainly? (q.beta #[c])).isSome
    | none => pure false
  let cx : Cx := { Γ, hΓ, n, key, anyData, read := S.read, prove := S.prove, terms := (guard? Γ).isSome, stays := if (guard? Γ).isSome then guardStays else fun _ => true, steps := engine.steps.get (← getOptions), data?, roots, acts := acts?.getD (mkConst ``SafeActs) }
  -- for any number of steps: a theorem of a state met here is one inside a loop too, where it is a variable
  let g0 ← mkFreshExprSyntheticOpaqueMVar (.forallE `steps (mkConst ``Nat) (mkApp3 (mkConst ``Later) Γ (.bvar 0) s0) .default)
  let (x, g1) ← g0.mvarId!.intro `steps
  -- of the time that is left a kind of transaction that is no internal message has a share
  let now ← IO.monoMsNow
  kindDeadline.set none
  if let some a := guard? Γ then
    if let some d := (← IO.getEnv "CONTRACT_CHECK_DEADLINE").bind (·.toNat?) then
      unless kindStr a[8]! == "int" do kindDeadline.set (some (now + (d - now) * 30 / 100))
  -- (for the tests: the milliseconds each kind has)
  if let some ms := (← IO.getEnv "ENGINE_KIND_MS").bind (·.toNat?) then kindDeadline.set (some (now + ms))
  let ok ← g1.withContext do solveAll S [{ goal := g1, cx := { cx with n := .fvar x }, kind := .later }] searchFuel
  let pf := mkApp g0 n
  let t2 ← IO.monoMsNow
  let rfl' (a : Expr) : MetaM Expr := mkEqRefl a
  let mut args := #[pf]
  for f in #[`stack, `regs, `cc, `cp, `globalVersion, `libraries, `maxLibraryLoads, `chainJumps, `librariesRefused, `librariesMissed] do
    args := args.push (← rfl' (← mkAppM (``VmState ++ f) #[st]))
  let h0 ← mkEqRefl (mkConst ``Bool.false)
  args := args.push (mkApp hcom h0)
  let pf := mkAppN (mkConst ``good_run) (#[Γ, fuel, s0, st] ++ args)
  let dec ← decodeMs.get
  trc s!"parts (ms, times): {(← timers.get).toList}"
  trc s!"decoding (ms, times): {((← Check.partTimes.get).toArray.qsort fun a b => a.2.2 > b.2.2).map fun (n, k, t) => (n, t / 1000000, k)}"
  trc s!"code {dec} ms ({← builtInstrs.get} instructions), search {t2 - t0 - dec} ms ({← whnfMs.get} of it evaluation, {← omegaMs.get} omega), {← segments.get} segments, {← S.hits.get} states met again"
  g.assign (← mkExpectedTypeHint pf t)
  replaceMainGoal []
  return ok

/-- Whether the log has the statements of the ends too (`ENGINE_GOALS`). -/
def goalsLogged : IO Bool := return (← IO.getEnv "ENGINE_GOALS").isSome

/-- `x` within `hb` heartbeats, those of `maxHeartbeats`, else `none`. -/
def bounded {α : Type} (hb : Nat) (x : MetaM α) : MetaM (Option α) := do
  let s ← saveState
  tryCatchRuntimeEx
    (do return some (← withCurrHeartbeats <| withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := hb * 1000 }) x))
    (fun _ => do s.restore; return none)

/-- `x`, and `h` of any exception of it, an interruption too (`try` passes those on). -/
def catchAll {α : Type} (x : TacticM α) (h : Exception → TacticM α) : TacticM α :=
  controlAt CoreM fun run => fun ctx s => tryCatch (m := EIO Exception) (run x ctx s) fun e => run (h e) ctx s

/-- `x` within `ms` milliseconds, else the report `over`. -/
def boundedTac (ms : UInt32) (x : TacticM (Option MessageData)) (over : MessageData) : TacticM (Option MessageData) := do
  let s ← saveState
  let tk ← IO.CancelToken.new
  let done ← IO.mkRef false
  discard <| IO.asTask (prio := .dedicated) do
    for _ in [0:(ms / 50).toNat] do
      IO.sleep 50
      if ← done.get then return
    tk.set
  catchAll
    (do
      let r ← withTheReader Core.Context (fun ctx => { ctx with cancelTk? := some tk }) x
      done.set true
      return r)
    fun e => do
      done.set true
      if ← tk.isSet then s.restore; return some over
      throw e

/-- An optional reference of a layout, its case known. -/
def fieldDefs : Array Name := #[``Layout.enc_dict_some, ``Layout.enc_dict_none, ``Layout.refs_dict_some, ``Layout.refs_dict_none]

/-- The equations of the definitions the rules use. -/
def ownDefs : Array Name := #[``fits_def, ``dictRef_def, ``dictRefs_def, ``storeMaybe_some, ``storeMaybe_none, ``storeMaybe_ite, ``storeSlice_def, ``storeB_def, ``finalize_def, ``stdAt_def,
  ``room_def, ``gramsLen_def, ``bytesLen_def, ``twosBits_def, ``trailing_def, ``wfNone_def, ``readBits_mk, ``toCellRemaining_mk] ++ fieldDefs

/-- The simplifier of the steps with the equations `names`. -/
def withOwn (S : Check.StepSimp) (names : Array Name) : MetaM Check.StepSimp := do
  let mut thms : SimpTheorems := {}
  for n in names do thms ← thms.addConst n
  return { S with ctx := S.ctx.setSimpTheorems (S.ctx.simpTheorems.push thms) }

/-- What stays of the data in the new data asked about last, for the log (`[masters]`). -/
initialize staysNow : IO.Ref Json ← IO.mkRef .null

/-- The new data asked about last, for the log. -/
initialize newDataNow : IO.Ref Expr ← IO.mkRef (.bvar 0)

/-- A proof of `∀ s ∈ F, s.Same new old ∨ told`: the data as they were, told by a master, or each of the fields put back. -/
def fieldsKept? (prove : Expr → MetaM (Option Expr)) (F told old new : Expr) : MetaM (Option Expr) := do
  if new == old then return some (mkApp3 (mkConst ``fields_same) F told old)
  let nil := F.isAppOf ``List.nil
  if !nil then if let some h ← prove told then return some (mkAppN (mkConst ``fields_told) #[F, told, new, old, h])
  let S ← if nil && !(← logging) then pure {} else staysOf old new
  if ← logging then
    newDataNow.set new
    let parts (l : Array Tx.Part) : Json := (placeJson ⟨l.toList, .msgAddr⟩).getObjValD "after"
    staysNow.set (Json.mkObj [("addrs", Json.arr (S.addrs.map (parts ·.1))), ("nums", Json.arr (S.nums.map fun x => Json.arr #[parts x.1, toJson x.2.1])), ("rest", (S.rest?.map (parts ·.1)).getD .null)])
  let rec go (l : Expr) : (fuel : Nat) → Option Expr
    | 0 => none
    | fuel + 1 => do
      match l.getAppFnArgs with
      | (``List.nil, _) => return mkApp3 (mkConst ``fields_nil) told new old
      | (``List.cons, #[_, p, l]) =>
        let after ← partsOf (p.getArg! 0)
        let [part] ← partsOf (mkApp3 (mkConst ``List.cons [0]) (mkConst ``Tx.Part) (p.getArg! 1) (mkApp (mkConst ``List.nil [0]) (mkConst ``Tx.Part))) | none
        let h ← S.same? after part
        return mkAppN (mkConst ``fields_cons) #[p, l, told, new, old, h, ← go l fuel]
      | _ => none
  return go F 1000

/-- `∀ x : ty, p x`, `p` always true. -/
def holds (p ty : Expr) : Expr := mkExpectedPropHint (.lam `x ty (mkConst ``True.intro) .default) (.forallE `x ty (mkApp p (.bvar 0)) .default)

/-- Where a run ends, and what it has done by then: the last place of the code the engine went on from, the data, the actions from the last to the first. -/
def didStr (old c4 c5 : Expr) : MetaM String := do
  let rec acts (e : Expr) : (fuel : Nat := 300) → List String
    | 0 => ["..."]
    | fuel + 1 => match e.getAppFnArgs with
      | (``OutAction.sendMsg, #[m, p, _]) => (match m.nat? with | some m => s!"a message sent (mode {m})" | none => "a message sent") :: acts p fuel
      | (``OutAction.setCode, #[p, _]) => "a code set" :: acts p fuel
      | (``OutAction.reserve, #[_, _, p]) => "a reserve" :: acts p fuel
      | (``Cell.empty, _) | (``emptyActs, _) => []
      | _ => ["actions not written out"]
  let l := acts c5
  return s!"in the code from {← place.get} on ({if c4 == old then "the data as they were" else "new data"}; {if l.isEmpty then "no action" else ", ".intercalate (l.take 6)})"

/-- Why the engine lets go of a run, while the prover is asked who may do anything (for the log). -/
initialize freeNow : IO.Ref (Option (String × String)) ← IO.mkRef none

/-- The arguments of `later_free` (`atEnd_free`, `atCom_free`) after the context: that the path is told by one of each list. `why`: for the log. -/
def freeArgs? (prove : Expr → MetaM (Option Expr)) (why at' : String) (P : Expr) (a : Array Expr) : MetaM (Option (Array Expr)) := do
  freeNow.set (some (why, at'))
  try
    let told (l : Expr) : MetaM (Option Expr) := prove (mkApp3 (mkConst ``Tx.Authorised) l a[8]! a[9]!)
    let some hD ← told a[3]! | return none
    let some hS ← told a[4]! | return none
    let some hT ← told a[5]! | return none
    let some hK ← told a[6]! | return none
    let some hB ← told a[7]! | return none
    let place := mkConst ``Tx.Place
    let member (x : Expr) : MetaM Expr := mkAppM ``Membership.mem #[a[1]!, x]
    let hM ← withLocalDeclD `x place fun x => do withLocalDeclD `hx (← member x) fun hx => do
      if a[1]!.isAppOf ``List.nil then return some (← mkLambdaFVars #[x, hx] (← mkFalseElim (mkApp3 (mkConst ``Tx.Authorised) a[2]! a[8]! a[9]!)
        (← mkAppM ``List.not_mem_nil #[hx])))
      (← told a[2]!).mapM (mkLambdaFVars #[x, hx] ·)
    let some hM := hM | return none
    return some #[holds P (mkApp (mkConst ``Option [0]) (mkConst ``Cell)), holds a[0]! (mkConst ``Cell), hM, hD, hS, hT, hK, hB]
  finally freeNow.set none

/-- What the rule `Tx.Guarded` asks of the data `c4` (`GuardData`): the proof, or what is not shown. -/
def guardData? (shown? : Expr → MetaM (Option Expr)) (prove : Expr → MetaM (Option Expr)) (a : Array Expr) (c4 : Expr) : TacticM (Except String Expr) := do
  let P := mkConst ``Ordinary
  let old := a[9]!
  let guarded := mkAppN (mkConst ``GuardData) #[P, a[1]!, a[2]!, a[3]!, a[8]!, old, c4]
  let some4 := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Cell) c4
  ExceptT.run (m := TacticM) do
    if let some d := (← getLCtx).findDecl? fun d => if !d.isImplementationDetail && d.type == guarded then some d.toExpr else none then return d
    -- (with the counter beside it)
    if let some d := (← getLCtx).findDecl? fun d => if !d.isImplementationDetail && d.type.isAppOfArity ``GuardData 7 && (d.type.getArg! 0).isAppOfArity ``Counts 8 &&
        d.type.getAppArgs[1:].toArray == guarded.getAppArgs[1:].toArray then some d else none then
      return mkAppN (mkConst ``GuardData.ordinary) (#[a[1]!, a[2]!, a[3]!, (d.type.getArg! 0).getArg! 5, a[8]!, old] ++ (d.type.getArg! 0).getAppArgs[0:5].toArray ++ #[c4, d.toExpr])
    let some hp ← shown? (mkApp P some4) | throwThe String "the data may be no ordinary cell"
    let same ← mkEq c4 old
    let auth := mkApp3 (mkConst ``Tx.Authorised) a[3]! a[8]! old
    let some hf ← fieldsKept? prove a[1]! (mkApp3 (mkConst ``Tx.Authorised) a[2]! a[8]! old) old c4 | throwThe String "a field changed without a master"
    let some hd ← if c4 == old then pure (some (mkApp3 (mkConst ``Or.inl) same auth (← mkEqRefl c4)))
        else (← prove auth).mapM fun h => pure (mkApp3 (mkConst ``Or.inr) same auth h) | throwThe String "new data without a master"
    let hr := mkApp4 (mkConst ``And.intro) (← inferType hf) (mkOr same auth) hf hd
    return mkApp4 (mkConst ``And.intro) (mkApp P some4) (← inferType hr) hp hr

/-- What the log says of the ends of runs (`[ends]`), each once. -/
initialize endsSaid : IO.Ref (Std.HashSet String) ← IO.mkRef {}

/-- Shows a statement of the books of a contract (`TvmLean.Books`) at the end of a path, or leaves `AsIs why p`: TvmLean/Proofs/Books/Close.lean; none here (it fails). -/
syntax (name := engineBooks) "engine_books" : tactic
macro_rules | `(tactic| engine_books) => `(tactic| fail)

/-- The end of a path: `Γ.End ec c4 c5`, or `Γ.Com c4 c5`: at once, if the action list and the data are known; else simplified by
the lemmas of the steps, closed by `commitPath`. `S`: of all the definitions of the rules; `SH`: of `Fits` alone, for the conditions
of the path. -/
def closeEnd (prove : Expr → MetaM (Option Expr)) (about : MetaM About) (S SH : Check.StepSimp) (all : Bool) (old : Std.HashSet FVarId) (g : MVarId) (args : Array Syntax) : TacticM (Option MessageData) :=
    g.withContext do
  let ty ← instantiateMVars (← g.getType)
  if ty.isAppOfArity ``GuardData 7 then
    let a := ty.getAppArgs
    let none' := mkConst ``Tx.Who.anybody
    match ← guardData? shown? prove #[none', a[1]!, a[2]!, a[3]!, none', none', none', none', a[4]!, a[5]!] a[6]! with
    | .ok h =>
      let R := a[0]!.getAppArgs
      if a[0]!.isAppOfArity ``Counts 8 then
        match ← countData? (← about) (prove (mkApp3 (mkConst ``Tx.Authorised) R[5]! a[4]! a[5]!)) R[0:6] a[6]! with
        | .ok hc => g.assign (mkAppN (mkConst ``GuardData.counted) (#[a[1]!, a[2]!, a[3]!, R[5]!, a[4]!, a[5]!] ++ R[0:5].toArray ++ #[a[6]!, h, hc])); return none
        | .error why => return some m!"  path: {Check.notShown}the counter of the data at the head of a loop: {why}"
      g.assign h; return none
    | .error why => return some m!"  path: {Check.notShown}the data at the head of a loop: {why}"
  let commit := ty.isAppOf ``AtCom
  let Γargs := (ty.getArg! 0).getAppArgs
  let plain := (ty.getArg! 0).isAppOf ``keepsCtx
  unless ty.isAppOf ``AtEnd || ty.isAppOf ``AtCom do return ← side g ty
  unless plain || (ty.getArg! 0).isAppOf ``keepsActsCtx do throwError "engine: the end of a path of another context"
  let c4 := ty.appFn!.appArg!
  let c5 := ty.appArg!
  let some4 := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Cell) c4
  -- the arguments of the context, then `ec` (not at a `COMMIT`), `c4`, `c5`
  let targs := Γargs ++ ty.getAppArgs[1:].toArray
  -- the action list by its actions, without a look at the messages
  let acts? ← match ← actsPred? (ty.getArg! 0) with
    | some A => acts? prove A c5
    | none => pure none
  -- the rule of the masters: the data as they were, or told by one of them
  if let some a := guard? (ty.getArg! 0) then
    let P := Γargs[0]!
    let what := s!"{if commit then "a COMMIT" else "a normal exit"} {← didStr (a[9]!) c4 c5}"
    let count := counter? (ty.getArg! 0)
    let free (why : String) : TacticM (Option MessageData) := do
      -- (whoever may do anything may do anything with the counter)
      if count.isSome then return some m!"  path: {Check.notShown}{what}: {why}"
      let some hs ← freeArgs? prove why "" P a | return some m!"  path: {Check.notShown}{what}: {why}"
      g.assign (mkAppN (mkConst (if commit then ``atCom_free else ``atEnd_free)) (#[P] ++ a ++ targs[2:].toArray ++ hs))
      return none
    let some h5 := acts? | return ← free "its list of actions is not one the code puts together action by action (it may come out of a message), or \
      nothing shows who told it to send or to install a code"
    let h4 ← match ← guardData? shown? prove a c4 with
      | .ok h => pure h
      | .error why => return ← free why
    if let some c := count then
      let hn := mkAppN (mkConst ``GuardData.special) #[a[1]!, a[2]!, a[3]!, a[8]!, a[9]!, c4, h4]
      match ← counterBy? (← about) (prove (mkApp3 (mkConst ``Tx.Authorised) c[5]! a[8]! a[9]!)) c c4 c5 hn with
      | .error why => return some m!"  path: {Check.notShown}{what}: {why}"
      | .ok hc =>
        g.assign (mkAppN (mkConst (if commit then ``atCom_count else ``atEnd_count)) (#[P] ++ a[0:7].toArray ++ #[a[7]!, c[5]!, a[8]!, a[9]!] ++ targs[2:6].toArray ++ c[0:5].toArray ++
          targs[6:].toArray ++ #[holds P (mkApp (mkConst ``Option [0]) (mkConst ``Cell)), holds a[0]! (mkConst ``Cell), h5, h4, hc]))
        return none
    if ← logging then logEnd a c4 c5
    g.assign (mkAppN (mkConst (if commit then ``atCom_guard else ``atEnd_guard)) (#[P] ++ a ++ targs[2:].toArray ++ #[holds P (mkApp (mkConst ``Option [0]) (mkConst ``Cell)), holds a[0]! (mkConst ``Cell), h5, h4]))
    return none
  let both := match plain, commit with
    | true, false => ``atEnd_both | true, true => ``atCom_both | false, false => ``atEndActs_both | false, true => ``atComActs_both
  if let some h := acts? then
    if let some hp ← plainly? (mkApp Γargs[0]! some4) then
      g.assign (mkApp2 (mkAppN (mkConst both) targs) h hp)
      return none
  let data := mkApp Γargs[0]! some4 |>.headBeta
  let acts := if acts?.isSome then mkApp (mkConst ``SafeActs) (mkConst ``Cell.empty)
    else if plain then mkApp (mkConst ``SafeActs) c5 else mkApp2 Γargs[1]! c4 c5 |>.headBeta
  let acts₀ := acts
  -- the statements of the books in the rule: in the terms of the engine, before anything is simplified
  let (acts, books, why?) ← booksOf (← Core.betaReduce acts)
  if let some why := why? then return some m!"  path: {Check.notShown}{if commit then "a COMMIT" else "a normal exit"} (the data and actions are committed): {why}"
  let t ← Core.betaReduce (.forallE `h (mkConst ``True) (mkApp2 (mkConst ``And) data acts) .default)
  let t := t.replace fun x => if x.isConstOf ``emptyActs then some (mkConst ``Cell.empty) else none
  let g1 ← mkFreshExprSyntheticOpaqueMVar t
  let done := g1
  let g1 := match books with
    | none => g1
    | some f =>
      let data' := mkApp Γargs[0]! some4
      let pf := mkApp g1 (.bvar 0)
      .lam `h (mkConst ``True) (mkApp4 (mkConst ``And.intro) data' acts₀ (mkApp3 (mkConst ``And.left) data' acts pf) (f (mkApp3 (mkConst ``And.right) data' acts pf))) .default
  g.assign (match acts? with
    | some h => mkApp2 (mkAppN (mkConst both) targs) h
        (mkApp3 (mkConst ``And.left) (mkApp Γargs[0]! some4) acts (mkApp g1 (mkConst ``True.intro)))
    | none => mkApp (mkAppN (mkConst (match plain, commit with
        | true, false => ``atEnd_keeps | true, true => ``atCom_keeps | false, false => ``atEnd_keepsActs | false, true => ``atCom_keepsActs)) targs) g1)
  closeGoal S SH all old commit args done.mvarId! 8
where
  /-- For the log of the run that looks for the lists (`[ends]`): what the end of a run that does something says of the counter of the data; and whose the message is
  (`[masters]`, "inside") if it is an internal one. -/
  logEnd (a : Array Expr) (c4 c5 : Expr) : TacticM Unit := do
    if (← IO.getEnv "ENGINE_MASTERS").isNone then return
    let kind := kindStr a[8]!
    let idle := c4 == a[9]! && c5.isConstOf ``emptyActs
    if idle && kind != "ext" then return
    let j ← countsJson (← about) c4
    let line := s!"[ends] {(Json.mkObj [("kind", kind), ("idle", idle), ("place", ← place.get), ("signed", toJson ((← marks.get).contains "sign")), ("for", Json.arr (← saidFor (← about)))] |>.mergeObj j).compress}"
    unless (← endsSaid.get).contains line do
      endsSaid.modify (·.insert line)
      logLine line
    -- (one that carries a number of the data that grows, or may grow, needs nobody's name)
    let counted := ((j.getObjVal? "carried").toOption.bind (·.getArr?.toOption)).getD #[] |>.any fun c => (c.getObjVal? "grows").toOption != some (Json.bool false)
    if kind == "int" && !counted then discard <| prove (mkApp3 (mkConst ``Tx.Authorised) (toExpr [Tx.Who.op 6]) a[8]! a[9]!)
  /-- The conjunction `t` without the statements of the books (`engine_books`, shown at once): what is left, how it gives `t` (none: nothing was taken out), and
  why one is not shown. -/
  booksOf (t : Expr) : (fuel : Nat := 100) → TacticM (Expr × Option (Expr → Expr) × Option String)
  | 0 => return (t, none, none)
  | fuel + 1 => do
    match t.getAppFnArgs with
    | (``And, #[p, q]) =>
      let (p', f, why) ← booksOf p fuel
      if why.isSome then return (t, none, why)
      let (q', g, why) ← booksOf q fuel
      if why.isSome then return (t, none, why)
      if f.isNone && g.isNone then return (t, none, none)
      let l (h : Expr) : Expr := mkApp3 (mkConst ``And.left) p' q' h
      let r (h : Expr) : Expr := mkApp3 (mkConst ``And.right) p' q' h
      return (mkApp2 (mkConst ``And) p' q', some fun h => mkApp4 (mkConst ``And.intro) p q ((f.getD id) (l h)) ((g.getD id) (r h)), none)
    | (n, _) =>
      unless (`TvmLean.Books).isPrefixOf n do return (t, none, none)
      let g ← mkFreshExprSyntheticOpaqueMVar t
      match ← try pure (some (← evalTacticAt (← `(tactic| engine_books)) g.mvarId!)) catch _ => pure none with
      | some [] => let pf ← instantiateMVars g; return (mkConst ``True, some fun _ => pf, none)
      | some (g :: _) => return (t, none, some s!"{n.getString!} is not shown: {match (← g.getType).getAppFnArgs with | (``Check.AsIs, #[.lit (.strVal s), _]) => s | _ => "?"}")
      | none => return (t, none, none)
  /-- A proof of `p` seen at once; of an equation also by evaluation of its sides, itself or a hypothesis. -/
  shown? (p : Expr) : MetaM (Option Expr) := do
    if let some h ← plainly? p then return some h
    let mut q := p.headBeta
    for _ in [0:4] do
      if q.isAppOfArity ``Eq 3 then break
      let some q' ← delta? q | break
      q := q'.headBeta
    let some (_, a, b) := q.eq? | return none
    let same (x y : Expr) : MetaM Bool := do return match Kernel.isDefEq (← getEnv) (← getLCtx) x y with | .ok r => r | _ => false
    if ← same a b then return some (mkExpectedPropHint (← mkEqRefl a) p)
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let some (_, a', _) := d.type.eq? | continue
      if a'.getAppFn == a.getAppFn then
        if ← same d.type q then return some (mkExpectedPropHint d.toExpr p)
    return none
  /-- Whether `t` reads the bit of an optional reference `v` that a layout describes: what was written depends on it. -/
  readsField (t : Expr) (v : FVarId) : Bool :=
    (t.find? fun x => x.isAppOfArity ``Layout.Field.enc 1 && x.appArg! == mkApp (mkConst ``Layout.Field.dict) (.fvar v)).isSome
  /-- The end stated as `True → P (some c4) ∧ …`: by cases on the dictionaries in it that a write left (a root or none). -/
  closeGoal (S SH : Check.StepSimp) (all : Bool) (old : Std.HashSet FVarId) (commit : Bool) (args : Array Syntax) (g : MVarId) (fuel : Nat) :
      TacticM (Option MessageData) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let vars := (collectFVars {} t).fvarSet
  if let fuel + 1 := fuel then
    for v in vars.toList do
      if (!old.contains v || readsField t v) && (← v.getType).isAppOfArity ``Option 1 && (← v.getType).appArg!.isConstOf ``Cell then
        for c in ← g.cases v do
          if let some m ← closeGoal S SH all old commit args c.mvarId fuel then return some m
        return none
  -- the conditions that share a variable with the end
  let own := ownDefs.filter fun n => #[``dictRef_def, ``dictRefs_def, ``gramsLen_def, ``bytesLen_def, ``trailing_def].contains n &&
    (t.find? fun e => e.isConstOf (match n with
      | ``dictRef_def => ``dictRef | ``dictRefs_def => ``dictRefs | ``gramsLen_def => ``gramsLen | ``bytesLen_def => ``bytesLen
      | _ => ``trailing)).isSome
  let SH ← if own.isEmpty then pure SH else withOwn SH own
  let SH ← if own.contains ``dictRef_def then pure SH else withOwn SH #[``dictRef_def]
  let g ← simpHyps SH old (if all then none else some vars) g
  let g ← noRest g
  g.withContext do
  let t ← instantiateMVars (← g.getType)
  let t0 ← IO.monoMsNow
  let r := (← bounded 400000 (S.run t)).getD { expr := t }
  trc s!"end simplified in {(← IO.monoMsNow) - t0} ms, {t.sizeWithoutSharing} nodes; {r.expr.sizeWithoutSharing}"
  let g ← match r.proof? with
    | some p => g.replaceTargetEq r.expr p
    | none => g.replaceTargetDefEq r.expr
  if let fuel + 1 := fuel then
    if let some g ← splitRest? old g then return ← closeGoal S SH all old commit args g fuel
  if ← goalsLogged then
    g.withContext do
      for d in ← getLCtx do
        if !d.isImplementationDetail && !old.contains d.fvarId then logLine s!"  HYP {d.userName} : {((← ppExpr d.type).pretty 200)}"
      logLine s!"GOAL {((← ppExpr (← instantiateMVars (← g.getType))).pretty 200)}"
  let r ← commitPath g args (Check.notShown ++ if commit then "a COMMIT (the data and actions are committed)" else
    "a normal exit (the data and actions are committed)") none
  if r.isSome then return r
  let left ← (← getMVarsNoDelayed (← instantiateMVars (mkMVar g))).filterM fun m => return !(← m.isAssigned)
  if left.isEmpty then return none
  return some m!"  path: {Check.notShown}a part left unproved: {left.toList}"
  /-- The bits of the data nothing is known of (`rest`), of which the path has read the first `n`: a number and a new rest, as the steps of the
  layouts have it (`Check.Layout`): what is written back is then built of the same terms. -/
  splitRest? (old : Std.HashSet FVarId) (g : MVarId) : TacticM (Option MVarId) := g.withContext do
    let mut found : Option (Expr × Nat) := none
    let tys := (← getLCtx).foldl (init := #[← instantiateMVars (← g.getType)]) fun acc d =>
      if d.isImplementationDetail || old.contains d.fvarId then acc else acc.push d.type
    for t in tys do
      for (b, n) in reads t do
        if found.all (n < ·.2) then found := some (b, n)
    let some (b, n) := found | return none
    let some h ← Check.omegaLinked? (← mkAppM ``LE.le #[mkNatLit n, ← mkAppM ``Array.size #[b]]) #[] | return none
    let pf ← mkAppM ``Layout.split_uint #[b, mkNatLit n, h]
    let (x, g) ← (← g.assert `hsplit (← inferType pf) pf).intro1P
    let #[s] ← g.cases x | return none
    let #[s] ← s.mvarId.cases s.fields[1]!.fvarId! | return none
    let #[s] ← s.mvarId.cases s.fields[1]!.fvarId! | return none
    return some (← substCore s.mvarId s.fields[0]!.fvarId! (symm := false)).2
  /-- The reads of the first bits of an unknown array in `t`. -/
  reads (t : Expr) : Array (Expr × Nat) := Id.run do
    let mut acc := #[]
    let mut todo := #[t]
    let mut seen : Std.HashSet Expr := {}
    while !todo.isEmpty do
      let e := todo.back!
      todo := todo.pop
      if seen.contains e then continue
      seen := seen.insert e
      if e.isAppOfArity ``Array.extract 4 && (e.getArg! 1).isFVar && (e.getArg! 0).isConstOf ``Bool && (e.getArg! 2).nat? == some 0 then
        if let some n := (e.getArg! 3).nat? then if n > 0 then acc := acc.push (e.getArg! 1, n)
      match e with
      | .app f a => todo := todo.push f |>.push a
      | .lam _ a b _ | .forallE _ a b _ => todo := todo.push a |>.push b
      | .letE _ a b c _ => todo := todo.push a |>.push b |>.push c
      | .mdata _ a | .proj _ _ a => todo := todo.push a
      | _ => pure ()
    return acc
  /-- The rests of the fields of the data (`rest`, `restRefs`) of which the path knows that there is nothing (`ENDS`): empty. -/
  noRest (g : MVarId) (fuel : Nat := 8) : TacticM MVarId := do
    let fuel + 1 := fuel | return g
    let r? ← g.withContext do
      for d in ← getLCtx do
        if d.isImplementationDetail || !d.type.isAppOfArity ``Array 1 && !d.type.isConstOf ``BitString then continue
        unless (← getLCtx).any fun h => !h.isImplementationDetail && (h.type.find? fun x => x.isAppOfArity ``Array.size 2 && x.containsFVar d.fvarId).isSome do continue
        let size ← mkAppM ``Array.size #[d.toExpr]
        if let some h ← Check.omegaLinked? (← mkEq size (mkNatLit 0)) #[] then
          let α := (← whnfR d.type).appArg!
          let h := mkExpectedPropHint (← instantiateMVars h) (← mkEq size (mkNatLit 0))
          return some (d.fvarId, mkApp3 (mkConst ``Array.eq_empty_of_size_eq_zero [0]) α d.toExpr h)
      return none
    let some (_, pf) := r? | return g
    let g ← g.withContext do g.assert `hrest (← inferType pf) pf
    let (h, g) ← g.intro1P
    let g ← try subst g h catch _ => return g
    noRest g fuel
  /-- A condition that a rule asks of its arguments. -/
  side (g : MVarId) (ty : Expr) : TacticM (Option MessageData) := do
    for d in ← getLCtx do
      if !d.isImplementationDetail && d.type == ty then g.assign d.toExpr; return none
    if let some r ← bounded 100000 (S.run ty) then
      if r.expr.isTrue then
        g.assign (← match r.proof? with
          | some p => mkOfEqTrue p
          | none => pure (mkExpectedPropHint (mkConst ``True.intro) ty))
        return none
    if let some h ← Check.omegaLinked? ty #[] then g.assign h; return none
    return some m!"  path: {Check.stoppedNoRule}(the engine: a rule asks {((← ppExpr ty).pretty 160).take 600})"
  /-- The conditions of the path (`vars`: on these variables) simplified, but those on large terms (a message built, read again) and
  those that take long. -/
  simpHyps (SH : Check.StepSimp) (old : Std.HashSet FVarId) (vars : Option FVarIdSet) (g : MVarId) : TacticM MVarId := do
    let mut g := g
    for d in ← g.withContext getLCtx do
      if d.isImplementationDetail || old.contains d.fvarId then continue
      let t0 ← IO.monoMsNow
      let r? ← g.withContext do
        unless ← isProp d.type do return none
        let ty ← instantiateMVars d.type
        if ty.sizeWithoutSharing > 4000 then return none
        if let some vars := vars then unless (collectFVars {} ty).fvarSet.any vars.contains do return none
        return (← bounded 40000 (SH.run ty)).map (ty, ·)
      if let some (ty, r) := r? then
        if r.expr.isTrue then g ← g.tryClear d.fvarId
        else
          let g' ← g.withContext do
            let pf := match r.proof? with
              | some p => mkApp4 (mkConst ``Eq.mp [0]) ty r.expr p d.toExpr
              | none => mkExpectedPropHint d.toExpr r.expr
            -- an implication whose premise is a condition of the path
            if r.expr.isArrow then
              if r.expr.bindingDomain!.isConstOf ``True then
                return ← g.assert d.userName r.expr.bindingBody! (mkApp pf (mkConst ``True.intro))
              for h in ← getLCtx do
                if !h.isImplementationDetail && h.type == r.expr.bindingDomain! then
                  return ← g.assert d.userName r.expr.bindingBody! (mkApp pf h.toExpr)
            if r.expr == ty then return g
            g.assert d.userName r.expr pf
          if g' == g then continue
          let (_, g') ← g'.intro1P
          g ← g'.tryClear d.fvarId
      if (← IO.monoMsNow) - t0 > 1000 then
        trc s!"    hyp {(← IO.monoMsNow) - t0} ms: {((← g.withContext do ppExpr d.type).pretty 200).take 1500}"
    return g

register_option engine.fallback : Bool := {
  defValue := true
  descr := "what the engine does not finish goes on by the steps of `ran_case`: a state it has no rule for, else the whole \
    statement" }

syntax (name := engineCase) "engine_case" " [" Lean.Parser.Tactic.simpArg,* "]" (checkLoopInv)* : tactic

/-- The invariants of the loops bound while the parameters of the invariant are variables (as `ran_case` does). -/
def bindLoopInvs (loops : Array (TSyntax `TvmLean.Check.checkLoopInv)) : TacticM (Array (TSyntax `TvmLean.Check.checkLoopInv)) := do
  let mut loops' := #[]
  for (l, i) in loops.zipIdx do
    let nm := mkIdent (Name.mkSimple s!"loopInv{i}")
    let P : Term := ⟨l.raw[4]⟩
    evalTactic (← `(tactic| let $nm:ident := $P))
    let k : TSyntax `num := ⟨l.raw[2]⟩
    loops' := loops'.push (← `(checkLoopInv| (loop $k := $nm)))
  return loops'

/-- The cells the invariant describes by parts (`c.bits = …`, `c.refs = …`, `c.special = false`), written out: the run reads their
fields as those of a cell built here. -/
def writeCells (g : MVarId) (fuel : Nat := 16) : MetaM MVarId := do
  let fuel + 1 := fuel | return g
  let found? ← g.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let some (_, l, r) := d.type.eq? | continue
      if l.isAppOfArity ``Cell.bits 1 && l.appArg!.isFVar && !r.containsFVar l.appArg!.fvarId! then return some l.appArg!.fvarId!
    return none
  let some c := found? | return g
  let #[s] ← g.cases c | return g
  let mut g := s.mvarId
  -- the parts by what is known of them
  for h in s.fields do
    let some h := h.fvarId? | continue
    g ← g.withContext do
      if !(← getLCtx).contains h then return g
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let some (α, l, r) := d.type.eq? | continue
        -- `(Cell.mk ..).bits = r`
        let l' ← whnfR l
        if l'.isFVar && l'.fvarId! == h && !r.containsFVar h then
          let g ← g.replaceLocalDeclDefEq d.fvarId (mkApp3 (mkConst ``Eq [1]) α l' r)
          let some d' := (← g.getDecl).lctx.findDecl? (fun x => if x.type == mkApp3 (mkConst ``Eq [1]) α l' r then some x.fvarId else none) | return g
          return (← subst? g d')
      return g
  writeCells g fuel
where
  -- (`Meta.subst` would evaluate the right side: the bits of the data)
  subst? (g : MVarId) (h : FVarId) : MetaM MVarId := do
    try return (← substCore g h (symm := false)).2 catch _ => return g

/-- The goals `Keeps P (VmState.runWith …)` or `KeepsActs P A …` of the context, their start states written out, by the engine: the
reports of what is left. `fallback`: a state without a rule goes on by `check_paths`, and the search ends at the first thing
left. `all`: the ends take all the conditions of the path, not only those that share a variable with them. -/
def engineGoals (args : Syntax.TSepArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpLemma] ",")
    (loops : Array (TSyntax `TvmLean.Check.checkLoopInv)) (fallback : Bool) (all : Bool := false)
    (prover : Check.StepSimp → Std.HashSet FVarId → Expr → MetaM ((Expr → MetaM (Option Expr)) × MetaM (Array Expr) × ((FVarId → Bool) → MetaM (Array (Expr × Expr))) × MetaM About) :=
      fun _ _ _ => return (fun _ => return none, return #[], fun _ => return #[], throwError "engine: no environment")) :
    TacticM (Array MessageData) := do
  let hgv := mkIdent `hgv
  evalTactic (← `(tactic| all_goals check_init [$args,*]))
  setGoals (← (← getGoals).mapM fun g => writeCells g)
  let S₀ ← Check.stepSimp args.getElems
  let S ← withOwn S₀ ownDefs
  let SH ← withOwn S₀ <| #[``fits_def, ``wfNone_def, ``finalize_def, ``storeSlice_def, ``storeB_def, ``stdAt_def, ``readBits_mk, ``toCellRemaining_mk] ++ fieldDefs
  let reports ← IO.mkRef (#[] : Array Left)
  for g₁ in ← getGoals do
    if fallback && !(← reports.get).isEmpty then break
    setGoals [g₁]
    let old := (← g₁.withContext getLCtx).getFVarIds.foldl (·.insert ·) ({} : Std.HashSet FVarId)
    let (prove, facts, named, about) ← g₁.withContext do prover SH old (← instantiateMVars (← g₁.getType))
    -- the rule for large codes, whose runs may be let go of
    let guarded? := (← instantiateMVars (← g₁.getType)).find? (·.isAppOfArity ``Tx.Guarded 11)
    -- a run told by one who may do anything need not be followed
    let letGo (why : String) (_ : Cx) (g : MVarId) : TacticM Bool := do
      let t ← instantiateMVars (← g.getType)
      let Γ := t.getArg! 0
      let s := t.getArg! 2
      let some a := guard? Γ | return false
      if (counter? Γ).isSome then return false
      let at' ← g.withContext (placeStr s)
      let some hs ← g.withContext (freeArgs? prove why at' (Γ.getArg! 0) a) | return false
      g.assign (mkAppN (mkConst ``later_free) (#[Γ.getArg! 0] ++ a ++ Γ.getAppArgs[2:].toArray ++ #[t.getArg! 1, s] ++ hs))
      trc s!"free: {why} at {at'}"
      return true
    discard <| engineCore {
      prove
      facts
      named
      eager := (← IO.getEnv "ENGINE_MASTERS").isSome
      told := ← IO.mkRef {}
      free := guarded?.isSome
      known := ← knownFree (guarded?.map (·.getArg! 7))
      finish := fun soon _ g => do
        let t0 ← IO.monoMsNow
        let r ← if soon then boundedTac 2000 (closeEnd prove about S SH all old g args.elemsAndSeps) m!"  path: given up" else
          closeEnd prove about S SH all old g args.elemsAndSeps
        trc s!"end: {(← IO.monoMsNow) - t0} ms, {← match r with | some m => do pure s!"not closed: {(← m.toString).take 160}" | none => pure "closed"}"
        return r
      turn := fun g => do
        let some d := (← g.withContext getLCtx).findFromUserName? `hdata | return [g]
        if d.type.isAppOf ``GuardData then return [g]
        let goals ← getGoals
        -- (the hypothesis itself stays: of the data as they are it is all that is asked)
        let (_, g) ← (← g.withContext do g.assert `hdata0 d.type d.toExpr).intro1P
        setGoals [g]
        let h := mkIdent `hdata
        evalTactic (← `(tactic| try check_destruct $h [$args,*]))
        evalTactic (← `(tactic| all_goals try check_init [$args,*]))
        let gs ← (← getGoals).mapM fun g => writeCells g
        setGoals goals
        return gs
      read := fun v => do
        -- a second time where the first has computed the place in the cell
        let some r ← bounded 40000 (S.run v) | return none
        if r.expr.isAppOfArity ``Except.ok 3 then return some (r.expr, ← r.getProof)
        let some r' ← bounded 40000 (S.run r.expr) | return none
        unless r'.expr.isAppOfArity ``Except.ok 3 do return none
        return some (r'.expr, ← mkEqTrans (← r.getProof) (← r'.getProof))
      letGo
      blocked := fun why cx g => do
        if ← letGo why cx g then return #[]
        let s := (← instantiateMVars (← g.getType)).getArg! 2
        let at' ← g.withContext (placeStr s)
        let m := m!"  path: {Check.stoppedNoRule}(the engine: {why}), at {at'}"
        trc s!"blocked: {why} at {at'}"
        unless fallback && (s.getArg! 9).nat? == some 0 do return #[m]
        let t0 ← IO.monoMsNow
        let goals ← getGoals
        try
          setGoals [g]
          evalTactic (← `(tactic| engine_unfold))
          evalTactic (← `(tactic| check_paths [$hgv:ident, $args,*] $loops*))
          trc s!"  by check_paths in {(← IO.monoMsNow) - t0} ms"
          return #[]
        catch e =>
          trc s!"  not by check_paths, {(← IO.monoMsNow) - t0} ms"
          return #[m ++ m!"\n" ++ e.toMessageData]
        finally setGoals goals
      reports
      memo := ← IO.mkRef {}
      gens := ← IO.mkRef {}
      seen := ← IO.mkRef {}
      shapes := ← IO.mkRef {}
      firsts := ← IO.mkRef {}
      kept := ← IO.mkRef {}
      hits := ← IO.mkRef 0
      hard := ← IO.mkRef {}
      stop := if fallback then .always else .never }
  setGoals []
  return (← reports.get).map (·.msg)

/-- One statement `RunsKeep` or `RunsKeepActs` by the engine: the reports of what is left. `fallback`: a state without a rule
goes on by `check_paths`, and the search ends at the first thing left. -/
def engineAlone (args : Syntax.TSepArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpLemma] ",") (loops : Array (TSyntax `TvmLean.Check.checkLoopInv))
    (fallback : Bool) : TacticM (Array MessageData) := do
  let mut g ← getMainGoal
  for _ in [0:64] do
    unless (← instantiateMVars (← g.getType)).isForall do break
    let (_, g') ← g.intro1P
    g := g'
  replaceMainGoal [g]
  let loops ← bindLoopInvs loops
  evalTactic (← `(tactic| first | unfold TvmLean.Check.RunsKeep | unfold TvmLean.Check.RunsKeepActs))
  let (_, gr) ← (← getMainGoal).introN 13
    [`data, `hP, `c7, `gl, `gm, `gc, `gv, `hgv, `libs, `mdd, `mll, `lc, `fuel]
  replaceMainGoal [gr]
  let hP := mkIdent `hP
  let hgv := mkIdent `hgv
  evalTactic (← `(tactic| try dsimp only at $hgv:ident))
  evalTactic (← `(tactic| check_destruct $hP [$args,*]))
  evalTactic (← `(tactic| all_goals try simp only [Nat.reducePow] at *))
  evalTactic (← `(tactic| all_goals simp only [TvmLean.Check.start, computePhaseInit, VmState.initial,
    computePhaseStack, TvmLean.Check.tickTockStack, Regs.initial, Option.getD_some, reduceIte, $args,*]))
  engineGoals args loops fallback

/-- A statement by the engine (`run fallback`: the reports of what is left); if something is, by `other` (without `engine.fallback`:
reported). -/
def byEngine (run : Bool → TacticM (Array MessageData)) (other : TacticM Unit) : TacticM Unit := do
  let fallback := engine.fallback.get (← getOptions)
  let saved ← saveState
  let left ← try run fallback
    catch e => if e.isRuntime then throw e else pure #[m!"  path: {Check.stoppedNoRule}(the engine: {e.toMessageData})"]
  if left.isEmpty then return
  unless fallback do throwReports left
  trc s!"the whole without the engine, at {← IO.monoMsNow}: {((← left[0]!.toString).take 600)}"
  saved.restore
  other

/-- `engine_case [hints] (loop k := Q)*`: as `ran_case`, by the engine; what it does not finish by `ran_case` (without
`engine.fallback`: reported). A path the engine reports as run to its end says no more of the invariant than one of
`ran_case`: after a loop or a write to a dictionary the engine knows less of the state. -/
@[tactic engineCase] def evalEngineCase : Tactic := fun stx => do
  match stx with
  | `(tactic| engine_case [$args,*] $loops:checkLoopInv*) =>
    byEngine (engineAlone args loops) do evalTactic (← `(tactic| ran_case [$args,*] $loops*))
  | _ => throwUnsupportedSyntax

end TvmLean.Engine
