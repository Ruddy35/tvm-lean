import Lean

/-!
# What a module checked by `contract-check` proves

    lake env lean --run tools/contract-check/Verify.lean [--recheck] <module> <namespace> <params> <theorem>...

Run by `contract_check.py` on the compiled module (`.olean`, on `LEAN_PATH`), in a process of its own.
Nothing of the module runs here: its constants are read as data, so no command of the `Inv.lean` it
contains (`#eval`, a macro, an `info` message that looks like the one of `#print axioms`) can answer
in its place. For each theorem, `<params>` the number of the invariant's parameters:

* it is there and is a theorem; every axiom it rests on (all constants its proof uses, their proofs
  too) is one of `propext`, `Classical.choice`, `Quot.sound`: no `sorry`, no axiom of the `Inv.lean`;
* its statement is the one `contract-check` generates, whatever the names in the `Inv.lean` mean there
  (a definition or a parameter that hides one of the project's): `reachable` states what
  `Reachable.code_fixed`, `Reachable.code_self` or `ReachableWhile.good_codes` concludes, for the
  constant `<namespace>.code` and one predicate of the data (of a contract with rules `Reachable.good_rule` or
  `ReachableWhile.good_rule`, and `obeys`, `obeys_tickTock` what the lemmas `emulate_obeys`, `emulateTickTock_obeys` of
  the same namespace conclude, for one rule, and `no_replay` what `Tx.no_replay` does; `obeys_ext`, `obeys_int`, from the runs of one kind,
  what `Good.emulate_obeys_for` does for that kind); `runs_*` a `RunsKeep`/`RunsKeepActs` of `<namespace>.code` from the stack of its kind of transaction, or a
  `RunsRule` in the environments of its kind;
* no declaration left in the module rests on `sorry`, used by these theorems or not (nor one of the modules of
  its directory that it imports: `--split` compiles the runs beside it);
* a module with `<namespace>.codeCell` is about an account whose code is the library cell of `code` (`--as-library`):
  `codeCell` must be `TvmLean.Tx.libraryCell` of `code`, the theorems are then of the code cell `codeCell` and of the
  transactions that satisfy `TvmLean.Tx.keptInLibrary code` (`ReachableWith.code_fixed` and the like,
  `LibsOf` of the transaction of `obeys`), and nothing else is assumed; without it the libraries and the version are any;
* `current_data`: the witnesses of its `∃` are printed (the values of the parameters).

`--recheck`: every declaration of the module (and of those modules beside it) sent to the kernel again (`Lean.Environment.replay`): an
`Inv.lean` can turn the kernel off (`debug.skipKernelTC`).

Output, one line per fact: `ok <theorem> <axioms>`, `value <parameter> <term>`, `bad <theorem> <why>`, `ok module
<declarations looked at>` or `bad module <the declaration on sorry>`; the exit status is 0 if no line is `bad`.
-/

open Lean Meta

namespace TvmLean.ContractCheck

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The axioms the constant rests on. -/
def axiomsOf (env : Environment) (n : Name) : Array Name :=
  (((CollectAxioms.collect n).run env).run {}).2.axioms

/-- The module and the modules of its directory that it imports. -/
def ownModules (env : Environment) (mod : Name) : Array (Name × ModuleData) :=
  (env.header.moduleNames.zip env.header.moduleData).filter fun (m, _) =>
    m == mod || (!mod.getPrefix.isAnonymous && m.getPrefix == mod.getPrefix)

/-- The constants a declaration uses, as `CollectAxioms` goes over them. -/
def usedBy (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ (match ci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[]) ++
    (match ci with | .inductInfo v => v.ctors.toArray | _ => #[])

/-- The axioms constants of the module rest on, with one walk over what they use of other modules (the library: most of the time of a walk). `lib`: those reached by way
of a constant of another module that is no axiom itself, whichever of `own` uses it; `rest`: what that walk has seen, but for the axioms. -/
structure Rests where
  lib : Array Name
  rest : NameSet

def restsOf (env : Environment) (own : Array Name) : Rests := Id.run do
  let mine : NameSet := own.foldl (·.insert ·) {}
  let isAxiom (n : Name) : Bool := match env.find? n with | some (.axiomInfo _) => true | _ => false
  let mut others : NameSet := {}
  for n in own do
    if let some ci := env.find? n then
      for u in usedBy ci do unless mine.contains u || isAxiom u do others := others.insert u
  let s := ((others.toList.forM CollectAxioms.collect).run env |>.run {}).2
  return { lib := s.axioms, rest := s.visited.toList.foldl (fun t n => if isAxiom n then t else t.insert n) {} }

/-- The axioms the constant `n` of the module rests on: those it reaches by its own module, with all of `lib`: no fewer than `axiomsOf`, and more only by some of `lib`; if there is one
of these that is not allowed, `axiomsOf`. -/
def axiomsBy (env : Environment) (r : Rests) (n : Name) : Array Name :=
  if r.lib.any (!allowedAxioms.contains ·) then axiomsOf env n
  else ((CollectAxioms.collect n).run env |>.run { visited := r.rest }).2.axioms.foldl (fun l a => if l.contains a then l else l.push a) r.lib

/-- What of the constants `own` rests on `sorry`, if anything does: those that use `sorryAx` themselves are named. -/
def restsOnSorry (env : Environment) (r : Rests) (own : Array Name) : Option String := Id.run do
  let axs := r.lib ++ ((own.forM CollectAxioms.collect).run env |>.run { visited := r.rest }).2.axioms
  unless axs.contains ``sorryAx do return none
  let direct := own.filter fun n => match env.find? n with
    | some ci => ci.type.getUsedConstants.contains ``sorryAx ||
      ((ci.value? (allowOpaque := true)).any (·.getUsedConstants.contains ``sorryAx))
    | none => false
  if direct.isEmpty then return some "a declaration it uses rests on `sorry`"
  return some s!"the declaration {direct[0]!} rests on `sorry`{if direct.size > 1 then s!" ({direct.size} do)" else ""}"

/-- The statement of `reachable`, after the parameters, against the lemma it comes from: the binders of
the lemma are those of the statement, but `C` (the constant `code`), those the statement does not
have (`hrun`, ...) and the predicates, which unify. `lib`: what is assumed of the libraries and the version, if anything (else
the premise `hlib` of the lemma, of any, is not in the statement). -/
def matchLemma (thm : String) (lemmaName code : Name) (lib : Option Expr) (ty : Expr) : MetaM (Option String) := do
  let some info := (← getEnv).find? lemmaName | return some s!"no {lemmaName}"
  forallTelescope ty fun xs concl => do
    let names ← xs.mapM fun x => return (← x.fvarId!.getDecl).type
    let mut lem := info.type
    let mut i := 0
    let mut skipped := #[]
    while lem.isForall do
      let .forallE n d b _ := lem | break
      if n == `C then
        lem := b.instantiate1 (mkConst code)
      else if n == `Lib then
        lem := b.instantiate1 (lib.getD (mkConst `TvmLean.Tx.LibCond.any))
      else if lemmaName == `TvmLean.Tx.Good.emulate_obeys_for && n == `k then
        -- the kind of the message, by the theorem's name
        let kind := mkConst (if thm == "obeys_ext" then `TvmLean.Tx.MsgKind.external else `TvmLean.Tx.MsgKind.internal)
        let k ← withLocalDeclD `k (mkConst `TvmLean.Tx.MsgKind) fun x => do mkLambdaFVars #[x] (← mkEq x kind)
        lem := b.instantiate1 k
      else if [`P, `K, `Spec, `R].contains n || [`TvmLean.Tx.no_replay, `TvmLean.Tx.no_replay_while, `TvmLean.Tx.no_replay_of,
          `TvmLean.Tx.no_replay_while_of].contains lemmaName && [`s, `w, `q, `Eff].contains n then
        lem := b.instantiate1 (← mkFreshExprMVar d)
      else if [`hrun, `hkeep, `hset, `hself, `hK, `hR].contains n || (n == `hlib && lib.isNone) then
        skipped := skipped.push n
        if b.hasLooseBVar 0 then return some s!"{lemmaName}: {n}"
        lem := b.lowerLooseBVars 1 1
      else
        let some x := xs[i]? | return some s!"it has {xs.size} binders, {lemmaName} more"
        -- (`?P si.data`: by the shape of the application)
        unless ← approxDefEq (isDefEq names[i]! d) do return some s!"its hypothesis {i + 1} is not that of {lemmaName}"
        lem := b.instantiate1 x
        i := i + 1
    unless i == xs.size do return some s!"it has {xs.size} binders, {lemmaName} {i}"
    unless ← isDefEq concl lem do return some s!"its conclusion is not that of {lemmaName}"
    return none

/-- The statement of `pays_ext*`, after the parameters: of the runs on external messages, at every global version, of an account
with the code cell `cell` (`code`, or its library cell). -/
def matchPays (code cell : Name) (ty : Expr) : MetaM (Option String) := do
  let args := ty.getAppArgs
  let args ← if ty.isAppOfArity `TvmLean.Check.RunsPay 5 && cell == code then pure args
    else if ty.isAppOfArity `TvmLean.Check.RunsPayOf 6 && args[0]! == mkConst cell then pure (args.eraseIdx! 0)
    else return some "it does not state RunsPay"
  unless args[0]! == mkConst code do return some s!"it is not about the code {code}"
  let kind : Bool := match args[3]! with
    | .lam _ _ b _ => b.isAppOfArity ``Eq 3 && b.getArg! 1 == .bvar 0 && (b.getArg! 2).isConstOf `TvmLean.Tx.MsgKind.external
    | _ => false
  unless kind do return some "not the external messages"
  let every : Bool := match args[4]! with
    | .lam _ _ b _ => b.isAppOfArity ``LE.le 4 && (b.getArg! 2).nat? == some 0 && b.getArg! 3 == .bvar 0
    | _ => false
  unless every do return some "not every global version"
  return none

/-- The statement of `runs_*`, after the parameters. -/
def matchRuns (thm : String) (code : Name) (library : Bool) (ty : Expr) : MetaM (Option String) := do
  forallTelescope ty fun xs concl => do
    let c := concl.getAppFn.constName?.getD .anonymous
    let args := concl.getAppArgs
    -- a contract with rules: any environment of its kind of transaction, nothing else assumed
    -- (of an account whose code is a library cell: `MYCODE` gives that cell)
    let rules := if c == `TvmLean.Check.RunsRule && args.size == 6 && !library then some args
      else if library && c == `TvmLean.Check.RunsRuleOf && args.size == 7 && args[0]! == mkConst (code.getPrefix ++ `codeCell) then
        some (args.eraseIdx! 0)
      else none
    if let some args := rules then
      unless args[0]! == mkConst code do return some s!"it is not about the code {code}"
      unless xs.isEmpty do return some "an extra hypothesis"
      let kind := if thm.startsWith "runs_ext" then `TvmLean.Tx.MsgKind.external else `TvmLean.Tx.MsgKind.internal
      let ok : Bool := if thm.startsWith "runs_tt" then args[4]!.isConstOf `TvmLean.Check.TickTock else
        match args[4]! with
        | .lam _ _ b _ => b.isAppOfArity ``Eq 3 && b.getArg! 1 == .bvar 0 && (b.getArg! 2).isConstOf kind
        | _ => false
      unless ok do return some "not its kind of transaction"
      return versions args[5]!
    let some (iStack, iG) := (if c == `TvmLean.Check.RunsKeep && args.size == 4 then some (2, 3)
        else if c == `TvmLean.Check.RunsKeepActs && args.size == 5 then some (3, 4) else none)
      | return some "it does not state RunsKeep"
    unless args[0]! == mkConst code do return some s!"it is not about the code {code}"
    let stack := args[iStack]!
    let kind := stack.getAppFn.constName?.getD .anonymous
    let sargs := stack.getAppArgs
    let tt := thm.startsWith "runs_tt"
    if tt then
      unless kind == `TvmLean.Check.tickTockStack do return some "not the stack of tick-tock"
    else
      unless kind == `TvmLean.Tx.computePhaseStack || kind == `TvmLean.computePhaseStack do
        return some s!"not the stack of a message ({kind})"
      let ext := mkConst (if thm.startsWith "runs_ext" then ``true else ``false)
      unless sargs.back! == ext do return some "not the stack of its kind of message"
    -- the stack's arguments are variables, each its own; what else is assumed is only
    -- that the message cell is ordinary
    let vars := if tt then sargs else sargs.pop
    unless vars.all (·.isFVar) && vars.toList.eraseDups.length == vars.size do
      return some "the stack is not any stack of its kind"
    for x in xs do
      if vars.contains x then continue
      let t ← instantiateMVars (← inferType x)
      let some (_, a, b) := t.eq? | return some s!"an extra hypothesis {← ppExpr t}"
      unless a.isAppOfArity `TvmLean.Cell.special 1 && a.appArg!.isFVar && b.isConstOf ``false do
        return some s!"an extra hypothesis {← ppExpr t}"
    return versions args[iG]!
where
  /-- The global versions: from 4, or below 4. -/
  versions (g : Expr) : Option String :=
    let ok : Bool := match g with
      | .lam _ _ gb _ =>
        if thm.endsWith "Old" then gb.isAppOfArity ``LT.lt 4 && gb.getArg! 2 == .bvar 0 && (gb.getArg! 3).nat? == some 4
        else gb.isAppOfArity ``LE.le 4 && (gb.getArg! 2).nat? == some 4 && gb.getArg! 3 == .bvar 0
      | _ => false
    if ok then none else some "the global versions are not those of its kind"

/-- The statement of the theorem `thm` checked; what is wrong with it, if anything. -/
def checkStatement (thm : String) (ns : Name) (params : Nat) (ty : Expr) : MetaM (Option String) := do
  if thm == "current_data" then return none
  forallBoundedTelescope ty params fun xs body => do
    unless xs.size == params do return some s!"it has {xs.size} parameters, not {params}"
    -- the account's code is a library cell: that of `code`, whatever the module says
    let library := (← getEnv).contains (ns ++ `codeCell)
    if library then
      let some (.defnInfo d) := (← getEnv).find? (ns ++ `codeCell) | return some "codeCell is not a definition"
      unless d.value == mkApp (mkConst `TvmLean.Tx.libraryCell) (mkConst (ns ++ `code)) do
        return some "codeCell is not the library cell of the code"
    let cell := if library then ns ++ `codeCell else ns ++ `code
    let lib := if library then some (mkApp (mkConst `TvmLean.Tx.keptInLibrary) (mkConst (ns ++ `code))) else none
    if thm.startsWith "runs_" then return ← matchRuns thm (ns ++ `code) library body
    if thm.startsWith "pays_ext" then return ← matchPays (ns ++ `code) cell body
    let lemmas := if thm == "reachable" then [`TvmLean.Tx.ReachableWith.code_fixed, `TvmLean.Tx.ReachableWith.code_self,
        `TvmLean.Tx.ReachableWhileWith.good_codes, `TvmLean.Tx.ReachableWith.good_rule, `TvmLean.Tx.ReachableWhileWith.good_rule]
      else if thm == "obeys" then [`TvmLean.Tx.ReachableWith.emulate_obeys, `TvmLean.Tx.ReachableWhileWith.emulate_obeys]
      else if thm == "obeys_tickTock" then
        [`TvmLean.Tx.ReachableWith.emulateTickTock_obeys, `TvmLean.Tx.ReachableWhileWith.emulateTickTock_obeys]
      else if thm == "obeys_ext" || thm == "obeys_int" then [`TvmLean.Tx.Good.emulate_obeys_for]
      else if thm == "no_replay" then [`TvmLean.Tx.no_replay, `TvmLean.Tx.no_replay_while]
      else if thm == "no_replay_inside" then [`TvmLean.Tx.no_replay_of, `TvmLean.Tx.no_replay_while_of] else []
    unless lemmas.isEmpty do
      let mut why := ""
      for l in lemmas do
        if (← getEnv).contains l then
          let s ← saveState
          match ← (try matchLemma thm l cell lib body catch ex => return some (← ex.toMessageData.toString)) with
          | none => return none
          | some w => why := why ++ s!"; {w}"
          s.restore
      return some ("its statement is not the one of contract-check" ++ why)
    return some "contract-check generates no such theorem"

/-- The witnesses of a proof of `∃ x y, ...` built from `Exists.intro`, with the names of the
binders. -/
partial def witnesses (pf : Expr) : Array (Name × Expr) := go pf #[]
where
  go (pf : Expr) (acc : Array (Name × Expr)) : Array (Name × Expr) :=
    let pf := pf.consumeMData
    if pf.isAppOfArity ``Exists.intro 4 then
      let n := match pf.getArg! 1 with
        | .lam n _ _ _ => n
        | _ => `x
      go (pf.getArg! 3) (acc.push (n, pf.getArg! 2))
    else acc

def run (args : List String) : IO UInt32 := do
  let (recheck, args) := match args with
    | "--recheck" :: r => (true, r)
    | r => (false, r)
  let mod :: ns :: params :: thms := args
    | IO.eprintln "Verify: <module> <namespace> <params> <theorem>..."; return 2
  let toName (s : String) : Name := (s.splitOn ".").foldl (fun n c => Name.mkStr n c) .anonymous
  let ns := toName ns
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := toName mod }] {} (trustLevel := 0)
  let mut bad := false
  let own := ownModules env (toName mod)
  if own.isEmpty then throw <| IO.userError s!"no module {mod}"
  let names := own.flatMap (·.2.constNames)
  let rests := restsOf env names
  for thm in thms do
    let n := ns ++ toName thm
    let fail (why : String) : IO Unit := IO.println s!"bad {thm} {why.replace "\n" " "}"
    match env.find? n with
    | some (.thmInfo info) =>
      let ctx : Core.Context := { fileName := "<contract-check>", fileMap := default, maxHeartbeats := 0 }
      let r ← (((checkStatement thm ns params.toNat! info.type).run' {}).toIO ctx { env })
      match r.1 with
      | some why =>
        bad := true
        fail why
      | none =>
        let axs := axiomsBy env rests n
        let extra := axs.filter (!allowedAxioms.contains ·)
        if !extra.isEmpty then
          bad := true
          fail <| if extra.contains ``sorryAx then "its proof rests on `sorry`"
            else s!"its proof rests on the axioms {extra.toList}"
        else
          IO.println s!"ok {thm} {", ".intercalate (axs.toList.map toString)}"
          if thm == "current_data" then
            for (x, v) in witnesses info.value do
              let s ← (((ppExpr v).run' {}).toIO ctx { env })
              IO.println s!"value {x} {((toString s.1).replace "\n" " ").take 400}"
    | some _ => bad := true; fail "it is not a theorem"
    | none => bad := true; fail "there is no such theorem"
  match restsOnSorry env rests names with
  | some why => bad := true; IO.println s!"bad module {why}"
  | none => IO.println s!"ok module {names.size} declarations, none on `sorry`"
  if recheck then
    -- over what these modules import from elsewhere
    let mut new : Std.HashMap Name ConstantInfo := {}
    let mut imports : Array Import := #[]
    for (_, data) in own do
      for n in data.constNames, ci in data.constants do new := new.insert n ci
      for i in data.imports do
        unless own.any (·.1 == i.module) || imports.any (·.module == i.module) do imports := imports.push i
    let env0 ← importModules imports {} (trustLevel := 0)
    try
      discard <| env0.replay new
      IO.println s!"ok kernel {new.size} declarations checked again"
    catch ex =>
      bad := true
      IO.println s!"bad kernel {toString ex}"
  return if bad then 1 else 0

end TvmLean.ContractCheck

/-- On a thread of its own: its stack is that of `--tstack`, which the kernel needs for deep terms. -/
def main (args : List String) : IO UInt32 := do
  let t ← IO.asTask (TvmLean.ContractCheck.run args) .dedicated
  match t.get with
  | .ok rc => return rc
  | .error ex => IO.println s!"bad verify {ex}"; return 1
