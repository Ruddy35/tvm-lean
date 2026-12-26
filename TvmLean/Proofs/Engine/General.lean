import TvmLean.Proofs.Engine.Run

/-!
# The engine: the most general state of a shape

Two paths that come together again differ in the values they carry; at most places nothing that is asked of the run looks at them.
`general` makes of a state the most general one with the same code about to run, the same continuations and the same kinds of
values: each value a variable of its own, the data and the action list variables of which only is known what the end of a run
asks of them. The search (`solve`, Search.lean) proves that one, once, and the states that have its shape are instances:
the number of states to prove is that of the places of the code and the shapes of the stack there, not that of the paths.

A shape has few forms: a truth value is an integer, a slice starts at a variable. The instance stands for the same state of the VM
as the state itself (`Later.same`), by the equations below.
-/

namespace TvmLean.Engine

open TvmLean

theorem den_slice (c : Cell) (b o r : Nat) : (SVal.slice c b o r).den = (SVal.slice c (b + o) 0 r).den := by
  rw [SVal.den, SVal.den, Nat.add_zero]
theorem den_flag (p : Prop) (d : Decidable p) : (SVal.flag p d).den = (SVal.int (if p then -1 else 0)).den := by
  rw [SVal.den, SVal.den]
theorem den_some (c : Cell) : (SVal.cell c).den = (SVal.maybe (some c)).den := by rw [SVal.den, SVal.den]
theorem den_null : SVal.null.den = (SVal.maybe none).den := by rw [SVal.den, SVal.den]
theorem den_tuple {l l' : List SVal} (h : denList l = denList l') : (SVal.tuple l).den = (SVal.tuple l').den := by
  rw [SVal.den, SVal.den, h]
theorem denList_cons {v v' : SVal} {l l' : List SVal} (h : v.den = v'.den) (hl : denList l = denList l') :
    denList (v :: l) = denList (v' :: l') := by rw [denList, denList, h, hl]

theorem denStack_congr {l l' : List SVal} (h : denList l = denList l') : denStack l = denStack l' := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons v l' => simp [denList] at h
  | cons v l ih => cases l' with
    | nil => simp [denList] at h
    | cons v' l' =>
      simp only [denList, List.cons.injEq] at h
      rw [denStack, denStack, h.1, ih h.2]

theorem denOpt_congr {k k' : SCont} (h : k.den = k'.den) : denOpt (some k) = denOpt (some k') := by
  rw [denOpt.eq_def, denOpt.eq_def]; simp only [h]
theorem den_regs {c0 c0' c1 c2 c3 : Option SCont} {c4 c5 : Option Cell} {c7 : Option (List SVal)} (h : denOpt c0 = denOpt c0') :
    (SRegs.mk c0 c1 c2 c3 c4 c5 c7).den = (SRegs.mk c0' c1 c2 c3 c4 c5 c7).den := by rw [SRegs.den.eq_def, SRegs.den.eq_def]; simp only [h]
theorem den_code {s : Slice} {c : Code s} {r r' : SRegs} (h : r.den = r'.den) : (SCont.code s c r).den = (SCont.code s c r').den := by
  rw [SCont.den.eq_def, SCont.den.eq_def]; simp only [h]
theorem den_clo {s : Slice} {c : Code s} {r r' : SRegs} {l l' : List SVal} {na : Option Nat} (h : r.den = r'.den) (hl : denList l = denList l') :
    (SCont.clo s c r l na).den = (SCont.clo s c r' l' na).den := by rw [SCont.den.eq_def, SCont.den.eq_def]; simp only [h, hl]
theorem den_env {k k' : SCont} {r r' : SRegs} (hk : k.den = k'.den) (h : r.den = r'.den) : (SCont.env k r).den = (SCont.env k' r').den := by
  rw [SCont.den.eq_def, SCont.den.eq_def]; simp only [h, hk]
theorem den_whileCond {c b a a' : SCont} (h : a.den = a'.den) : (SCont.whileCond c b a).den = (SCont.whileCond c b a').den := by
  rw [SCont.den.eq_def, SCont.den.eq_def]; simp only [h]
theorem den_whileBody {c b a a' : SCont} (h : a.den = a'.den) : (SCont.whileBody c b a).den = (SCont.whileBody c b a').den := by
  rw [SCont.den.eq_def, SCont.den.eq_def]; simp only [h]
theorem den_untilBody {b a a' : SCont} (h : a.den = a'.den) : (SCont.untilBody b a).den = (SCont.untilBody b a').den := by
  rw [SCont.den.eq_def, SCont.den.eq_def]; simp only [h]
theorem den_repeatBody {b a a' : SCont} {n : Nat} (h : a.den = a'.den) : (SCont.repeatBody b a n).den = (SCont.repeatBody b a' n).den := by
  rw [SCont.den.eq_def, SCont.den.eq_def]; simp only [h]

/-- `Later` for a state that stands for the same: other forms of the values of the stack, of `c7` and of those the continuations carry, a
shorter chain of jumps. -/
theorem Later.same {Γ : Ctx} {n : Nat} {l l' : List SVal} {c0 c1 c2 c3 c0' c1' c2' c3' : SCont} {c4 c5 : Cell} {c7 c7' : List SVal}
    {cc cc' : SCont} {ch ch' : Nat} (hl : denList l = denList l') (h0 : c0.den = c0'.den) (h1 : c1.den = c1'.den) (h2 : c2.den = c2'.den)
    (h3 : c3.den = c3'.den) (h7 : denList c7 = denList c7') (hcc : cc.den = cc'.den) (hc : ch ≤ ch')
    (h : Later Γ n ⟨l', c0', c1', c2', c3', c4, c5, c7', cc', ch'⟩) : Later Γ n ⟨l, c0, c1, c2, c3, c4, c5, c7, cc, ch⟩ :=
  ⟨fun m hm x hd => h.good m hm x ⟨by rw [hd.stack]; exact denStack_congr hl,
    by rw [hd.regs]; simp only [SState.regs, h0, h1, h2, h3, h7], by rw [hd.cc]; exact hcc, hd.cp, hd.gv, hd.libs, hd.mll,
    Nat.le_trans hd.chain hc, hd.com⟩⟩

open Lean Meta

/-- The `k`-th of the variables a generalization makes, before they are in a context. -/
def genVar (k : Nat) : Expr := .fvar ⟨.num `_engine_gen k⟩

/-- The variables made: names, types, what each is in the state. -/
abbrev GenM := StateRefT (Array (Name × Expr × Expr)) MetaM

def genNew (nm : Name) (ty v : Expr) : GenM Expr := do
  let k := (← get).size
  modify (·.push (nm, ty, v))
  return genVar k

/-- A part of a state generalized: `pat` with the variables, `inst` their instance, the proof that the part and the instance
stand for the same (`none`: they are the same term). -/
structure GenPart where
  pat : Expr
  inst : Expr
  pf : Option Expr := none
  deriving Inhabited

/-- How much a generalization forgets. -/
structure GenOpts where
  /-- The variables around the search: `c7` keeps the values made of them (with `keep` the stack too). -/
  roots : FVarId → Bool
  /-- The values made of the variables around stay everywhere: what the invariant speaks of (the fields of the data). -/
  keep : Bool := false
  /-- What is known of the variables in a cell half built that stays (its term over the new variables), with the proofs: an amount in it is short. Without it
  such a cell is a variable. -/
  built : Option (IO.Ref (Array (Nat × Expr × Expr))) := none
  /-- A proof that a cell is ordinary (`c.special = false`), if it is seen at once: that stays known of its variable (it may become the data). -/
  ordinary : Expr → MetaM (Option Expr) := fun _ => return none
  /-- Of these values, which stay. -/
  stays : Expr → Bool := fun _ => true
  /-- The data, and the variable made of it: a slice of the data stays one of them. -/
  data : Option (Expr × Expr) := none
  /-- Also the integers written out, and whether an optional cell is there. -/
  wide : Bool := false
  /-- The values that the loops around leave as they are (`Cx.fixed`): they stay. -/
  fixed : Std.HashSet Expr := {}

/-- Whether one of the variables of `e` is such: every subterm once (`Expr.hasAnyFVar` goes through a shared one as many times as it occurs). -/
def anyFVar (e : Expr) (p : FVarId → Bool) : Bool := (e.find? fun x => x.isFVar && p x.fvarId!).isSome

def denOf (v : Expr) : Expr := mkApp (mkConst ``SVal.den) v

/-- The parameters of the run, over the variables around, with any seed put there by `RANDU256` or `SETRAND` (`seeded`, by its name: RulesRare.lean). -/
def genSeeded (o : GenOpts) (p : Expr) : (fuel : Nat := 100) → GenM (Option Expr)
  | 0 => return none
  | fuel + 1 => do
    let (`TvmLean.Engine.seeded, #[q, v]) := p.getAppFnArgs | return none
    let some q' ← (if q.isAppOf `TvmLean.Engine.seeded then genSeeded o q fuel else return if anyFVar q (!o.roots ·) then none else some q) | return none
    return some (mkApp2 p.getAppFn q' (← genNew `seed (mkConst ``Value) v))

mutual

/-- A value of the stack (`reg`: of `c7`) generalized; `fuel` bounds its size. -/
def genValue (o : GenOpts) (reg : Bool) (fuel : Nat) (v : Expr) : GenM GenPart := do
  let fuel + 1 := fuel | throwError "engine: a state too large"
  let same : GenPart := { pat := v, inst := v }
  let int := mkConst ``Int; let nat := mkConst ``Nat; let cell := mkConst ``Cell
  let optCell := mkApp (mkConst ``Option [0]) cell
  if o.fixed.contains v then return same
  if (reg || o.keep) && v.hasFVar && !anyFVar v (fun x => !o.roots x) && o.stays v &&
      !(o.wide && o.built.isSome && v.isAppOf ``SVal.builder) then return same
  -- a value written out (a numeral, a constant of the code, an empty builder)
  if !v.hasFVar && !o.wide then return same
  let f := v.getAppFn
  match v.getAppFnArgs with
  | (``SVal.int, #[n]) =>
    return { pat := mkApp f (← genNew `i int n), inst := v }
  | (``SVal.flag, #[p, d]) =>
    let n := mkApp5 (mkConst ``ite [1]) int p d (toExpr (-1 : Int)) (toExpr (0 : Int))
    let g := mkConst ``SVal.int
    return { pat := mkApp g (← genNew `i int n), inst := mkApp g n, pf := some (mkApp2 (mkConst ``den_flag) p d) }
  | (``SVal.null, _) =>
    let n := mkApp (mkConst ``Option.none [0]) cell
    let g := mkConst ``SVal.maybe
    return { pat := mkApp g (← genNew `o optCell n), inst := mkApp g n, pf := some (mkConst ``den_null) }
  | (``SVal.cell, #[c]) =>
    if !o.wide then
      let k := (← get).size
      let x ← genNew `c cell c
      if (← get).size > k then
        if let some ref := o.built then if let some h ← o.ordinary c then
          ref.modify (·.push (k, .lam `x cell (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp (mkConst ``Cell.special) (.bvar 0)) (mkConst ``Bool.false)) .default, h))
      return { pat := mkApp f x, inst := v }
    let n := mkApp2 (mkConst ``Option.some [0]) cell c
    let g := mkConst ``SVal.maybe
    return { pat := mkApp g (← genNew `o optCell n), inst := mkApp g n, pf := some (mkApp (mkConst ``den_some) c) }
  | (``SVal.maybe, #[c]) => return { pat := mkApp f (← genNew `o optCell c), inst := v }
  | (``SVal.builder, #[b]) =>
    -- (where there are many shapes a cell half built is a variable: a loop that puts it together makes another at every turn)
    if let some ref := (if o.wide then none else o.built) then
      let own := ((collectFVars {} b).fvarIds.filter (!o.roots ·)).map mkFVar
      if own.size ≤ 6 && !b.isFVar then
        let mut news := #[]
        for x in own do
          let k := (← get).size
          news := news.push (← genNew (← x.fvarId!.getUserName) (← inferType x) x)
          for d in ← getLCtx do
            if d.isImplementationDetail || !d.type.isAppOfArity ``LT.lt 4 || !d.type.containsFVar x.fvarId! then continue
            let n := d.type.getArg! 2
            if n.isApp && n.appFn!.isConst && (d.type.getArg! 3).nat? == some 16 && !anyFVar d.type (fun y => y != x.fvarId! && !o.roots y) then
              ref.modify (·.push (k, .lam `x (← inferType x) (d.type.abstract #[x]) .default, d.toExpr))
        return { pat := mkApp f (b.replaceFVars own news), inst := v }
    return { pat := mkApp f (← genNew `b (mkConst ``Builder) b), inst := v }
  | (``SVal.any, #[x]) =>
    -- (the parameters of the run with another seed stay what they are)
    if x.isAppOfArity ``Value.tuple 1 then if let some p ← genSeeded o x.appArg! then return { pat := mkApp f (mkApp x.appFn! p), inst := v }
    return { pat := mkApp f (← genNew `v (mkConst ``Value) x), inst := v }
  | (``SVal.slice, #[c, b, off, r]) =>
    let plain := off.nat? == some 0 || off.rawNatLit? == some 0
    let b' := if plain then b else mkApp2 (mkConst ``Nat.add) b off
    let zero := if plain then off else mkNatLit 0
    -- (a place in the data is kept with it)
    let dataVar? := o.data.bind fun (d, x) => if d == c then some x else none
    if let some x := dataVar? then
      if !b.hasFVar && !r.hasFVar then return { pat := mkApp4 f x b off r, inst := v }
    let c' ← match dataVar? with
      | some x => pure x
      | none => genNew `c cell c
    let pat := mkApp4 f c' (← genNew `p nat b') zero (← genNew `r nat r)
    return { pat, inst := mkApp4 f c b' zero r, pf := if plain then none else some (mkApp4 (mkConst ``den_slice) c b off r) }
  | (``SVal.tuple, #[l]) =>
    let g ← genValues o reg fuel l
    return { pat := mkApp f g.pat, inst := mkApp f g.inst, pf := g.pf.map fun h => mkApp3 (mkConst ``den_tuple) l g.inst h }
  | _ => return same

def genValues (o : GenOpts) (reg : Bool) (fuel : Nat) (l : Expr) : GenM GenPart := do
  let fuel + 1 := fuel | throwError "engine: a state too large"
  match l.getAppFnArgs with
  | (``List.cons, #[_, v, t]) =>
    let g ← genValue o reg fuel v
    let h ← genValues o reg fuel t
    let cons := l.appFn!.appFn!
    let pf := if g.pf.isNone && h.pf.isNone then none else
      let rs := h.pf.getD (mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``List [0]) (mkConst ``Value)) (mkApp (mkConst ``denList) t))
      some (mkApp6 (mkConst ``denList_cons) v g.inst t h.inst (g.pf.getD (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Value) (denOf v))) rs)
    return { pat := mkApp2 cons g.pat h.pat, inst := mkApp2 cons g.inst h.inst, pf }
  | (``List.nil, _) => return { pat := l, inst := l }
  | _ =>
    -- values nothing is known of, their number neither (`c7` where a handler starts)
    if !l.hasFVar || (reg && !anyFVar l (!o.roots ·)) then return { pat := l, inst := l }
    return { pat := ← genNew `l (mkApp (mkConst ``List [0]) (mkConst ``SVal)) l, inst := l }

end

theorem den_any (v : SVal) : v.den = (SVal.any v.den).den := by rw [SVal.den]

/-- The value `v` with the constructor `k` (a truth value as an integer, null or a cell as an optional cell, anything as any value). -/
def valueAs (k : Name) (v : Expr) : Option GenPart := do
  let cell := mkConst ``Cell
  if v.getAppFn.constName? == some k then return { pat := v, inst := v }
  if k == ``SVal.any then return { pat := v, inst := mkApp (mkConst ``SVal.any) (denOf v), pf := some (mkApp (mkConst ``den_any) v) }
  match v.getAppFnArgs with
  | (``SVal.flag, #[p, d]) =>
    guard (k == ``SVal.int)
    return { pat := v, inst := mkApp (mkConst ``SVal.int) (mkApp5 (mkConst ``ite [1]) (mkConst ``Int) p d (toExpr (-1 : Int)) (toExpr (0 : Int))), pf := some (mkApp2 (mkConst ``den_flag) p d) }
  | (``SVal.null, _) =>
    guard (k == ``SVal.maybe)
    return { pat := v, inst := mkApp (mkConst ``SVal.maybe) (mkApp (mkConst ``Option.none [0]) cell), pf := some (mkConst ``den_null) }
  | (``SVal.cell, #[c]) =>
    guard (k == ``SVal.maybe)
    return { pat := v, inst := mkApp (mkConst ``SVal.maybe) (mkApp2 (mkConst ``Option.some [0]) cell c), pf := some (mkApp (mkConst ``den_some) c) }
  | _ => none

/-- The constructor of any of two kinds of values. -/
def kindOf (a b : Name) : Name :=
  let opt := #[``SVal.null, ``SVal.cell, ``SVal.maybe]
  let int := #[``SVal.int, ``SVal.flag]
  if a == b then a else if opt.contains a && opt.contains b then ``SVal.maybe else if int.contains a && int.contains b then ``SVal.int else ``SVal.any

/-- The constructors of the values of a list, the top first. -/
def kindsOf (l : Expr) : Array Name := Id.run do
  let mut l := l
  let mut out := #[]
  while l.isAppOfArity ``List.cons 3 do
    out := out.push ((l.getArg! 1).getAppFn.constName?.getD .anonymous)
    l := l.appArg!
  return out

/-- The list `l` of values with these constructors. -/
def listAs (ks : List Name) (l : Expr) : Option GenPart :=
  match ks with
  | [] => some { pat := l, inst := l }
  | k :: ks => do
    guard (l.isAppOfArity ``List.cons 3)
    let v := l.getArg! 1
    let t := l.appArg!
    let g ← valueAs k v
    let h ← listAs ks t
    let pf := if g.pf.isNone && h.pf.isNone then none else
      let rs := h.pf.getD (mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``List [0]) (mkConst ``Value)) (mkApp (mkConst ``denList) t))
      some (mkApp6 (mkConst ``denList_cons) v g.inst t h.inst (g.pf.getD (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Value) (denOf v))) rs)
    return { pat := l, inst := mkApp2 l.appFn!.appFn! g.inst h.inst, pf }

/-- A continuation generalized: the values it carries, itself and those it returns to, and the count of a `REPEAT`. -/
def genCont (o : GenOpts) (fuel : Nat) (k : Expr) : GenM GenPart := do
  let fuel + 1 := fuel | throwError "engine: a state too large"
  let same : GenPart := { pat := k, inst := k }
  let reflRegs (r : Expr) := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``OrdCregs) (mkApp (mkConst ``SRegs.den) r)
  let contTy := mkConst ``SCont
  -- the saved `c0`
  let regs (r : Expr) : GenM GenPart := do
    let same : GenPart := { pat := r, inst := r }
    unless r.isAppOfArity ``SRegs.mk 7 do return same
    let a := r.getAppArgs
    let (``Option.some, #[_, k0]) := a[0]!.getAppFnArgs | return same
    let g ← genCont o fuel k0
    let some' (e : Expr) := mkApp2 (mkConst ``Option.some [0]) contTy e
    let inst := mkAppN r.getAppFn (a.set! 0 (some' g.inst))
    let pf := g.pf.map fun h => mkAppN (mkConst ``den_regs) (#[a[0]!, some' g.inst] ++ a[1:7].toArray ++ #[mkApp3 (mkConst ``denOpt_congr) k0 g.inst h])
    return { pat := mkAppN r.getAppFn (a.set! 0 (some' g.pat)), inst, pf }
  let f := k.getAppFn
  -- a loop: what comes after it
  let after (lem : Name) (a : Array Expr) (i : Nat) (count? : Option Nat := none) : GenM GenPart := do
    let g ← genCont o fuel a[i]!
    let mut p := a.set! i g.pat
    if let some j := count? then
      if o.wide || a[j]!.hasFVar then p := p.set! j (← genNew `k (mkConst ``Nat) a[j]!)
    let pre := a[0:i].toArray
    return { pat := mkAppN f p, inst := mkAppN f (a.set! i g.inst)
             pf := g.pf.map fun h => mkAppN (mkConst lem) (pre ++ #[a[i]!, g.inst] ++ a[i+1:].toArray ++ #[h]) }
  match k.getAppFnArgs with
  | (``SCont.code, #[s, c, r]) =>
    let g ← regs r
    return { pat := mkApp3 f s c g.pat, inst := mkApp3 f s c g.inst, pf := g.pf.map fun h => mkApp5 (mkConst ``den_code) s c r g.inst h }
  | (``SCont.clo, #[s, c, r, l, na]) =>
    let g ← regs r
    let h ← genValues o false fuel l
    let pf := if g.pf.isNone && h.pf.isNone then none else
      some (mkAppN (mkConst ``den_clo) #[s, c, r, g.inst, l, h.inst, na, g.pf.getD (reflRegs r),
        h.pf.getD (mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``List [0]) (mkConst ``Value)) (mkApp (mkConst ``denList) l))])
    return { pat := mkApp5 f s c g.pat h.pat na, inst := mkApp5 f s c g.inst h.inst na, pf }
  | (``SCont.env, #[k', r]) =>
    let g ← genCont o fuel k'
    let h ← regs r
    let pf := if g.pf.isNone && h.pf.isNone then none else
      some (mkAppN (mkConst ``den_env) #[k', g.inst, r, h.inst, g.pf.getD (reflCont k'), h.pf.getD (reflRegs r)])
    return { pat := mkApp2 f g.pat h.pat, inst := mkApp2 f g.inst h.inst, pf }
  | (``SCont.whileCond, a) => after ``den_whileCond a 2
  | (``SCont.whileBody, a) => after ``den_whileBody a 2
  | (``SCont.untilBody, a) => after ``den_untilBody a 1
  | (``SCont.repeatBody, a) => after ``den_repeatBody a 1 (some 2)
  | (``SCont.any, #[c]) =>
    if c.isFVar then return { pat := mkApp f (← genNew `k (mkConst ``Continuation) c), inst := k }
    return same
  | _ => return same
where
  reflCont (k : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Continuation) (mkApp (mkConst ``SCont.den) k)

end TvmLean.Engine
