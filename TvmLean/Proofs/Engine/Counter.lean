import TvmLean.Proofs.Engine.Whose
import TvmLean.Proofs.Engine.Kept
import TvmLean.Proofs.Tx.Counter

/-!
# The engine: the counter of the data

What a path knows of a number of the body that is one of the data (`countsOf`), whether the new data have a greater one there (`numAfter`), and from both the proof of
`Tx.CounterBy` (`countData?`): of wallets, whose signed messages carry a number (`seqno`) that the data must have and that grows then.
-/

namespace TvmLean.Engine

open TvmLean TvmLean.Tx Check

variable {new old c : Cell} {l : List Part} {T : BitString} {a n p q r w : Nat} {e : Env}

/-- A number put after the parts `l` is the one at that place. -/
theorem Rem.num {m : Nat} (h : Rem new l (natToBits a n ++ T)) (hm : 2 ^ n = m) : (Place.mk l (.bits n)).num new = a % m := by
  obtain ⟨A, h1, h2⟩ := h
  unfold AtBit at h2
  have e1 : Place.get ⟨l, .bits n⟩ new = natToBits a n := by
    unfold Place.get
    simp only [Part.size, h2]
    rw [h1]
    have := extract_mid A (natToBits a n) T
    rwa [natToBits_size a n] at this
  rw [Place.num, e1, bitsToNat_natToBits, hm]

/-- The number at a place, as the code reads it. -/
theorem num_read (h : AtBit c l p) : (Place.mk l (.bits n)).num c = bitsToNat (Slice.readBits ⟨c, p, q⟩ n) := by
  unfold AtBit at h
  unfold Place.num Place.get
  simp only [Part.size, h]
  rfl

/-- A number of so many bits is less than this. -/
theorem read_lt {m : Nat} (s : Slice) (hm : 2 ^ n = m) : bitsToNat (Slice.readBits s n) < m := by
  have h := bitsToNat_lt (Slice.readBits s n)
  have hs : (Slice.readBits s n).size ≤ n := by simp [Slice.readBits]; omega
  rw [← hm]
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hs)

/-- Bits read in a cell that is a part of the bits of another one (what is signed, cut out before it is read): those of that one. -/
theorem read_part {c : Cell} {rs : Array Cell} {K b r' : Nat} (h : b + n ≤ (Cell.mkOrdinary (Slice.readBits ⟨c, p, r⟩ K) rs).bits.size) :
    Slice.readBits ⟨Cell.mkOrdinary (Slice.readBits ⟨c, p, r⟩ K) rs, b, r'⟩ n = Slice.readBits ⟨c, p + b, r⟩ n := by
  simp only [Slice.readBits, Cell.mkOrdinary, Array.size_extract, Array.extract_extract] at *
  congr 1 <;> omega

/-- The message carries the number of the data: read in the body after `q` bits, and in the data after the parts `l`. -/
theorem counted_of {k k' x : Nat} {b : Slice} (hb : e.body = b) (hp : p = b.bitPos + q) (ho : AtBit old l x)
    (h : bitsToNat (Slice.readBits ⟨b.cell, p, k⟩ w) = bitsToNat (Slice.readBits ⟨old, x, k'⟩ n)) : Counted ⟨l, .bits n⟩ w q e old := by
  subst hb hp
  exact Eq.trans h (num_read ho).symm

/-- An ordinary cell read again is the cell itself. -/
theorem of_resolved {libs : Array Cell} {gv : Nat} {P : Cell → Prop} (h : c.special = false) (hp : P (resolvedCell libs gv c)) : P c := by
  have e : resolvedCell libs gv c = c := by unfold resolvedCell; rw [VM.libraryResolveLoads_ordinary _ _ _ _ h]
  rwa [e] at hp

theorem le_none : (Place.mk l (.bits 0)).num old ≤ (Place.mk l (.bits 0)).num new := by rw [num_none, num_none]; exact Nat.le_refl _
theorem le_of_num {s : Place} {x y : Nat} (ho : s.num old = x) (hn : s.num new = y) (h : x ≤ y) : s.num old ≤ s.num new := by rw [ho, hn]; exact h
theorem le_of_same (h : (Place.mk l (.bits n)).Same new old) : (Place.mk l (.bits n)).num old ≤ (Place.mk l (.bits n)).num new := Nat.le_of_eq (num_same h).symm
theorem not_ext (h : e.kind = .internal) : e.kind ≠ .external := by rw [h]; decide
theorem clock_not_ext (h : e.kind = .tick ∨ e.kind = .tock) : e.kind ≠ .external := by rcases h with h | h <;> rw [h] <;> decide

open Lean Meta

/-- A number of the body that is one of the data: its place there, so many bits after so many of the body, the number as the data have it (`hs : s.num old = num`), and the
proof of `Tx.Counted`. -/
structure Count where
  parts : Array Part
  width : Nat
  w : Nat
  q : Nat
  num : Expr
  hs : Expr
  pf : Expr

def Count.place (c : Count) : Place := ⟨c.parts.toList, .bits c.width⟩

/-- The numbers read in the cell `c` within `e`: the number, the position, the references before, the width. -/
def readsOf (c e : Expr) : Array (Expr × Expr × Expr × Nat) := Id.run do
  let mut out := #[]
  let mut seen : Std.HashSet Expr := {}
  let mut todo := #[e]
  while !todo.isEmpty do
    let x := todo.back!
    todo := todo.pop
    if seen.contains x then continue
    seen := seen.insert x
    if x.isAppOfArity ``bitsToNat 1 then
      if let (``Slice.readBits, #[s, n]) := x.appArg!.getAppFnArgs then
        if let (``Slice.mk, #[d, p, q]) := s.getAppFnArgs then
          if d == c then if let some n := lit? n then
            out := out.push (x, p, q, n)
            continue
    match x with
    | .app f a => todo := (todo.push f).push a
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return out

/-- `s.num c = x`, `x` the number read at the bit `p` of `c`: its place, if the reads of the path say it. -/
def placeOfRead (c x p q : Expr) (n : Nat) : MetaM (Option (Array Part × Expr)) := do
  let some f ← atPos c (withLits p) 1000 | return none
  let pl := toExpr (Place.mk f.parts.toList (.bits n))
  let ty ← mkEq (mkApp2 (mkConst ``Place.num) pl c) x
  return some (f.parts, mkExpectedPropHint (mkAppN (mkConst ``num_read) #[c, f.list, toExpr n, p, q, f.pf]) ty)

/-- `e` with the sizes of constants of the code (the bits of an operation that `SDBEGINS` has compared) written out: the same term by definition. -/
def withSizes (e : Expr) : MetaM Expr := do
  let found ← IO.mkRef (#[] : Array Expr)
  e.forEach fun x => do
    if x.isAppOfArity ``Array.size 2 && !x.hasFVar && !x.hasMVar && !x.hasLooseBVars then found.modify (·.push x)
  let mut e := e
  for x in ← found.get do
    if let .lit (.natVal n) ← kwhnf x then e := e.replace fun y => if y == x then some (toExpr n) else none
  return withLits e

/-- So many bits after the start of the body. -/
def bitsAfter (p body : Expr) : (fuel : Nat := 100) → Option Nat
  | 0 => none
  | fuel + 1 => do
    if p == mkApp (mkConst ``Slice.bitPos) body then return 0
    let (``HAdd.hAdd, #[_, _, _, _, a, b]) := p.getAppFnArgs | none
    return (← bitsAfter a body fuel) + (← lit? b)

/-- The numbers read in the cell `c` within `e`, in it or in a part of its bits cut out before (`read_part`): the number, the position in `c`, the references, the width, and the proof that the
number is the one read there (none: it is this one). -/
def readsBelow (c e : Expr) : MetaM (Array (Expr × Expr × Expr × Nat × Option Expr)) := do
  let mut out := (readsOf c e).map fun (x, p, r, n) => (x, p, r, n, none)
  let parts : IO.Ref (Std.HashSet Expr) ← IO.mkRef {}
  e.forEach fun x => do
    if let (``Cell.mkOrdinary, #[b, _]) := x.getAppFnArgs then if let (``Slice.readBits, #[s, _]) := b.getAppFnArgs then
      if let (``Slice.mk, #[d, _, _]) := s.getAppFnArgs then if d == c && !x.hasLooseBVars then parts.modify (·.insert x)
  for d in (← parts.get).toArray do
    let (``Cell.mkOrdinary, #[b, rs]) := d.getAppFnArgs | continue
    let (``Slice.readBits, #[s, K]) := b.getAppFnArgs | continue
    let (``Slice.mk, #[_, p, r]) := s.getAppFnArgs | continue
    for (x, a, r', n) in readsOf d e do
      let some h ← omegaCast? (← mkLe (mkNatAdd a (toExpr n)) (← mkAppM ``Array.size #[mkApp (mkConst ``Cell.bits) d])) | continue
      let pf ← mkCongrArg (mkConst ``bitsToNat) (mkAppN (mkConst ``read_part) #[toExpr n, p, r, c, rs, K, a, r', h])
      out := out.push (x, mkNatAdd p a, r, n, some pf)
  out.mapM fun (x, p, r) => return (x, ← withSizes p, r)

/-- The numbers of the body that the path has compared with one of the data and found the same. -/
def countsOf (A : About) : MetaM (Array Count) := do
  let body ← whnfR (A.e.getArg! 4)
  let cell := mkApp (mkConst ``Slice.cell) body
  let mut out : Array Count := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := d.type
    unless (ty.find? (· == cell)).isSome && (ty.find? (·.isAppOfArity ``bitsToNat 1)).isSome do continue
    let ours := readsOf A.old ty
    if ours.isEmpty then continue
    let theirs ← readsBelow cell ty
    for (y, x, k', n) in ours do
      let some (parts, hs) ← placeOfRead A.old y x k' n | continue
      for (z, p, k, w, via) in theirs do
        let some q := bitsAfter p body | continue
        if out.any fun c => c.parts == parts && c.width == n && c.w == w && c.q == q then continue
        let some h ← omegaCast? (← mkEq z y) | continue
        let h ← match via with | some e => mkEqTrans (← mkEqSymm e) h | none => pure h
        let some f ← atPos A.old (withLits x) 1000 | continue
        let some hp ← omegaCast? (← mkEq p (mkNatAdd (mkApp (mkConst ``Slice.bitPos) body) (toExpr q))) | continue
        let pf := mkAppN (mkConst ``counted_of) #[A.old, f.list, toExpr n, p, toExpr q, toExpr w, A.e, k, k', x, body, ← mkEqRefl body, hp, f.pf, h]
        out := out.push { parts, width := n, w, q, num := y, hs, pf }
  return out

/-- What is known of the number at a place of new data: the same as that of the cell they are made of, or this one (`s.num new = v`). -/
inductive NumNow where
  | same (pf : Expr)
  | is (v pf : Expr)

/-- The number after the parts, in `n` bits, of the new data `new` (`S`: what stays in them of the cell they are made of). -/
def numAfter (S : Stays) (parts : Array Part) (n : Nat) (new : Expr) : MetaM (Option NumNow) := do
  if let some h := S.same? parts.toList (.bits n) then return some (.same h)
  let some (_, _, a, T, h) := S.puts.find? fun x => x.1 == parts && x.2.1 == n | return none
  let m := toExpr (2 ^ n)
  let hm := mkExpectedPropHint (← mkEqRefl m) (← mkEq (← mkAppM ``HPow.hPow #[toExpr 2, toExpr n]) m)
  return some (.is (← mkAppM ``HMod.hMod #[a, m]) (mkAppN (mkConst ``Rem.num) #[new, toExpr parts.toList, T, a, toExpr n, m, h, hm]))

/-- `x < 2 ^ n` of a number read in `n` bits. -/
def readLt? (x : Expr) (n : Nat) : MetaM (Option Expr) := do
  let (``Slice.readBits, #[t, k]) := x.appArg!.getAppFnArgs | return none
  let m := toExpr (2 ^ n)
  let hm := mkExpectedPropHint (← mkEqRefl m) (← mkEq (← mkAppM ``HPow.hPow #[toExpr 2, k]) m)
  return some (mkExpectedPropHint (mkAppN (mkConst ``read_lt) #[k, m, t, hm]) (← mkLt x m))

/-- `s.num base ≤ s.num new`, for the number of `n` bits after the parts. -/
def notLess? (parts : Array Part) (n : Nat) (base new : Expr) : MetaM (Option Expr) := do
  let pl := toExpr (Place.mk parts.toList (.bits n))
  let num (c : Expr) : Expr := mkApp2 (mkConst ``Place.num) pl c
  -- (a counter of no bits: `CounterBy.noExternal`)
  if n == 0 then return some (mkExpectedPropHint (mkAppN (mkConst ``le_none) #[new, base, toExpr parts.toList]) (← mkLe (num base) (num new)))
  if base == new then return some (mkExpectedPropHint (mkApp (mkConst ``Nat.le_refl) (num base)) (← mkLe (num base) (num new)))
  match ← numAfter (← staysOf base new) parts n new with
  | none => return none
  | some (.same h) => return some (mkAppN (mkConst ``le_of_same) #[new, base, toExpr parts.toList, toExpr n, h])
  | some (.is v hv) =>
    for (x, p, q, k) in readsOf base v do
      unless k == n do continue
      let some (ps, hs) ← placeOfRead base x p q k | continue
      unless ps == parts do continue
      let some h ← omegaCast? (← mkLe x v) (← readLt? x n).toArray | continue
      return some (mkAppN (mkConst ``le_of_num) #[new, base, pl, x, v, hs, hv, h])
    return none

/-- `notLess?` for new data made of the cell `base` read again (`resolvedCell`): of an ordinary cell (`hs`) that is the cell itself. -/
def notLessOf? (parts : Array Part) (n : Nat) (base hs new : Expr) : MetaM (Option Expr) := do
  let some r := new.find? fun x => x.isAppOfArity ``resolvedCell 3 && x.appArg! == base | notLess? parts n base new
  let some h ← notLess? parts n r new | return none
  let num (c : Expr) : Expr := mkApp2 (mkConst ``Place.num) (toExpr (Place.mk parts.toList (.bits n))) c
  let P ← withLocalDeclD `x (mkConst ``Cell) fun x => do mkLambdaFVars #[x] (← mkLe (num x) (num new))
  return some (mkExpectedPropHint (mkAppN (mkConst ``of_resolved) #[base, r.getArg! 0, r.getArg! 1, P, hs, h]) (← mkLe (num base) (num new)))

/-- `Tx.Moves`: the message carries the number of the data, and the new data have a greater one. -/
def moves? (A : About) (c : Count) (new : Expr) : MetaM (Option Expr) := do
  let some (.is v hv) ← numAfter (← staysOf A.old new) c.parts c.width new | return none
  let some h ← omegaCast? (← mkLt c.num v) (← readLt? c.num c.width).toArray | return none
  return some (mkAppN (mkConst ``moves_of) #[toExpr c.place, toExpr c.w, toExpr c.q, A.e, A.old, new, c.num, v, c.pf, c.hs, hv, h])

/-- That the message is no external one, by the kind of the transaction. -/
def notExternal? (A : About) : MetaM (Option Expr) := do
  if let some (_, h) ← clockBy A then
    -- (`isClock old e h`)
    return some (mkApp2 (mkConst ``clock_not_ext) A.e h.appArg!)
  unless (A.e.getArg! 0).isConstOf ``MsgKind.internal do return none
  return some (mkApp2 (mkConst ``not_ext) A.e (← isInternal A.e))

/-- What the rule `Tx.CounterBy s w q w' q' W` asks of the data `new` that were changed (`Tx.CountData`): from the data of the middle of the run they are made of (`Counts`), by the number
the message carries, or by one of `W`, who told it (`told`: the proof of `Tx.Authorised W e old`). `R`: the arguments `s`, `w`, `q`, `w'`, `q'`, `W` of the rule. -/
def countData? (A : About) (told : MetaM (Option Expr)) (R : Array Expr) (new : Expr) : MetaM (Except String Expr) := do
  let some s := placeOf R[0]! | return .error "a counter at a place that is not written out"
  let .bits n := s.part | return .error "a counter that is no number of so many bits"
  let parts := s.after.toArray
  let imp := R ++ #[A.e, A.old, new]
  for d in ← getLCtx do
    if d.isImplementationDetail || !d.type.isAppOfArity ``GuardData 7 then continue
    let a := d.type.getAppArgs
    unless a[0]!.isAppOfArity ``Counts 8 do continue
    let h := mkAppN (mkConst ``GuardData.count) (#[a[1]!, a[2]!, a[3]!, R[5]!, A.e, A.old] ++ R[0:5].toArray ++ #[a[6]!, d.toExpr])
    if a[6]! == new then return .ok h
    if let some hn ← notLessOf? parts n a[6]! (mkAppN (mkConst ``GuardData.special) #[a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!,
        mkAppN (mkConst ``GuardData.ordinary) (#[a[1]!, a[2]!, a[3]!, R[5]!, A.e, A.old] ++ R[0:5].toArray ++ #[a[6]!, d.toExpr])]) new then return .ok (mkAppN (mkConst ``CountData.trans) (imp ++ #[a[6]!, h, hn]))
  let external := (A.e.getArg! 0).isConstOf ``MsgKind.external
  let some w := R[if external then 1 else 3]!.nat? | return .error "a counter of so many bits as are not written out"
  let some q := R[if external then 2 else 4]!.nat? | return .error "a counter after so many bits as are not written out"
  let kind := (A.e.getArg! 0)
  for c in ← (if external || kind.isConstOf ``MsgKind.internal then countsOf A else pure #[]) do
    if c.parts == parts && c.width == n && c.w == w && c.q == q then
      if let some h ← moves? A c new then 
        let hk := mkExpectedPropHint (← mkEqRefl kind) (← mkEq (mkApp (mkConst ``Env.kind) A.e) kind)
        return .ok (mkAppN (mkConst (if external then ``CountData.moved else ``CountData.movedInside)) (imp ++ #[hk, h]))
  if external then return .error "an external message that does not carry the counter, or leaves it as it is"
  let some hle ← notLess? parts n A.old new | return .error "nothing shows that the counter becomes no smaller"
  if let some (_, h) ← clockBy A then return .ok (mkAppN (mkConst ``CountData.clock) (imp ++ #[h.appArg!, hle]))
  let some h ← told | return .error "a message of nobody named that does not carry the counter, or leaves it as it is"
  return .ok (mkAppN (mkConst ``CountData.told) (imp ++ #[← isInternal A.e, hle, h]))

/-- `Tx.CounterBy s w q w' q' W e old new acts` of the end of a run. `hn`: that `new` is an ordinary cell. -/
def counterBy? (A : About) (told : MetaM (Option Expr)) (R : Array Expr) (new acts hn : Expr) : MetaM (Except String Expr) := do
  let imp := R ++ #[A.e, A.old]
  if new == A.old && (acts.isConstOf ``emptyActs || acts.isConstOf ``Cell.empty) then
    let some hk ← notExternal? A | return .error "an external message that leaves the data as they are"
    return .ok (mkAppN (mkConst ``CounterBy.idle) (imp ++ #[acts, hk, ← mkEqRefl acts]))
  match ← countData? A told R new with
  | .ok h => return .ok (mkAppN (mkConst ``CounterBy.of_data) (imp ++ #[new, acts, hn, h]))
  | .error why => return .error why

/-- For the log of the run that looks for the counter: the numbers of the data the message carries, each with whether the new data have a greater one there (`null`: the run changed the
data in a loop, and nothing is known of them here); the numbers of the data that become no smaller, and the parts from which on nothing changes. -/
def countsJson (A : About) (new : Expr) : MetaM Json := do
  let part (l : Array Part) : Json := (placeJson ⟨l.toList, .msgAddr⟩).getObjValD "after"
  let ours := if new == A.old then true else new.isAppOf ``Builder.finalize
  if (← IO.getEnv "ENGINE_MASTERS") == some "2" then
    let body ← whnfR (A.e.getArg! 4)
    let cell := mkApp (mkConst ``Slice.cell) body
    for d in ← getLCtx do
      if !d.isImplementationDetail && (← isProp d.type) && (d.type.find? (· == cell)).isSome && d.type.sizeWithoutSharing < 400 || !d.isImplementationDetail && !(readsOf A.old d.type).isEmpty then
        logLine s!"    [body] {((← ppExpr d.type).pretty 1000000).take 400}"
    logLine s!"    [new] {((← ppExpr new).pretty 1000000).take 900}"
    for d in ← getLCtx do
      if !d.isImplementationDetail && (d.type.find? (·.isAppOf ``Array.size)).isSome && (d.type.find? (· == cell)).isNone then logLine s!"    [size] {((← ppExpr d.type).pretty 1000000).take 200}"
    for (ps, n, a, _, _) in (← staysOf A.old new).puts do logLine s!"    [put] {repr ps.toList} {n} {((← ppExpr a).pretty 1000000).take 300}"
  let mut carried := #[]
  for c in ← countsOf A do
    let grows ← if new == A.old then pure (toJson false) else if ours then pure (toJson (← moves? A c new).isSome) else pure Json.null
    carried := carried.push (Json.mkObj [("after", part c.parts), ("width", c.width), ("w", c.w), ("q", c.q), ("grows", grows)])
  let mut kept := #[]
  let mut rest := Json.null
  if new != A.old && ours then
    let S ← staysOf A.old new
    rest := (S.rest?.map (part ·.1)).getD .null
    for (ps, n, _) in S.puts do
      if n ≤ 64 then if (← notLess? ps n A.old new).isSome then kept := kept.push (Json.arr #[part ps, n])
    for (ps, n, _) in S.nums do kept := kept.push (Json.arr #[part ps, n])
  return Json.mkObj [("carried", Json.arr carried), ("kept", if ours then Json.arr kept else .null), ("rest", rest), ("same", toJson (new == A.old))]

end TvmLean.Engine
