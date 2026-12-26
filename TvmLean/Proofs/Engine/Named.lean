import TvmLean.Proofs.Engine.Whose
import TvmLean.Proofs.Engine.Facts

/-!
# The engine: an account named by its number, a key of a dictionary

`Who.account`, `Who.signerIn` from what a run compared: the account of the sender's address, as `REWRITESTDADDR` gave it, with 256 bits of a cell the data or the
configuration leads to; the key a signature was checked with, one of a dictionary such a cell has.
-/

namespace TvmLean.Engine

open TvmLean TvmLean.Tx

variable {e : Env} {old c d : Cell} {l : List Part} {p q : Nat}

/-! ## The cell -/

/-- The cell `d` is `w`. -/
abbrev WhereIs (e : Env) (old : Cell) (w : Where) (d : Cell) : Prop := w.Has e old fun c => c = d

theorem Has.mono {w : Where} {P Q : Cell → Prop} (h : w.Has e old P) (hq : ∀ c, P c → Q c) : w.Has e old Q := by
  cases w with
  | data path => exact fun c hc => hq c (h c hc)
  | config i path =>
    intro hwf
    obtain ⟨c, h1, h2⟩ := h hwf
    exact ⟨c, h1, fun hs d hd => hq d (h2 hs d hd)⟩

theorem whereData {path : List Nat} (h : Leads old path d) : WhereIs e old (.data path) d := fun c hc => (h c hc).symm

/-- The start of the way from the cell of a parameter, which the run loaded. -/
theorem leads_param {libs : Array Cell} {gv : Nat} (h : c.special = false) : Leads c [] (resolvedCell libs gv c) := by
  intro x hx
  cases hx
  exact (loaded_self (libs := libs) (gv := gv) h).is.symm

theorem param_key {i : Nat} {key k : BitString} (h : dictKeyBits? (Int.ofNat i) 32 false = some key) (hk : dictKeyBits? (Int.ofNat i) 32 false = some k) :
    key = k := by rw [hk] at h; exact (Option.some.inj h).symm

theorem configParam_of {root c : Cell} {i : Nat} (h : IsParam (some root) (.num (Int.ofNat i)) c)
    (hk : dictKeyBits? (Int.ofNat i) 32 false = some (natToBits i 32)) (hwf : Dict.WF (some root) 32) : configParam root i = some c := by
  obtain ⟨n, key, v, h1, h2, h3, h4⟩ := h
  cases h1
  obtain rfl := param_key h2 hk
  obtain ⟨⟨y, cells⟩, hy⟩ := hwf _ (dictKeyBits?_size hk)
  obtain rfl := h3.same hy
  unfold configParam Dict.get
  rw [hy, h4]
  rfl

theorem whereConfig {i : Nat} {path : List Nat} {root : Cell} (hr : e.configRoot = root) (hc : IsParam (some root) (.num (Int.ofNat i)) c)
    (hk : dictKeyBits? (Int.ofNat i) 32 false = some (natToBits i 32)) (h : c.special = false → Leads c path d) : WhereIs e old (.config i path) d := by
  subst hr
  exact fun hwf => ⟨c, configParam_of hc hk hwf, fun hs x hx => (h hs x hx).symm⟩

/-- What `IsParamOf` says, the globals being known. -/
theorem isParam_of {g : List SVal} {v : SVal} {o : Option Cell} {pr : Array Value} {root : Cell} {i : Int} (h : IsParamOf g v o)
    (h0 : (denList g).toArray[0]! = .tuple pr) (h9 : pr[9]! = .cell root) (hv : v.den = .int (.num i)) (ho : o = some c) : IsParam (some root) (.num i) c :=
  h pr root c i h0 h9 hv ho

theorem nine (pr : Array Value) : pr[9]! = pr[9]! := rfl

/-! ## An account -/

/-- The sender's address, cut out of the message, as a slice. -/
theorem sender_slice {msg : Cell} {info : IntMsgInfo} {gv q : Nat} (h : IntHeader msg info)
    (hs : Slice.skipMessageAddr ⟨msg, 4, q⟩ gv = .ok (afterAddr ⟨msg, 4, q⟩ gv)) :
    (⟨Slice.prefixCell ⟨msg, 4, q⟩ (afterAddr ⟨msg, 4, q⟩ gv), 0, 0⟩ : Slice) = Slice.ofCell (Cell.mkOrdinary info.src #[]) := by
  have h1 := sender_cut h hs
  obtain ⟨n, hr, _⟩ := Slice.skipMessageAddr_shape hs
  have hc : Slice.prefixCell ⟨msg, 4, q⟩ (afterAddr ⟨msg, 4, q⟩ gv) = Cell.mkOrdinary (msg.bits.extract 4 n) #[] := by
    rw [hr]
    have hq : msg.refs.extract q q = #[] := by rw [Array.extract_eq_empty_iff]; omega
    unfold Slice.prefixCell
    simp only [hq]
  rw [hc] at h1 ⊢
  rw [whole_bits] at h1
  rw [h1]
  rfl

/-- **The sender is the account a cell names.** -/
theorem isAccount {w : Where} {ch : Chain} {v : SVal} {wc a : Int} (hk : e.kind = .internal) (hs : IsStd e.gv v wc a)
    (hv : v.den = .slice (Slice.ofCell (Cell.mkOrdinary e.sender #[]))) (hw : ch.Is e wc) (hd : WhereIs e old w d) (hp : AtBit d l p)
    (ha : a = Int.ofNat (bitsToNat (Slice.readBits ⟨d, p, q⟩ 256))) : (Who.account w ⟨l, .bits 256⟩ ch).Is e old := by
  refine ⟨hk, wc, a.toNat, hs _ hv, hw, Has.mono hd fun c hc => ?_⟩
  subst hc
  rw [ha, get_bits hp]
  rfl

theorem chain_any (wc : Int) : Chain.any.Is e wc := trivial
theorem chain_num {wc n : Int} (h : wc = n) : (Chain.num n).Is e wc := h
theorem chain_mine {v : SVal} {wc m b : Int} (hs : IsStd e.gv v m b) (hv : v.den = .slice (Slice.ofCell e.myAddr)) (h : wc = m) : Chain.mine.Is e wc :=
  ⟨b.toNat, by rw [h]; exact hs _ hv⟩
theorem of_add {a b c n : Int} (h : a + b = c) (hn : c - b = n) : a = n := by omega

/-! ## A key of a dictionary -/

theorem HasValue.root {n : Int} {P : BitString → Prop} {v : Slice} {r : Nat} (h : HasValue (dictRef d p r) n P v) :
    d.bits.extract p (p + 1) = #[true] ∧ HasValue (some d.refs[r]!) n P v := by
  unfold dictRef at h
  split at h
  · rename_i hb
    refine ⟨?_, h⟩
    have hr : Slice.readBits ⟨d, p, r⟩ 1 = d.bits.extract p (p + 1) := rfl
    rw [hr] at hb
    by_cases hp : p < d.bits.size
    · apply Array.ext
      · simp; omega
      · intro i h1 h2
        have : i = 0 := by simp at h2; omega
        subst this
        rw [getElem!_pos _ 0 h1] at hb
        simpa using hb
    · rw [Array.extract_empty_of_size_le_start (by omega)] at hb
      cases hb
  · obtain ⟨key, _, _, r, cells, _, h⟩ := h
    cases h

/-- **The message is signed with a key of a dictionary.** -/
theorem isSignerIn {w : Where} {r n k : Nat} {sig : Signed} {v : Slice} (hk : e.kind = .external ∨ e.kind = .internal)
    (hd : WhereIs e old w d) (hp : AtBit d l p) {i u : Bool} {kv : SVal} (hv : IsValueOf i u (.int (Int.ofNat n)) (.maybe (dictRef d p r)) kv v)
    (hs : sig.By e (bitsToNat ((v.advanceBits k).readBits 256))) : (Who.signerIn w ⟨l, .bits 1⟩ r n k sig).Is e old := by
  refine ⟨hk, Has.mono hd fun c hc => ?_⟩
  subst hc
  obtain ⟨h1, key, _, hsz, hg⟩ := (hv (Int.ofNat n) (dictRef c p r) rfl (by cases dictRef c p r <;> rfl)).root
  refine ⟨?_, fun hwf => ?_⟩
  · unfold AtBit at hp
    unfold Place.get
    simp only [Part.size, hp]
    exact h1
  · obtain ⟨⟨y, cells⟩, hy⟩ := hwf key hsz
    obtain rfl := hg.same hy
    exact ⟨key, v, hsz, by unfold Dict.get; rw [hy], hs⟩

/-- **The sender is an address of a list**: the run found something at the key. -/
theorem isListed {w : Where} {r : Nat} {kk : ListKey} {v : Slice} {i u : Bool} {kv : SVal} (hk : e.kind = .internal)
    (hd : WhereIs e old w d) (hp : AtBit d l p) (hv : IsValueOf i u (.int (Int.ofNat kk.size)) (.maybe (dictRef d p r)) kv v)
    (hkey : ∀ key, KeyOf i u kk.size kv.den key → kk.Is e key) : (Who.listedIn w ⟨l, .bits 1⟩ r kk).Is e old := by
  refine ⟨hk, Has.mono hd fun c hc => ?_⟩
  subst hc
  obtain ⟨h1, key, hK, hsz, hg⟩ := (hv (Int.ofNat kk.size) (dictRef c p r) rfl (by cases dictRef c p r <;> rfl)).root
  refine ⟨?_, fun hwf => ?_⟩
  · unfold AtBit at hp
    unfold Place.get
    simp only [Part.size, hp]
    exact h1
  · obtain ⟨⟨y, cells⟩, hy⟩ := hwf key hsz
    obtain rfl := hg.same hy
    exact ⟨key, hkey key hK, by unfold Dict.get; rw [hy]; simp⟩

theorem key_account {v : SVal} {wc a : Int} {c : Chain} (hs : IsStd e.gv v wc a)
    (hv : v.den = .slice (Slice.ofCell (Cell.mkOrdinary e.sender #[]))) (hc : c.Is e wc) (ha : 0 ≤ a ∧ a < 2 ^ 256) :
    ∀ key, KeyOf true true (ListKey.account c).size (SVal.int a).den key → (ListKey.account c).Is e key := by
  rintro key ⟨i, h1, h2⟩
  cases h1
  refine ⟨wc, a.toNat, hs _ hv, hc, ?_⟩
  have : dictKeyBits? a 256 true = some (natToBits a.toNat 256) := by
    unfold dictKeyBits?
    rw [if_neg (by decide), if_pos rfl, if_neg (by omega)]
    simp only
    rw [if_neg]
    rw [Nat.one_shiftLeft]
    omega
  exact (Option.some.inj (this.symm.trans h2)).symm

theorem key_address {k : SVal} {u : Bool} (hv : k.den = .slice (Slice.ofCell (Cell.mkOrdinary e.sender #[]))) :
    ∀ key, KeyOf false u ListKey.address.size k.den key → ListKey.address.Is e key := by
  rintro key ⟨s, h1, h2⟩
  rw [hv] at h1
  cases h1
  exact h2

theorem key_both {k v : SVal} {u : Bool} {wc a : Int} {s : Slice} (hs : IsStd e.gv v wc a)
    (hv : v.den = .slice (Slice.ofCell (Cell.mkOrdinary e.sender #[]))) (hk : k.den = .slice s)
    (hb : s.readBits 264 = TvmLean.twosBits wc 8 ++ natToBits a.toNat 256) : ∀ key, KeyOf false u ListKey.both.size k.den key → ListKey.both.Is e key := by
  rintro key ⟨s', h1, h2⟩
  rw [hk] at h1
  cases h1
  rw [show ListKey.both.size = 264 from rfl] at h2
  exact ⟨wc, a.toNat, hs _ hv, h2.trans hb⟩

theorem twos_same (n : Int) (k : Nat) : Engine.twosBits n k = TvmLean.twosBits n (k + 1) := by
  unfold Engine.twosBits TvmLean.twosBits
  split <;> rfl

theorem read_pieces {x y : BitString} {n : Nat} (h : x.size + y.size = n) :
    Slice.readBits ⟨((Builder.empty.storeBits x).storeBits y).finalize, 0, 0⟩ n = x ++ y := by
  have e : ((Builder.empty.storeBits x).storeBits y).finalize.bits = x ++ y := by
    simp [Builder.finalize, Builder.storeBits, Builder.empty, Cell.mkOrdinary]
  unfold Slice.readBits
  rw [e, ← h]
  simp only [Nat.zero_add, ← Array.size_append, Array.extract_size]

/-- The workchain and the account, written in a cell (`STI`, `STU`) and read from its start. -/
theorem read_both (wc a : Int) : Slice.readBits ⟨((Builder.empty.storeBits (Engine.twosBits wc 7)).storeBits (natToBits a.toNat 256)).finalize, 0, 0⟩ 264 =
    TvmLean.twosBits wc 8 ++ natToBits a.toNat 256 := by
  rw [twos_same]
  exact read_pieces (by rw [TvmLean.twosBits_size, natToBits_size])

/-- **The message is signed with the key a cell names.** -/
theorem isSignerAt {w : Where} {sig : Signed} (hk : e.kind = .external ∨ e.kind = .internal) (hd : WhereIs e old w d) (hp : AtBit d l p)
    (hs : sig.By e (bitsToNat (Slice.readBits ⟨d, p, q⟩ 256))) : (Who.signerAt w ⟨l, .bits 256⟩ sig).Is e old := by
  refine ⟨hk, Has.mono hd fun c hc => ?_⟩
  subst hc
  unfold Place.num
  rw [← get_bits hp]
  exact hs

/-! ## From the terms of a run -/

open Lean Meta

deriving instance ToExpr for Tx.Where

/-- A proof of `c = d`, both looked at by the kernel, if they are the same to it. -/
def sameTo (a b : Expr) : MetaM (Option Expr) := do
  let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) a b | return none
  return some (mkExpectedPropHint (← mkEqRefl b) (← mkEq a b))

/-- The hypotheses of the form `f a₁ .. aₙ`: what `k` makes of them, the first. -/
def firstHyp? {α : Type} (f : Name) (n : Nat) (k : Expr → Array Expr → MetaM (Option α)) : MetaM (Option α) := do
  for d in ← getLCtx do
    if d.isImplementationDetail || !d.type.isAppOfArity f n then continue
    if let some r ← k d.toExpr d.type.getAppArgs then return some r
  return none

/-- The references that lead from the cell `c` of a parameter to `d`, and the proof of `Leads c path d`, `hs : c.special = false`. -/
def leadsParam (c hs d : Expr) : (fuel : Nat := 20) → MetaM (Option (Array Nat × Expr))
  | 0 => return none
  | fuel + 1 => do
    let (``resolvedCell, #[libs, gv, r]) := d.getAppFnArgs | return none
    if r == c then return some (#[], mkApp4 (mkConst ``leads_param) c libs gv hs)
    let (``getElem!, a) := r.getAppFnArgs | return none
    let some i := (a[7]?).bind (·.nat?) | return none
    let some xs := a[6]? | return none
    unless xs.isAppOfArity ``Cell.refs 1 do return none
    let d' := xs.appArg!
    let some (path, h) ← leadsParam c hs d' fuel | return none
    let path' := path.push i
    return some (path', mkExpectedPropHint (mkAppN (mkConst ``Leads.step) #[c, d', toExpr path.toList, h, libs, gv, toExpr i])
      (mkApp3 (mkConst ``Leads) c (toExpr path'.toList) d))

/-- The cell a chain of loads starts from. -/
def rootCell (d : Expr) : (fuel : Nat := 20) → Expr
  | 0 => d
  | fuel + 1 => match d.getAppFnArgs with
    | (``resolvedCell, #[_, _, r]) => match r.getAppFnArgs with
      | (``getElem!, a) => match a[6]? with | some xs => if xs.isAppOfArity ``Cell.refs 1 then rootCell xs.appArg! fuel else r | none => r
      | _ => r
    | _ => d

/-- Of the cell `c` the run was given for a parameter of the configuration: the number of the parameter, the configuration, and the proof of `IsParam`. -/
def paramOf? (c : Expr) : MetaM (Option (Nat × Expr × Expr)) := do
  let some' := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Cell) c
  firstHyp? ``IsParamOf 3 fun h a => do
    let ho ← if a[2]! == some' then some <$> mkEqRefl some' else if a[2]!.isFVar then hyp? (← mkEq a[2]! some') else return none
    let some ho := ho | return none
    let (``SVal.int, #[iE]) := a[1]!.getAppFnArgs | return none
    let some i := iE.int? | return none
    if i < 0 then return none
    let (``List.cons, #[_, g₀, _]) := a[0]!.getAppFnArgs | return none
    let (``SVal.any, #[t]) := g₀.getAppFnArgs | return none
    let (``Value.tuple, #[ps]) := t.getAppFnArgs | return none
    let some (_, v₉, _) := (← inferType (mkApp (mkConst ``nine) ps)).eq? | return none
    let some (q, h9) ← valueOf? v₉ | return none
    let (``Value.cell, #[root]) := q.getAppFnArgs | return none
    let iE' := mkApp (mkConst ``Int.ofNat) (toExpr i.toNat)
    let h0 ← mkEqRefl t
    let hv ← mkEqRefl (mkApp (mkConst ``Value.int) (mkApp (mkConst ``IntVal.num) iE'))
    return some (i.toNat, root, mkAppN (mkConst ``isParam_of) #[c, a[0]!, a[1]!, a[2]!, ps, root, iE', h, h0, h9, hv, ho])

/-- Which cell `d` is, and the proof of `WhereIs`. -/
def whereIs (A : About) (d : Expr) : MetaM (Option (Where × Expr)) := do
  if let some (path, h) ← leadsTo A.old d then
    return some (.data path.toList, mkAppN (mkConst ``whereData) #[A.e, A.old, d, toExpr path.toList, h])
  let c := rootCell d
  let some (i, root, h) ← paramOf? c | return none
  let some hr ← sameTo (mkApp (mkConst ``Env.configRoot) A.e) root | return none
  let hs ← mkEq (mkApp (mkConst ``Cell.special) c) (mkConst ``Bool.false)
  let some (path, hl) ← withLocalDeclD `hs hs fun x => do
    let some (path, h) ← leadsParam c x d | return none
    return some (path, ← mkLambdaFVars #[x] h) | return none
  let key (e : Expr) : MetaM Expr := mkAppM ``Option.some #[e]
  let bits := mkApp2 (mkConst ``natToBits) (toExpr i) (toExpr 32)
  let kb := mkApp3 (mkConst ``dictKeyBits?) (mkApp (mkConst ``Int.ofNat) (toExpr i)) (toExpr 32) (mkConst ``Bool.false)
  let some hk ← sameTo kb (← key bits) | return none
  return some (.config i path.toList, mkAppN (mkConst ``whereConfig) #[A.e, A.old, c, d, toExpr i, toExpr path.toList, root, hr, h, hk, hl])

/-- `v.den = .slice s`, `s` written out as `want`: by the form of `v`, the parameters of the run, or `pf`. -/
def valueIs? (v want : Expr) (pf : Option Expr := none) : MetaM (Option Expr) := do
  let want := mkApp (mkConst ``Value.slice) want
  let ty ← mkEq (mkApp (mkConst ``SVal.den) v) want
  let pf ← match pf, v.getAppFnArgs with
    | some h, _ => pure h
    | none, (``SVal.any, #[x]) => do
      let some (_, h) ← valueOf? x | return none
      pure h
    | none, (``SVal.slice, _) => mkEqRefl want
    | _, _ => return none
  let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) (← inferType pf) ty | return none
  return some (mkExpectedPropHint pf ty)

/-- A proof that the value `v` of the stack is the sender's address. -/
def senderValue? (A : About) (v : Expr) : MetaM (Option Expr) := do
  let some (msg, info, hhdr) := A.header? | return none
  let want := mkApp (mkConst ``Slice.ofCell) (mkApp2 (mkConst ``Cell.mkOrdinary) (mkApp (mkConst ``Env.sender) A.e)
    (← mkAppOptM ``List.toArray #[mkConst ``Cell, ← mkListLit (mkConst ``Cell) []]))
  if let (``SVal.slice, #[c, _, _, _]) := v.getAppFnArgs then if let (``Slice.prefixCell, #[s, r]) := c.getAppFnArgs then
    if let (``Slice.mk, #[d, p, q]) := s.getAppFnArgs then
      let (``Slice.mk, #[_, z, _]) := r.getAppFnArgs | return none
      let (``addrEnd, #[_, _, gv]) := z.getAppFnArgs | return none
      unless d == msg && p.nat? == some 4 do return none
      let some hs ← skipped? s gv | return none
      return ← valueIs? v want (← mkCongrArg (mkConst ``Value.slice) (mkAppN (mkConst ``sender_slice) #[msg, info, gv, q, hhdr, hs]))
  valueIs? v want

/-- What the hypotheses of the path say the integer variable `x` is equal to: each with the proof. -/
def equals (x : Expr) : MetaM (Array (Expr × Expr)) := do
  let rec go (h ty : Expr) : (fuel : Nat) → MetaM (Array (Expr × Expr))
    | 0 => return #[]
    | fuel + 1 => do
      if let some (ty', h') ← push? h ty then return ← go h' ty' fuel
      match ty.getAppFnArgs with
      | (``And, #[p, q]) => return (← go (mkApp3 (mkConst ``And.left) p q h) p fuel) ++ (← go (mkApp3 (mkConst ``And.right) p q h) q fuel)
      | (``Eq, #[_, a, b]) =>
        if a == x then return #[(b, h)]
        if b == x then return #[(a, ← mkEqSymm h)]
        let some n := b.int? | return #[]
        let (``HAdd.hAdd, #[_, _, _, _, a', k]) := a.getAppFnArgs | return #[]
        unless a' == x do return #[]
        let some j := k.int? | return #[]
        let m := toExpr (n - j)
        let some hn ← sameTo (← mkAppM ``HSub.hSub #[b, k]) m | return #[]
        return #[(m, mkAppN (mkConst ``of_add) #[a', k, b, m, h, hn])]
      | _ => return #[]
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) || (d.type.find? (· == x)).isNone then continue
    out := out ++ (← go d.toExpr d.type 20)
  return out

/-- What the path says of the workchain `wc` (`Tx.Chain`), with the proofs: the last says nothing. -/
def chains (A : About) (wc : Expr) : MetaM (Array (Expr × Expr)) := do
  let mut out := #[]
  for (b, h) in ← equals wc do
    if let some n := b.int? then
      let c := mkApp (mkConst ``Chain.num) (toExpr n)
      out := out.push (c, mkAppN (mkConst ``chain_num) #[A.e, wc, toExpr n, mkExpectedPropHint h (← mkEq wc (toExpr n))])
    else if b.isFVar then
      let some pf ← firstHyp? ``IsStd 4 (fun hs as => do
        unless as[2]! == b do return none
        let some hv ← valueIs? as[1]! (mkApp (mkConst ``Slice.ofCell) (mkApp (mkConst ``Env.myAddr) A.e)) | return none
        let hs := mkExpectedPropHint hs (mkApp4 (mkConst ``IsStd) (mkApp (mkConst ``Env.gv) A.e) as[1]! b as[3]!)
        return some (mkAppN (mkConst ``chain_mine) #[A.e, as[1]!, wc, b, as[3]!, hs, hv, h])) | continue
      out := out.push (mkConst ``Chain.mine, pf)
  return out.push (mkConst ``Chain.any, mkApp2 (mkConst ``chain_any) A.e wc)

/-- The sender's account as the run read it: of the variable `a` the value that was the address, the workchain, the proofs (`IsStd`, that the value is the
sender's address, the bounds of `a`). -/
def accountOf? (A : About) (a : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) :=
  firstHyp? ``IsStd 4 fun h as => do
    unless as[3]! == a do return none
    let some hv ← senderValue? A as[1]! | return none
    return some (as[1]!, as[2]!, mkExpectedPropHint h (mkApp4 (mkConst ``IsStd) (mkApp (mkConst ``Env.gv) A.e) as[1]! as[2]! a), hv)

/-- **The sender is the account a cell names**: by the equality `h : ty` of the account the run read of the sender's address and 256 bits of a cell of the data or
of the configuration. In the workchain the path says, and in any. -/
def accountBy (A : About) (h ty : Expr) : MetaM (Array (Expr × Expr)) := do
  let (``Eq, #[_, x, y]) := ty.getAppFnArgs | return #[]
  let (a, b, h) ← if x.isFVar then pure (x, y, h) else if y.isFVar then pure (y, x, ← mkEqSymm h) else return #[]
  let (``Int.ofNat, #[v]) := b.getAppFnArgs | return #[]
  let (``bitsToNat, #[bs]) := v.getAppFnArgs | return #[]
  let (``Slice.readBits, #[s, k]) := bs.getAppFnArgs | return #[]
  let (``Slice.mk, #[d, p, q]) := s.getAppFnArgs | return #[]
  unless k.nat? == some 256 do return #[]
  let some (sv, wc, hs, hv) ← accountOf? A a | return #[]
  let some (w, hw) ← whereIs A d | return #[]
  let some f ← atPos d p 1000 | return #[]
  let hk ← isInternal A.e
  return (← chains A wc).map fun (c, hc) => (mkApp3 (mkConst ``Who.account) (toExpr w) (toExpr (Place.mk f.parts.toList (.bits 256))) c,
    mkAppN (mkConst ``isAccount) #[A.e, A.old, d, f.list, p, q, toExpr w, c, sv, wc, a, hk, hs, hv, hc, hw, f.pf, h])

/-- The dictionary `o` (a value of the stack) with keys of `n` bits (another): its place, `(cell, place of the bit, reference)`, the cell and position, the proofs. -/
def dictAt? (A : About) (n o : Expr) : MetaM (Option (Nat × Where × Reached × Nat × Expr × Expr × Expr)) := do
  let (``SVal.int, #[nE]) := n.getAppFnArgs | return none
  let some n := nE.int? | return none
  if n < 0 then return none
  let (``SVal.maybe, #[o]) := o.getAppFnArgs | return none
  let (``dictRef, #[dc, dp, dr]) := o.getAppFnArgs | return none
  let some r ← natOf? dr | return none
  let some (w, hw) ← whereIs A dc | return none
  let some f ← atPos dc dp 1000 | return none
  return some (n.toNat, w, f, r, dc, dp, hw)

/-- `IsValueOf` with the numbers written out. -/
def valueOfDict (i u : Expr) (n : Expr) (dc dp dr kv v : Expr) : Expr :=
  mkAppN (mkConst ``IsValueOf) #[i, u, mkApp (mkConst ``SVal.int) (mkApp (mkConst ``Int.ofNat) n), mkApp (mkConst ``SVal.maybe) (mkApp3 (mkConst ``dictRef) dc dp dr), kv, v]

/-- **The sender is an address of a list**: by the hypothesis `h` that the run found the value `v` of a dictionary at the key `kv`. -/
def listedBy (A : About) (h ty : Expr) : MetaM (Array (Expr × Expr)) := do
  unless (A.e.getArg! 0).isConstOf ``MsgKind.internal do return #[]
  let some (i, u, n, o, kv, v, h) ← (do match ty.getAppFnArgs with
    | (``IsValueOf, #[i, u, n, o, k, v]) => return some (i, u, n, o, k, v, h)
    | (``IsRefOf, #[i, u, n, o, k, c]) =>
      -- (the value the reference is of)
      let p ← whnfR (mkAppN (mkConst ``IsRefOf) #[i, u, n, o, k, c])
      let some p ← (do if p.isAppOfArity ``Exists 2 then return some p else return ← unfoldDefinition? ty : MetaM (Option Expr)) | return none
      unless p.isAppOfArity ``Exists 2 do return none
      let v := mkApp3 (mkConst ``Exists.choose [1]) (p.getArg! 0) (p.getArg! 1) h
      let hs := mkApp3 (mkConst ``Exists.choose_spec [1]) (p.getArg! 0) (p.getArg! 1) h
      return some (i, u, n, o, k, v, mkProj ``And 1 hs)
    | _ => return none : MetaM (Option (Expr × Expr × Expr × Expr × Expr × Expr × Expr))) | return #[]
  let number := i.isConstOf ``Bool.true
  let gv := mkApp (mkConst ``Env.gv) A.e
  -- the key: what it is (`ListKey`), and the proof for every key the instruction may have made of it
  let keys : Array (Expr × Expr) ← (do
    if number then
      let (``SVal.int, #[a]) := kv.getAppFnArgs | return #[]
      unless u.isConstOf ``Bool.true && n.isAppOfArity ``SVal.int 1 && n.appArg!.int? == some 256 && a.isFVar do return #[]
      let some (sv, wc, hs, hv) ← accountOf? A a | return #[]
      let bound ← mkAppM ``And #[← mkLe (toExpr (0 : Int)) a, ← mkLt a (← mkAppM ``HPow.hPow #[toExpr (2 : Int), toExpr 256])]
      let some hb ← firstBound? a bound | return #[]
      return (← chains A wc).map fun (c, hc) => (mkApp (mkConst ``ListKey.account) c, mkAppN (mkConst ``key_account) #[A.e, sv, wc, a, c, hs, hv, hc, hb])
    if let some hv ← senderValue? A kv then return #[(mkConst ``ListKey.address, mkAppN (mkConst ``key_address) #[A.e, kv, u, hv])]
    -- the workchain and the account, written in a cell and read back
    let (``SVal.slice, #[c, b, o', r]) := kv.getAppFnArgs | return #[]
    let some a ← firstHyp? ``IsStd 4 (fun _ as => return if (c.find? (· == as[3]!)).isSome then some as[3]! else none) | return #[]
    let some (sv, wc, hs, hv) ← accountOf? A a | return #[]
    let s := mkApp3 (mkConst ``Slice.mk) c (← mkAppM ``HAdd.hAdd #[b, o']) r
    let pf := mkApp2 (mkConst ``read_both) wc a
    let some (_, _, bits) := (← inferType pf).eq? | return #[]
    let want ← mkEq (mkApp2 (mkConst ``Slice.readBits) s (toExpr 264)) bits
    let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) (← inferType pf) want | return #[]
    let hk := mkExpectedPropHint (← mkEqRefl (mkApp (mkConst ``Value.slice) s)) (← mkEq (mkApp (mkConst ``SVal.den) kv) (mkApp (mkConst ``Value.slice) s))
    return #[(mkConst ``ListKey.both, mkAppN (mkConst ``key_both) #[A.e, kv, sv, u, wc, a, s, hs, hv, hk, mkExpectedPropHint pf want])]
    : MetaM (Array (Expr × Expr)))
  let some (_, w, f, r, dc, dp, hw) ← dictAt? A n o | return #[]
  let hk ← isInternal A.e
  let mut out := #[]
  for (k, hkey) in keys do
    let .lit (.natVal size) ← kwhnf (mkApp (mkConst ``ListKey.size) k) | continue
    unless (n.appArg!.int?) == some (size : Int) do continue
    let hv := mkExpectedPropHint h (valueOfDict i u (mkApp (mkConst ``ListKey.size) k) dc dp (toExpr r) kv v)
    out := out.push (mkApp4 (mkConst ``Who.listedIn) (toExpr w) (toExpr (Place.mk f.parts.toList (.bits 1))) (toExpr r) k,
      mkAppN (mkConst ``isListed) #[A.e, A.old, dc, f.list, dp, toExpr w, toExpr r, k, v, i, u, kv, hk, hw, f.pf, hv, hkey])
  return out
where
  /-- The bounds of `a`, a hypothesis of the rule. -/
  firstBound? (a bound : Expr) : MetaM (Option Expr) := do
    for d in ← getLCtx do
      if d.isImplementationDetail || !d.type.isAppOfArity ``And 2 || (d.type.find? (· == a)).isNone then continue
      if let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) d.type bound then return some (mkExpectedPropHint d.toExpr bound)
    return none

/-- **The message is signed with a key of a dictionary**, 256 bits of a value the run found in one, or with the key a cell names. -/
def keyBy (A : About) (ks key h : Expr) (s : SignedPart) : MetaM (Array (Expr × Expr)) := do
  let (``Slice.mk, #[c, p, r]) := ks.getAppFnArgs | return #[]
  if let some (w, hw) ← whereIs A c then
    let some f ← atPos c p 1000 | return #[]
    return #[(mkApp3 (mkConst ``Who.signerAt) (toExpr w) (toExpr (Place.mk f.parts.toList (.bits 256))) s.sg,
      mkAppN (mkConst ``isSignerAt) #[A.e, A.old, c, f.list, p, r, toExpr w, s.sg, s.hk, hw, f.pf, s.good key h])]
  let some (hv, i, u, n, o, kv, v, k) ← firstHyp? ``IsValueOf 6 fun hv as => do
    let (``Slice.mk, #[c', b, r']) := as[5]!.getAppFnArgs | return none
    unless c' == c && r' == r do return none
    let some k ← (do if p == b then return some 0
                     let (``HAdd.hAdd, #[_, _, _, _, x, k]) := p.getAppFnArgs | return none
                     if x == b then natOf? k else return none : MetaM (Option Nat)) | return none
    return some (hv, as[0]!, as[1]!, as[2]!, as[3]!, as[4]!, as[5]!, k) | return #[]
  let some (n, w, f, dr, dc, dp, hw) ← dictAt? A n o | return #[]
  let pl := toExpr (Place.mk f.parts.toList (.bits 1))
  let (dr, n, k) := (toExpr dr, toExpr n, toExpr k)
  let key' := mkApp (mkConst ``bitsToNat) (mkApp2 (mkConst ``Slice.readBits) (mkApp2 (mkConst ``Slice.advanceBits) v k) (toExpr 256))
  let hs := mkExpectedPropHint (s.good key h) (mkApp3 (mkConst ``Signed.By) A.e key' s.sg)
  return #[(mkApp6 (mkConst ``Who.signerIn) (toExpr w) pl dr n k s.sg,
    mkAppN (mkConst ``isSignerIn) #[A.e, A.old, dc, f.list, dp, toExpr w, dr, n, k, s.sg, v, s.hk, hw, f.pf, i, u, kv, mkExpectedPropHint hv (valueOfDict i u n dc dp dr kv v), hs])]

end TvmLean.Engine
