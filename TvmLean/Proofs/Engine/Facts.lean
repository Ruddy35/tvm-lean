import TvmLean.Proofs.Engine.RulesDex
import TvmLean.Proofs.Engine.RulesMsg
import TvmLean.Proofs.Exec.FineAddr

/-!
# The engine: what a value read is

The rules of `REWRITESTDADDR`, `CONFIGPARAM` and `DICT*GET` with what the run knows of the values they leave: the workchain and the account of the address, the
cell of the parameter `i` of the configuration, a value the dictionary has. A name (`Tx.Who`) rests on it: the sender is the account a parameter names, the
key that signs is one of a dictionary (Named.lean).
-/

namespace TvmLean.Engine

open TvmLean Framed

/-- `x` is what the lookup of `key` in the dictionary `root` gives, as a run read it: with the resolver of its libraries, whatever that takes for a node besides
the ordinary cells. -/
def Got (root : Option Cell) (key : BitString) (x : Option Slice) : Prop :=
  ∃ (r : Cell → Except Excno Cell) (cells : Array Cell), ResolvesOrdinary r ∧ dictLookupWithCells root key r = .ok (x, cells)

/-- Where the lookup needs no library it gives the same. -/
theorem Got.same {root : Option Cell} {key : BitString} {x y : Option Slice} {cells : Array Cell} (h : Got root key x)
    (h' : dictLookupWithCells root key = .ok (y, cells)) : y = x := by
  obtain ⟨r, cs, hr, h⟩ := h
  rw [dictLookupWithCells_of_rejectSpecial r hr _ _ _ h'] at h
  cases h; rfl

/-- A rule from the steps of the handler and what a run without an exception is known to do, by the state it starts in. -/
theorem steps_ruleAt {i : Instr} {w : Wp} {m : VM Unit} {P : Unit → Stack → Stack → Prop} {Q : VmState → Stack → Prop}
    (e : ∀ x, ExceptT.run (execInstr i) x = ExceptT.run m x) (hm : Steps m P)
    (hq : ∀ x y, ExceptT.run (execInstr i) x = (.ok (), y) → Q x y.stack)
    (hw : ∀ (Γ : Ctx) (K K' : SState → Prop) (s : SState) (x : VmState), Den Γ s x → w Γ K K' s → ∀ s', P () (denStack s.stack) s' → Q x s' →
      ∃ l, s' = denStack l ∧ (K (s.setStack l) ∨ K' (s.setStack l))) : Rule i w := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw'
  obtain ⟨hF, hO, hE, hN⟩ := hm x
  have hq := hq x
  rw [e] at hq ⊢
  generalize ExceptT.run m x = r at hF hO hE hN hq
  obtain ⟨r, y⟩ := r
  simp only at hF hO hE hN
  have hm : Γ.mll = none → y.librariesMissed = #[] := fun hn => by rw [hN (h.den.mll.trans hn)]; exact h.missed hn
  have hh : ∀ l, y.stack = denStack l → Here Γ x₀ R (s.setStack l) y := by
    intro l hl
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10, h11, h12, h13, h14⟩ := h.setStack l
    rw [show y = { x with stack := y.stack, gas := y.gas, loadedCells := y.loadedCells, loadedLibraries := y.loadedLibraries,
                          librariesMissed := y.librariesMissed } from hF]
    exact ⟨⟨hl.trans h1.symm |>.trans h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10, h11, h12, h13, hm⟩
  cases r with
  | error e =>
    have hc : y.cstate = x.cstate ∧ y.librariesRefused = x.librariesRefused ∧ y.regs = x.regs := by
      have h1 := congrArg VmState.cstate hF; have h2 := congrArg VmState.librariesRefused hF; have h3 := congrArg VmState.regs hF
      exact ⟨h1, h2, h3⟩
    have he : SameEnv x₀ y := by
      rw [show y = { x with stack := y.stack, gas := y.gas, loadedCells := y.loadedCells, loadedLibraries := y.loadedLibraries,
                            librariesMissed := y.librariesMissed } from hF]
      exact h.env
    exact ⟨hc.1.trans h.com, hc.2.1.trans h.refused, by rw [h.mll₀]; exact hm, hE e rfl, he⟩
  | ok u =>
    obtain ⟨l, hl, hk⟩ := hw Γ K K' s x h.den hw' y.stack (by rw [← h.den.stack]; exact hO () rfl) (hq y rfl)
    exact Here.next (hh l hl) (hk.elim (hK _) (hK' _))

/-! ## `REWRITESTDADDR` -/

/-- The value `v` is a slice that holds the standard address `wc`, `a`. -/
def IsStd (gv : Nat) (v : SVal) (wc a : Int) : Prop := ∀ s : Slice, v.den = .slice s → s.stdAddr gv = some (wc, a.toNat)

/-- `REWRITESTDADDR`: a workchain and an address. -/
def wRewriteStd : Wp := fun Γ K _ s => popK s.stack fun v l => ∀ wc a : Int, IsStd Γ.gv v wc a → 0 ≤ a ∧ a < 2 ^ 256 → K (s.setStack (.int a :: .int wc :: l))

theorem rewriteStdAddr_rule : Rule (.tonEnvOp (.rewriteStdAddr false)) wRewriteStd := by
  refine steps_ruleAt (Q := fun x s' => ∀ (s : Stack) (w : Value), x.stack = s.push w → ∃ sl y, w = .slice sl ∧
      sl.stdAddr x.globalVersion = some y ∧ s' = (s.push (.int (.num y.1))).push (.int (.num y.2)))
    (rewriteStdAddr_eq false) (Steps.rewriteStdAddr false) ?_ ?_
  · intro x y h s w hs
    obtain ⟨sl, rfl⟩ : ∃ sl, w = .slice sl := by
      obtain ⟨f, e⟩ : ∃ f, execInstrTonEnvRewriteStdAddr (.tonEnvOp (.rewriteStdAddr false)) (Pure.pure () : VM Unit) = VM.popSlice >>= f := ⟨_, rfl⟩
      rw [rewriteStdAddr_eq, e, VM.run_bind] at h
      cases w with
      | slice sl => exact ⟨sl, rfl⟩
      | _ =>
        have hp : ExceptT.run VM.popSlice x = (.error .typeChk, { x with stack := s }) := by vm_simp [hs, VM.popSlice]
        rw [hp] at h; cases h
    rw [run_rewriteStdAddr x s sl false hs] at h
    split at h
    · cases h
    · rename_i z hz
      cases h
      exact ⟨sl, z, rfl, hz, rfl⟩
  · rintro Γ K K' s x hd hw s' ⟨s0, v, h, wc, a, rfl⟩ hq
    obtain ⟨v1, l, e, rfl, hv⟩ := denStack_push h
    unfold wRewriteStd at hw
    rw [e] at hw
    obtain ⟨sl, y, h0, h1, h2⟩ := hq (denStack l) v1.den (by rw [hd.stack, e]; rfl)
    obtain ⟨h3, h4⟩ := Array.push_eq_push.mp h2
    obtain ⟨h5, _⟩ := Array.push_eq_push.mp h4
    cases h3; cases h5
    refine ⟨.int _ :: .int _ :: l, rfl, Or.inl (hw _ _ (fun sl' hsl => ?_) ⟨Int.natCast_nonneg _, by have := Slice.stdAddr_lt h1; omega⟩)⟩
    rw [h0] at hsl
    cases hsl
    rw [← hd.gv, h1]
    rfl

/-! ## `CONFIGPARAM` -/

/-- The cell `c` is that of the parameter `i` of the configuration `root`. -/
def IsParam (root : Option Cell) (i : IntVal) (c : Cell) : Prop :=
  ∃ n key v, i = .num n ∧ dictKeyBits? n 32 false = some key ∧ Got root key (some v) ∧ c = v.cell.refs[v.refPos]!

/-- What the instruction leaves. -/
def ParamLeaves (opt : Bool) (root : Option Cell) (i : IntVal) (s s' : Stack) : Prop := match opt with
  | true => s' = s.push .null ∨ ∃ c, IsParam root i c ∧ s' = s.push (.cell c)
  | false => s' = s.push (.int (.num 0)) ∨ ∃ c, IsParam root i c ∧ s' = (s.push (.cell c)).push (.int (.num (-1)))

theorem ParamLeaves.no (opt : Bool) {root : Option Cell} {i : IntVal} {s s' : Stack}
    (h : s' = s.push (if opt then .null else .int (.num 0))) : ParamLeaves opt root i s s' := by
  cases opt <;> exact Or.inl h

/-- What the handler does when the root of the configuration is popped. -/
def paramTail (opt : Bool) (idxVal : IntVal) (dictRoot? : Option Cell) : VM Unit := do
  let keyBits? : Option BitString :=
    match idxVal with
    | .nan => none
    | .num n => dictKeyBits? n 32 false
  match keyBits? with
  | none => if opt then VM.push .null else VM.pushSmallInt 0
  | some keyBits =>
    match dictLookupWithCells (resolve := (← VM.cellResolver)) dictRoot? keyBits with
    | .error e =>
        for c in dictLookupVisitedCells (resolve := (← VM.cellResolver)) dictRoot? keyBits do VM.registerCellLoad c
        throw e
    | .ok (none, loaded) =>
        for c in loaded do VM.registerCellLoad c
        if opt then VM.push .null else VM.pushSmallInt 0
    | .ok (some valueSlice, loaded) =>
        for c in loaded do VM.registerCellLoad c
        if valueSlice.bitsRemaining == 0 && valueSlice.refsRemaining == 1 then
          let c := valueSlice.cell.refs[valueSlice.refPos]!
          if opt then VM.push (.cell c)
          else
            VM.push (.cell c)
            VM.pushSmallInt (-1)
        else throw .dictErr

theorem Steps.pushOne (opt : Bool) : Steps (if opt then VM.push .null else VM.pushSmallInt 0 : VM Unit)
    (fun _ s s' => s' = s.push (if opt then .null else .int (.num 0))) := by
  cases opt
  · exact Steps.push _
  · exact Steps.push _

theorem Steps.paramTail (opt : Bool) (i : IntVal) (root : Option Cell) :
    Steps (Engine.paramTail opt i root) (fun _ s s' => ParamLeaves opt root i s s') := by
  unfold Engine.paramTail
  dsimp only
  split
  · exact Steps.mono (Steps.pushOne opt) fun _ s s' h => ParamLeaves.no opt h
  rename_i key hkey
  have hi : ∃ n, i = .num n ∧ dictKeyBits? n 32 false = some key := by
    cases i with
    | nan => cases hkey
    | num n => exact ⟨n, rfl, hkey⟩
  simp only [VM.cellResolver, bind_assoc, pure_bind]
  refine Steps.mono (Steps.bind Steps.get (fun x => (?_ : Steps _ (fun _ s s' => ParamLeaves opt root i s s')))) ?_
  rotate_left
  · rintro _ s s'' ⟨_, s1, h1, h2⟩
    rw [h1] at h2; exact h2
  split
  · rename_i e he
    have he2 : 2 ≤ e.toInt := by
      rcases dictLookupWithCells_err _ _ _ (resolverCellUnd_library _ _ _) e he with h | h <;> (subst h; decide)
    refine Steps.mono (Steps.bind Steps.get (fun _ => Steps.bind (Steps.forLoads _) (fun _ =>
      Steps.throw e he2 (fun _ s s' => ParamLeaves opt root i s s')))) ?_
    rintro _ s s'' ⟨_, s1, h1, _, s2, h2, h3⟩
    rw [h1] at h2; rw [h2] at h3; exact h3
  · refine Steps.mono (Steps.bind (Steps.forLoads _) (fun _ => Steps.pushOne opt)) ?_
    rintro _ s s'' ⟨_, s1, h1, h2⟩
    rw [h1] at h2; exact ParamLeaves.no opt h2
  · rename_i v cells hv
    have hp : IsParam root i v.cell.refs[v.refPos]! := by
      obtain ⟨n, h1, h2⟩ := hi
      exact ⟨n, key, v, h1, h2, ⟨_, cells, resolvesOrdinary_library _ _ _, hv⟩, rfl⟩
    refine Steps.mono (Steps.bind (Steps.forLoads _) (fun _ => (?_ : Steps _ (fun _ s s' => ParamLeaves opt root i s s')))) ?_
    · split
      · cases opt
        · simp only [Bool.false_eq_true, if_false]
          refine Steps.mono (Steps.bind (Steps.push _) (fun _ => Steps.push (.int (.num (-1))))) ?_
          rintro _ s s'' ⟨_, s1, h1, h2⟩
          rw [h1] at h2; exact Or.inr ⟨_, hp, h2⟩
        · simp only [if_true]
          exact Steps.mono (Steps.push _) (fun _ s s' h => Or.inr ⟨_, hp, h⟩)
      · exact Steps.throw _ (by decide) _
    · rintro _ s s'' ⟨_, s1, h1, h2⟩
      rw [h1] at h2; exact h2

/-- The root a value is. -/
def rootOf (v : Value) : Option (Option Cell) := match v with
  | .cell c => some (some c)
  | .null => some none
  | _ => none

/-- The run of the handler from a state with the parameters `p`. -/
theorem run_configParam {opt : Bool} {x y : VmState} {s : Stack} {i : IntVal} {p : Array Value} (hs : x.stack = s.push (.int i))
    (h7 : x.regs.c7[0]! = .tuple p) (h : ExceptT.run (execInstr (.tonEnvOp (.configParam opt))) x = (.ok (), y)) :
    ∃ root, rootOf p[9]! = some root ∧ ExceptT.run (paramTail opt i root) { x with stack := s } = (.ok (), y) := by
  rw [configParam_eq] at h
  have e : ExceptT.run (execInstrTonEnvConfigParam (.tonEnvOp (.configParam opt)) (Pure.pure () : VM Unit)) x =
      ExceptT.run (do let i ← VM.popInt; VM.pushC7Param 9; let root ← VM.popMaybeCell; paramTail opt i root) x := rfl
  rw [e, VM.run_bind] at h
  have hpop : ExceptT.run VM.popInt x = (.ok i, { x with stack := s }) := by vm_simp [hs]
  rw [hpop, VM.bindRes_ok, VM.run_bind] at h
  have hp : ExceptT.run (VM.pushC7Param 9) { x with stack := s } = (.ok (), { x with stack := s.push p[9]! }) ∨
      ∃ e z, ExceptT.run (VM.pushC7Param 9) { x with stack := s } = (.error e, z) := by
    simp only [VM.pushC7Param, VM.run_bind, VM.run_get, VM.bindRes_ok, VM.run_ite, VM.run_throw, h7]
    split
    · split
      · exact Or.inr ⟨_, _, rfl⟩
      · split
        · exact Or.inl rfl
        · exact Or.inr ⟨_, _, rfl⟩
    · exact Or.inr ⟨_, _, rfl⟩
  rcases hp with hp | ⟨e, z, hp⟩
  · rw [hp, VM.bindRes_ok, VM.run_bind] at h
    have hr : ∀ v : Value, ExceptT.run VM.popMaybeCell { x with stack := s.push v } = match rootOf v with
        | some r => (.ok r, { x with stack := s })
        | none => (.error .typeChk, { x with stack := s }) := by
      intro v; cases v <;> vm_simp [VM.popMaybeCell, rootOf]
    rw [hr] at h
    cases hv : rootOf p[9]! with
    | none => rw [hv] at h; cases h
    | some r => rw [hv] at h; exact ⟨r, rfl, by simpa only [VM.bindRes_ok] using h⟩
  · rw [hp] at h; cases h

/-- The cell `o` (or none) is that of the parameter `v` of the configuration in the globals `g`. -/
def IsParamOf (g : List SVal) (v : SVal) (o : Option Cell) : Prop :=
  ∀ (p : Array Value) (root c : Cell) (i : Int), (denList g).toArray[0]! = .tuple p → p[9]! = .cell root → v.den = .int (.num i) → o = some c → IsParam (some root) (.num i) c

/-- `CONFIGPARAM`, `CONFIGOPTPARAM`: the cell of the parameter, or none. -/
def wConfigParam (opt : Bool) : Wp := fun _ _ K' s => popK s.stack fun v l => match opt with
  | true => ∀ o : Option Cell, IsParamOf s.c7 v o → K' (s.setStack (.maybe o :: l))
  | false => (∀ c : Cell, IsParamOf s.c7 v (some c) → K' (s.setStack (.int (-1) :: .cell c :: l))) ∧ K' (s.setStack (.int 0 :: l))

theorem configParam_rule (opt : Bool) : Rule (.tonEnvOp (.configParam opt)) (wConfigParam opt) := by
  refine steps_ruleAt (Q := fun x s' => ∀ (s : Stack) (i : IntVal) (p : Array Value), x.stack = s.push (.int i) → x.regs.c7[0]! = .tuple p →
      ∃ root, rootOf p[9]! = some root ∧ ParamLeaves opt root i s s') (configParam_eq opt) (Steps.configParam opt) ?_ ?_
  · intro x y h s i p hs h7
    obtain ⟨root, h1, h2⟩ := run_configParam hs h7 h
    refine ⟨root, h1, ?_⟩
    have := (Steps.paramTail opt i root { x with stack := s }).2.1 () (by rw [h2])
    rw [h2] at this
    exact this
  · rintro Γ K K' s x hd hw s' ⟨s0, i, h, hok⟩ hq
    obtain ⟨v, l, e, rfl, hv⟩ := denStack_push h
    unfold wConfigParam at hw
    rw [e] at hw
    simp only [popK] at hw
    have hs : x.stack = (denStack l).push (.int i) := by rw [hd.stack, e, hv]; rfl
    have hc7 : x.regs.c7 = (denList s.c7).toArray := by rw [hd.regs]; cases s; rfl
    have key : ∀ c, (s' = (denStack l).push (.cell c) ∨ s' = ((denStack l).push (.cell c)).push (.int (.num (-1)))) → IsParamOf s.c7 v (some c) := by
      intro c hs' p root c' j h7 h9 hj hc
      cases hc
      rw [← hv] at hj
      cases hj
      obtain ⟨r, h1, h2⟩ := hq _ _ p hs (by rw [hc7]; exact h7)
      rw [h9] at h1
      cases h1
      have two : ∀ {S : Stack} {a b d : Value}, (S.push a).push b = S.push d → False := by
        intro S a b d h; have := congrArg Array.size h; simp at this
      cases opt with
      | true =>
        rcases h2 with h2 | ⟨c2, h3, h2⟩ <;> rcases hs' with h | h <;> rw [h] at h2
        · cases (Array.push_eq_push.mp h2).1
        · exact (two h2).elim
        · cases (Array.push_eq_push.mp h2).1; exact h3
        · exact (two h2).elim
      | false =>
        rcases h2 with h2 | ⟨c2, h3, h2⟩ <;> rcases hs' with h | h <;> rw [h] at h2
        · cases (Array.push_eq_push.mp h2).1
        · exact (two h2).elim
        · exact (two h2.symm).elim
        · cases (Array.push_eq_push.mp (Array.push_eq_push.mp h2).2).1; exact h3
    cases opt with
    | true =>
      rcases hok with rfl | ⟨c, rfl⟩
      · exact ⟨.maybe none :: l, rfl, Or.inr (hw none fun _ _ _ _ _ _ _ h => by cases h)⟩
      · exact ⟨.maybe (some c) :: l, rfl, Or.inr (hw (some c) (key c (Or.inl rfl)))⟩
    | false =>
      rcases hok with rfl | ⟨c, rfl⟩
      · exact ⟨.int 0 :: l, rfl, Or.inr hw.2⟩
      · exact ⟨.int (-1) :: .cell c :: l, rfl, Or.inr (hw.1 c (key c (Or.inr rfl)))⟩

/-! ## `DICT*GET` -/

/-- The key of `n` bits the value `k` of the stack stands for: a number (`intKey`, `unsigned` or in two's complement), or the first bits of a slice. -/
def KeyOf (intKey unsigned : Bool) (n : Nat) (k : Value) (key : BitString) : Prop := match intKey with
  | true => ∃ i, k = .int (.num i) ∧ dictKeyBits? i n unsigned = some key
  | false => ∃ s : Slice, k = .slice s ∧ key = s.readBits n

/-- The value `v` of the dictionary `root` with keys of `n` bits, at a key with `P`. -/
def HasValue (root : Option Cell) (n : Int) (P : BitString → Prop) (v : Slice) : Prop := ∃ key : BitString, P key ∧ key.size = n.toNat ∧ Got root key (some v)

/-- What `DICT*GET` leaves, the value one of the dictionary. -/
def GetLeaves (byRef : Bool) (root : Option Cell) (n : Int) (P : BitString → Prop) (s s' : Stack) : Prop :=
  (∃ v, HasValue root n P v ∧ s' = (s.push (if byRef then .cell v.cell.refs[v.refPos]! else .slice v)).push (.int (.num (-1)))) ∨ s' = s.push (.int (.num 0))

theorem Steps.getTailHas (root : Option Cell) (key : BitString) (byRef : Bool) (n : Int) {P : BitString → Prop} (hP : P key) (hk : key.size = n.toNat) :
    Steps (DictTail.getTail root key byRef) (fun _ s s' => GetLeaves byRef root n P s s') := by
  unfold DictTail.getTail
  simp only [VM.cellResolver, VM.pushSmallInt, bind_assoc, pure_bind]
  -- the lookup, the root registered
  have rest : ∀ f : Array Cell → Array Cell, Steps (do
      let x ← get
      match dictLookupWithCells root key (fun c => (libraryResolveLoads x.libraries x.globalVersion c x.librariesRefused).2) with
        | .error e => do
          let x ← get
          forIn (f (dictLookupVisitedCells root key (fun c => (libraryResolveLoads x.libraries x.globalVersion c x.librariesRefused).2))) PUnit.unit fun c _ => do
            VM.registerCellLoad c
            pure (ForInStep.yield PUnit.unit)
          throw e
        | .ok (none, loaded) => do
          forIn (f loaded) PUnit.unit fun c _ => do
            VM.registerCellLoad c
            pure (ForInStep.yield PUnit.unit)
          VM.push (.int (.num 0))
        | .ok (some v, loaded) => do
          forIn (f loaded) PUnit.unit fun c _ => do
            VM.registerCellLoad c
            pure (ForInStep.yield PUnit.unit)
          if byRef = true then
            if (v.bitsRemaining == 0 && v.refsRemaining == 1) = true then do
              VM.push (.cell v.cell.refs[v.refPos]!)
              VM.push (.int (.num (-1)))
            else throw .dictErr
          else do
            VM.push (.slice v)
            VM.push (.int (.num (-1)))) (fun _ s s' => GetLeaves byRef root n P s s') := by
    intro f
    refine Steps.mono (Steps.bind Steps.get (fun x => (?_ : Steps _ (fun _ s s' => GetLeaves byRef root n P s s')))) ?_
    · split
      · rename_i e he
        have he2 : 2 ≤ e.toInt := by
          rcases dictLookupWithCells_err _ _ _ (resolverCellUnd_library _ _ _) e he with h | h <;> (subst h; decide)
        refine Steps.mono (Steps.bind Steps.get (fun _ => Steps.bind (Steps.forLoads _) (fun _ =>
          Steps.throw e he2 (fun _ s s' => GetLeaves byRef root n P s s')))) ?_
        rintro _ s s'' ⟨_, s1, h1, _, s2, h2, h3⟩
        rw [h1] at h2; rw [h2] at h3; exact h3
      · refine Steps.mono (Steps.bind (Steps.forLoads _) (fun _ => Steps.push (.int (.num 0)))) ?_
        rintro _ s s'' ⟨_, s1, h1, h2⟩
        rw [h1] at h2; exact Or.inr h2
      · rename_i v cells hv
        have hp : HasValue root n P v := ⟨key, hP, hk, _, cells, resolvesOrdinary_library _ _ _, hv⟩
        refine Steps.mono (Steps.bind (Steps.forLoads _) (fun _ => (?_ : Steps _ (fun _ s s' => GetLeaves byRef root n P s s')))) ?_
        · cases byRef
          · refine Steps.mono (Steps.bind (Steps.push _) (fun _ => Steps.push (.int (.num (-1))))) ?_
            rintro _ s s'' ⟨_, s1, h1, h2⟩
            rw [h1] at h2; exact Or.inl ⟨v, hp, h2⟩
          · simp only [if_true]
            split
            · refine Steps.mono (Steps.bind (Steps.push _) (fun _ => Steps.push (.int (.num (-1))))) ?_
              rintro _ s s'' ⟨_, s1, h1, h2⟩
              rw [h1] at h2; exact Or.inl ⟨v, hp, h2⟩
            · exact Steps.throw _ (by decide) _
        · rintro _ s s'' ⟨_, s1, h1, h2⟩
          rw [h1] at h2; exact h2
    · rintro _ s s'' ⟨_, s1, h1, h2⟩
      rw [h1] at h2; exact h2
  cases root with
  | none => exact rest id
  | some c =>
    refine Steps.mono (Steps.bind (Steps.registerCellLoad c) (fun _ => rest fun l => l.filter fun d => d != c)) ?_
    rintro _ s s'' ⟨_, s1, h1, h2⟩
    rw [h1] at h2; exact h2

theorem Steps.throwThen {α β : Type} {e : Excno} (he : 2 ≤ e.toInt) (f : α → VM β) (Q : β → Stack → Stack → Prop) : Steps (throw e >>= f) Q := by
  intro st
  have h := Steps.throw (α := β) e he Q st
  rw [VM.run_throw] at h
  rw [VM.run_bind, VM.run_throw, VM.bindRes_error]
  exact h

theorem Steps.popNat (max : Nat) : Steps (VM.popNatUpTo max) (fun n s s' => s = s'.push (.int (.num (n : Int)))) := by
  unfold VM.popNatUpTo
  refine Steps.mono (Steps.bind (Q := fun v (n : Nat) s s' => s' = s ∧ v = .num (n : Int)) Steps.popInt fun v => ?_) ?_
  · split
    · exact Steps.throw _ (by decide) _
    · rename_i n
      split
      · exact Steps.throwThen (by decide) _ _
      · simp only [pure_bind]
        split
        · exact Steps.throwThen (by decide) _ _
        · refine Steps.mono (Steps.pure _) fun a s s' h => ?_
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, by congr 1; omega⟩
  · rintro n s s'' ⟨v, s1, h1, h2, h3⟩
    rw [h1, h2, h3]

theorem Steps.popTheInt : Steps VM.popIntFinite (fun k s s' => s = s'.push (.int (.num k))) := by
  unfold VM.popIntFinite
  refine Steps.mono (Steps.bind (Q := fun v (n : Int) s s' => s' = s ∧ v = .num n) Steps.popInt fun v => ?_) ?_
  · split
    · exact Steps.throw _ (by decide) _
    · refine Steps.mono (Steps.pure _) fun a s s' h => ?_
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
  · rintro n s s'' ⟨v, s1, h1, h2, h3⟩
    rw [h1, h2, h3]

theorem Steps.popTheSlice : Steps VM.popSlice (fun k s s' => s = s'.push (.slice k)) := by
  intro st
  rw [VM.run_popSlice]
  split
  · rename_i h
    have hst := stack_eq_pop_push_back st.stack h
    split
    · rename_i k hv
      refine ⟨rfl, fun _ e => ?_, ?_, fun _ => rfl⟩
      · cases e; show st.stack = st.stack.pop.push (.slice k); rw [← hv]; exact hst
      · intro e he; cases he
    · steps_leaf
  · steps_leaf

theorem Steps.popRoot : Steps VM.popMaybeCell (fun r s s' => s = s'.push (rootValue r)) := by
  intro st
  unfold VM.popMaybeCell
  rw [VM.run_bind, VM.run_pop]
  split
  · rename_i h
    rw [VM.bindRes_ok]
    have hst := stack_eq_pop_push_back st.stack h
    split
    · rename_i hv
      rw [VM.run_pure]
      refine ⟨rfl, fun _ e => ?_, ?_, fun _ => rfl⟩
      · cases e; show st.stack = st.stack.pop.push .null; rw [← hv]; exact hst
      · intro e he; cases he
    · rename_i c hv
      rw [VM.run_pure]
      refine ⟨rfl, fun _ e => ?_, ?_, fun _ => rfl⟩
      · cases e; show st.stack = st.stack.pop.push (.cell c); rw [← hv]; exact hst
      · intro e he; cases he
    · rw [VM.run_throw]
      refine ⟨rfl, ?_, ?_, fun _ => rfl⟩
      · intro a ha; cases ha
      · intro e he; cases he; decide
  · rw [VM.bindRes_error]
    steps_leaf

/-- **`DICT{,I,U}GET{,REF}`**: the value is the one the dictionary has at the key. -/
theorem Steps.dictGetHas (intKey unsigned byRef : Bool) : Steps (DictTail.dictGet intKey unsigned byRef) (fun _ s s' =>
    ∃ (s0 : Stack) (a : Value) (root : Option Cell) (n : Int), s = ((s0.push a).push (rootValue root)).push (.int (.num n)) ∧
      GetLeaves byRef root n (KeyOf intKey unsigned n.toNat a) s0 s') := by
  unfold DictTail.dictGet
  refine Steps.mono (Steps.bind (Steps.checkUnderflow _) fun _ => Steps.bind (Steps.popNat _) fun n => Steps.bind Steps.popRoot fun r =>
    (?_ : Steps _ (fun _ s s'' => ∃ s' v, s = s'.push v ∧ GetLeaves byRef r n (KeyOf intKey unsigned n v) s' s''))) ?_
  · have rest : ∀ (P : BitString → Prop) (k : Option BitString), (∀ key, k = some key → P key ∧ key.size = n) → Steps (match k with
        | none => VM.pushSmallInt 0
        | some k => DictTail.getTail r k byRef) (fun _ s s' => GetLeaves byRef r n P s s') := by
      intro P k hk
      cases k with
      | none => exact Steps.mono (Steps.push (.int (.num 0))) fun _ s s' h => Or.inr h
      | some k => exact Steps.getTailHas r k byRef n (hk k rfl).1 (hk k rfl).2
    cases intKey
    · simp only [Bool.false_eq_true, if_false]
      refine Steps.mono (Steps.bind Steps.popTheSlice fun k => (?_ : Steps _ (fun _ s s' => GetLeaves byRef r n (KeyOf false unsigned n (.slice k)) s s'))) ?_
      · split
        · rename_i hk
          rw [pure_bind]
          exact rest _ (some (k.readBits n)) fun key h => by cases h; exact ⟨⟨k, rfl, rfl⟩, Slice.readBits_size_of_haveBits hk⟩
        · exact Steps.throwThen (by decide) _ _
      · rintro _ s s'' ⟨k, s1, h1, h2⟩
        exact ⟨s1, _, h1, h2⟩
    · simp only [if_true, pure_bind]
      refine Steps.mono (Steps.bind Steps.popTheInt fun k => rest (KeyOf true unsigned n (.int (.num k))) _ fun key h => ⟨⟨k, rfl, h⟩, dictKeyBits?_size h⟩) ?_
      rintro _ s s'' ⟨k, s1, h1, h2⟩
      exact ⟨s1, _, h1, h2⟩
  · rintro _ s s'' ⟨_, s1, h1, n, s2, h2, r, s3, h3, s4, v4, h4, h5⟩
    exact ⟨s4, v4, r, n, by rw [← h4, ← h3, ← h2, h1], h5⟩

/-- The value `v` is that of the dictionary `o` with keys of `n` bits at the key `k`, all three values of the stack. -/
def IsValueOf (intKey unsigned : Bool) (n o k : SVal) (v : Slice) : Prop :=
  ∀ (m : Int) (root : Option Cell), n.den = .int (.num m) → o.den = rootValue root → HasValue root m (KeyOf intKey unsigned m.toNat k.den) v

/-- The cell `c` is the reference of such a value. -/
def IsRefOf (intKey unsigned : Bool) (n o k : SVal) (c : Cell) : Prop := ∃ v : Slice, c = v.cell.refs[v.refPos]! ∧ IsValueOf intKey unsigned n o k v

/-- `DICT{,I,U}GET{,REF}`. -/
def wDictGet (intKey unsigned byRef : Bool) : Wp := fun _ _ K' s => match s.stack with
  | n :: o :: k :: l =>
    (match byRef with
      | false => ∀ (c : Cell) (b r : Nat), IsValueOf intKey unsigned n o k ⟨c, b, r⟩ → K' (s.setStack (.int (-1) :: .slice c b 0 r :: l))
      | true => ∀ c : Cell, IsRefOf intKey unsigned n o k c → K' (s.setStack (.int (-1) :: .cell c :: l))) ∧ K' (s.setStack (.int 0 :: l))
  | _ => True

theorem dictGet_rule (intKey unsigned byRef : Bool) : Rule (.dictGet intKey unsigned byRef) (wDictGet intKey unsigned byRef) := by
  refine steps_rule (DictTail.getHandler_eq intKey unsigned byRef) (Steps.dictGetHas intKey unsigned byRef) ?_
  rintro Γ K K' s hw s' ⟨s0, a, root, n, h, hok⟩
  obtain ⟨v1, l1, e1, h1, hn⟩ := denStack_push h
  obtain ⟨v2, l2, rfl, h2, ho⟩ := denStack_push h1.symm
  obtain ⟨v3, l, rfl, rfl, hk⟩ := denStack_push h2.symm
  unfold wDictGet at hw
  rw [e1] at hw
  simp only at hw
  have is : ∀ v, HasValue root n (KeyOf intKey unsigned n.toNat a) v → IsValueOf intKey unsigned v1 v2 v3 v := by
    intro v hv m root' h1 h2
    rw [← hn] at h1; rw [← ho] at h2; rw [← hk]
    cases h1
    cases root <;> cases root' <;> cases h2 <;> exact hv
  rcases hok with ⟨v, hv, rfl⟩ | rfl
  · cases byRef with
    | false => exact ⟨.int (-1) :: .slice v.cell v.bitPos 0 v.refPos :: l, rfl, Or.inr (hw.1 v.cell v.bitPos v.refPos (is v hv))⟩
    | true => exact ⟨.int (-1) :: .cell _ :: l, rfl, Or.inr (hw.1 _ ⟨v, rfl, is v hv⟩)⟩
  · exact ⟨.int 0 :: l, rfl, Or.inr hw.2⟩

end TvmLean.Engine
