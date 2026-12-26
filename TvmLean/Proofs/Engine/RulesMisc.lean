import TvmLean.Proofs.Engine.RulesCell2
import TvmLean.Proofs.Exec.Spec.MsgAddr

/-!
# The engine: rules of builders, constants, more arithmetic, the flags of missing values
-/

namespace TvmLean.Engine

open TvmLean Framed

/-! ## Constants -/

def wPushVal (v : SVal) : Wp := fun _ K _ s => K (s.setStack (v :: s.stack))

theorem pushSliceConst_rule (t : Slice) : Rule (.pushSliceConst t) (wPushVal (.slice t.cell t.bitPos 0 t.refPos)) := by
  rule_start
  exact Out.pushLast (K := K) hK h (.slice t.cell t.bitPos 0 t.refPos) rfl hw

theorem pushRef_rule (c : Cell) : Rule (.pushRef c) (wPushVal (.cell c)) := by
  rule_start
  exact Out.pushLast (K := K) hK h (.cell c) rfl hw

def wPushRefSlice (c : Cell) : Wp := fun Γ K _ s => ∀ c', Loaded Γ.libs Γ.gv c c' → K (s.setStack (.slice c' 0 0 0 :: s.stack))
theorem pushRefSlice_rule (c : Cell) : Rule (.pushRefSlice c) (wPushRefSlice c) := by
  rule_start
  refine Out.bind (Out.loadAny h c fun c' y hl hh => ?_)
  exact Out.pushLast (K := K) hK hh (.slice c' 0 0 0) rfl (hw c' hl)

def wPushLit (n : Int) : Wp := fun _ K _ s => match fitsLit n with
  | true => K (s.setStack (.int n :: s.stack))
  | false => False
theorem intPow2_dec (e : Nat) : intPow2 e - 1 = Int.ofNat (Nat.pow 2 e - 1) := by
  have h : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have h1 : ((2 ^ e - 1 : Nat) : Int) = ((2 ^ e : Nat) : Int) - ((1 : Nat) : Int) := Int.ofNat_sub h
  have h2 : ((2 ^ e : Nat) : Int) = (2 : Int) ^ e := by rw [Int.natCast_pow]; rfl
  exact (by rw [h1, h2]; rfl : intPow2 e - 1 = ((2 ^ e - 1 : Nat) : Int))

theorem pushPow2Dec_rule (e : Nat) : Rule (.pushPow2Dec e) (wPushLit (Int.ofNat (Nat.pow 2 e - 1))) := by
  rule_start
  rw [intPow2_dec]
  generalize Int.ofNat (Nat.pow 2 e - 1) = n at hw ⊢
  unfold wPushLit at hw
  split at hw
  · exact Out.intLast (K := K) hK h fun _ => hw
  · exact hw.elim

/-! ## Builders -/

/-- The `k + 1` bits of an integer in two's complement. -/
def twosBits (n : Int) (k : Nat) : BitString :=
  if n ≥ 0 then natToBits n.toNat (k + 1) else natToBits (1 <<< (k + 1) - (-n).toNat) (k + 1)

theorem intToBitsTwos_eq (n : Int) (k : Nat) :
    intToBitsTwos n (k + 1) = if n < -2 ^ k ∨ n ≥ 2 ^ k then .error .rangeChk else .ok (twosBits n k) := by
  unfold intToBitsTwos twosBits
  rw [if_neg (by omega)]
  simp only [Nat.add_sub_cancel, intPow2_eq, decide_eq_true_eq]
  by_cases h : n < -2 ^ k ∨ n ≥ 2 ^ k
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]
    by_cases h0 : n ≥ 0
    · rw [if_pos h0, if_pos h0]; rfl
    · rw [if_neg h0, if_neg h0]; rfl

/-- The end of `STI`: the bits of the integer stored, or range_chk. -/
theorem stiEnd {Γ : Ctx} {x₀ : VmState} {R : Array BitString} {s : SState} {y : VmState} {m k : Nat} {K : SState → Prop} {b : Builder} {n : Int}
    {l : List SVal} (hK : ∀ s, K s → Later Γ m s) (hh : Here Γ x₀ R (s.setStack l) y)
    (hw : (-2 ^ k ≤ n ∧ n < 2 ^ k) → K (s.setStack (.builder (b.storeBits (twosBits n k)) :: l))) :
    Out x₀ R (ExceptT.run (match intToBitsTwos n (k + 1) with
      | .ok bs => VM.push (.builder (b.storeBits bs)) | .error e => throw e : VM Unit) y) (fun _ y => Next Γ x₀ R m y) := by
  rw [intToBitsTwos_eq]
  by_cases h : n < -2 ^ k ∨ n ≥ 2 ^ k
  · rw [if_pos h]; exact hh.err' (e := .rangeChk) (by decide)
  · rw [if_neg h]
    have hw := hw (by omega)
    exact Out.pushLast (K := K) hK hh (.builder (b.storeBits (twosBits n k))) rfl (by last)

/-- `STI n`. -/
def wSti (k : Nat) : Wp := fun _ K _ s => match k with
  | 0 => False
  | _ => popBuilderK s.stack fun b l => popFinK l fun n l =>
      (b.bits.size + k ≤ 1023 ∧ b.refs.size ≤ 4) → (-2 ^ (k - 1) ≤ n ∧ n < 2 ^ (k - 1)) →
        K (s.setStack (.builder (b.storeBits (twosBits n (k - 1))) :: l))

theorem sti_rule (k : Nat) : Rule (.sti k) (wSti k) := by
  rule_start
  cases k with
  | zero => exact hw.elim
  | succ k =>
    rw [if_neg (by simp)]
    refine Out.bind (Out.pure ?_)
    refine Out.bind (Out.checkUnderflow h ?_)
    pop_next Out.popBuilder'
    intro b l y hw hh
    have hw' : popIntK l fun i l => ∀ n, i = .num n → (b.bits.size + (k + 1) ≤ 1023 ∧ b.refs.size ≤ 4) →
        (-2 ^ k ≤ n ∧ n < 2 ^ k) → K (s.setStack (.builder (b.storeBits (twosBits n k)) :: l)) := by
      unfold popFinK at hw
      unfold popIntK
      split at hw
      · trivial
      · rename_i v l
        cases v with
        | int n => intro m e; cases e; exact hw
        | flag p d => intro m e; cases e; exact hw
        | nan => intro m e; cases e
        | any v => exact ⟨fun n e m e' => by cases e'; exact hw n e, fun _ m e' => by cases e'⟩
        | _ => trivial
    refine Out.bind (Out.popInt' hh (setStack_stack _) hw' ?_)
    intro i l y hw hh
    refine Out.ite (fun _ => hh.err' (e := .cellOv) (by decide)) (fun hb => ?_)
    refine Out.bind (Out.pure ?_)
    cases i with
    | nan => exact hh.err' (e := .rangeChk) (by decide)
    | num n =>
      have hb : b.bits.size + (k + 1) ≤ 1023 ∧ b.refs.size ≤ 4 := by simpa [Builder.canExtendBy] using hb
      have hw := hw n rfl hb
      rw [setStack_setStack] at hh
      exact stiEnd hK hh hw

/-- `STREF`. -/
def wStref : Wp := fun _ K _ s => popBuilderK s.stack fun b l => popCellK l fun c l =>
  (b.bits.size ≤ 1023 ∧ b.refs.size + 1 ≤ 4) → K (s.setStack (.builder { bits := b.bits, refs := b.refs.push c } :: l))
theorem stref_rule : Rule .stref wStref := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popBuilder'
  intro b l y hw hh
  pop_next Out.popCell'
  intro c l y hw hh
  refine Out.ite (fun hb => ?_) (fun _ => hh.err' (e := .cellOv) (by decide))
  have hw := hw (by simpa [Builder.canExtendBy] using hb)
  exact Out.pushLast (K := K) hK hh (.builder { bits := b.bits, refs := b.refs.push c }) rfl (by last)

/-- A slice appended to a builder. -/
def storeSlice (b : Builder) (s : Slice) : Builder :=
  { bits := b.bits ++ s.toCellRemaining.bits, refs := b.refs ++ s.toCellRemaining.refs }

/-- The builder has room for the slice. -/
def Room (b : Builder) (s : Slice) : Prop := b.canExtendBy s.toCellRemaining.bits.size s.toCellRemaining.refs.size = true

/-- `STSLICE`, `STSLICER`. -/
def wStSlice (rev : Bool) : Wp := fun _ K _ s => match rev with
  | false => popBuilderK s.stack fun b l => popSliceK l fun c p o r l =>
      Room b ⟨c, p + o, r⟩ → K (s.setStack (.builder (storeSlice b ⟨c, p + o, r⟩) :: l))
  | true => popSliceK s.stack fun c p o r l => popBuilderK l fun b l =>
      Room b ⟨c, p + o, r⟩ → K (s.setStack (.builder (storeSlice b ⟨c, p + o, r⟩) :: l))

theorem stSlice_rule (rev : Bool) : Rule (.stSlice rev false) (wStSlice rev) := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  cases rev with
  | false =>
    pop_next Out.popBuilder'
    intro b l y hw hh
    pop_next Out.popSlice'
    intro c p o r l y hw hh
    refine Out.bind (Out.pure ?_)
    refine Out.ite (fun hb => ?_) (fun _ => hh.err' (e := .cellOv) (by decide))
    refine Out.bind (Out.push hh (.builder (storeSlice b ⟨c, p + o, r⟩)) fun hh => ?_)
    exact Out.pure (hh.next (hK _ (by have := hw hb; last)))
  | true =>
    pop_next Out.popSlice'
    intro c p o r l y hw hh
    pop_next Out.popBuilder'
    intro b l y hw hh
    refine Out.bind (Out.pure ?_)
    refine Out.ite (fun hb => ?_) (fun _ => hh.err' (e := .cellOv) (by decide))
    refine Out.bind (Out.push hh (.builder (storeSlice b ⟨c, p + o, r⟩)) fun hh => ?_)
    exact Out.pure (hh.next (hK _ (by have := hw hb; last)))

def wStSliceConst (t : Slice) : Wp := fun _ K _ s => popBuilderK s.stack fun b l => Room b t → K (s.setStack (.builder (storeSlice b t) :: l))
theorem stSliceConst_rule (t : Slice) : Rule (.stSliceConst t) (wStSliceConst t) := by
  rule_start
  pop_next Out.popBuilder'
  intro b l y hw hh
  refine Out.ite (fun hb => ?_) (fun _ => hh.err' (e := .cellOv) (by decide))
  have hw := hw hb
  exact Out.pushLast (K := K) hK hh (.builder (storeSlice b t)) rfl (by last)

/-- `STZEROES`. -/
def wStZeroes : Wp := fun _ K _ s => popNatK s.stack 1023 fun k l => popBuilderK l fun b l =>
  b.bits.size + k ≤ 1023 ∧ b.refs.size ≤ 4 → K (s.setStack (.builder (b.storeBits (Array.replicate k false)) :: l))
theorem stZeroes_rule : Rule .stZeroes wStZeroes := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popNat'
  intro k l y _ hw hh
  pop_next Out.popBuilder'
  intro b l y hw hh
  refine Out.ite (fun hb => ?_) (fun _ => hh.err' (e := .cellOv) (by decide))
  have hw := hw (by simpa [Builder.canExtendBy] using hb)
  exact Out.pushLast (K := K) hK hh (.builder _) rfl (by last)

/-- A dictionary stored: its bit, and its root if there is one. -/
def storeMaybe (b : Builder) (o : Option Cell) : Builder :=
  match o with
  | some c => { bits := (b.storeBits #[o.isSome]).bits, refs := (b.storeBits #[o.isSome]).refs.push c }
  | none => b.storeBits #[o.isSome]

/-- `STDICT`. -/
def wStdict : Wp := fun _ K _ s => popBuilderK s.stack fun b l => popMaybeK l fun o l =>
  b.canExtendBy 1 (if o.isSome = true then 1 else 0) = true → K (s.setStack (.builder (storeMaybe b o) :: l))
theorem stdict_rule : Rule .stdict wStdict := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popBuilder'
  intro b l y hw hh
  pop_next Out.popMaybe'
  intro o l y hw hh
  refine Out.ite (fun _ => hh.err' (e := .cellOv) (by decide)) (fun hb => ?_)
  refine Out.bind (Out.pure ?_)
  have hw := hw (by simpa using hb)
  exact Out.pushLast (K := K) hK hh (.builder (storeMaybe b o)) (by unfold storeMaybe; cases o <;> rfl) (by last)

/-! ## Hashes, comparisons -/

def wHashCU : Wp := fun _ K _ s => popCellK s.stack fun c l =>
  Fits (Int.ofNat (cellHash c)) → K (s.setStack (.int (Int.ofNat (cellHash c)) :: l))
theorem hashCU_rule : Rule (.cryptoOp .hashCU) wHashCU := by
  rule_start
  pop_next Out.popCell'
  intro c l y hw hh
  have e : IntVal.num (Int.ofNat (bytesToNatBE c.hashBytes)) = .num (Int.ofNat (cellHash c)) := by rw [cellHash_eq]
  rw [e]
  refine Out.intLast (K := K) hK hh ?_
  intro hf
  simp only [setStack_setStack, setStack_stack]
  exact hw hf

/-! ## More arithmetic -/

theorem subr_rule : Rule .subr (wBin (fun x y => y.sub x) false) := bin_rule _ _ (by intro x; vm_open)
theorem min_rule : Rule .min (wBin IntVal.min false) := bin_rule _ _ (by intro x; vm_open)

/-- `MAX`. -/
def maxVal (x y : IntVal) : IntVal := match y, x with
  | .num a, .num b => .num (if a ≤ b then b else a)
  | _, _ => .nan
theorem max_rule : Rule .max (wBin maxVal false) := by
  refine bin_rule _ _ (fun x => ?_)
  vm_open
  refine congrArg (fun m : VM Unit => ExceptT.run m x) ?_
  refine congrArg (VM.checkUnderflow 2 >>= ·) (funext fun _ => ?_)
  refine congrArg (VM.popInt >>= ·) (funext fun a => ?_)
  refine congrArg (VM.popInt >>= ·) (funext fun b => ?_)
  cases a <;> cases b <;> rfl

/-- The number a value is; of a NaN nothing is asked: the instruction raises int_ov. -/
def numK (v : SVal) (f : Int → Prop) : Prop :=
  match v with
  | .int n => f n
  | .flag p _ => f (if p then -1 else 0)
  | .any v => ∀ n, v = .int (.num n) → f n
  | _ => True

theorem numK_ivK {v : SVal} {f : Int → Prop} (h : numK v f) : ivK v fun i => ∀ n, i = .num n → f n := by
  unfold numK at h
  unfold ivK
  cases v with
  | int n => intro m e; cases e; exact h
  | flag p d => intro m e; cases e; exact h
  | nan => intro m e; cases e
  | any v => exact ⟨fun n e m e' => by cases e'; exact h n e, fun _ m e' => by cases e'⟩
  | _ => trivial

/-- An instruction of an integer that is not quiet. -/
def wFin (f : Int → Int) : Wp := fun _ K _ s => popK s.stack fun v l => numK v fun a => Fits (f a) → K (s.setStack (.int (f a) :: l))
theorem fin_rule {i : Instr} (f : Int → Int) (g : IntVal → VM Unit)
    (e : ∀ x, ExceptT.run (execInstr i) x = ExceptT.run (VM.popInt >>= fun x => g x) x)
    (e1 : ∀ a, g (.num a) = VM.pushIntQuiet (.num (f a)) false) (e2 : g .nan = VM.pushIntQuiet .nan false) : Rule i (wFin f) := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw
  rw [e]
  have hw' : popIntK s.stack fun i l => ∀ a, i = .num a → (Fits (f a) → K (s.setStack (.int (f a) :: l))) := by
    unfold wFin at hw
    cases hl : s.stack with
    | nil => trivial
    | cons v l => rw [hl] at hw; exact numK_ivK hw
  refine Out.bind (Out.popInt' h rfl hw' ?_)
  intro i l y hw hh
  cases i with
  | nan => rw [e2]; exact Out.intLast (K := K) hK hh (i := .nan) (quiet := false) trivial
  | num a =>
    rw [e1]
    refine Out.intLast (K := K) hK hh ?_
    intro hf
    simp only [setStack_setStack, setStack_stack]
    exact hw a rfl hf

theorem negate_rule : Rule .negate (wFin fun a => -a) := by
  refine fin_rule _ ?f (fun x => ?h) ?a ?b
  case h => (vm_open; rfl)
  case a => (intro a; rfl)
  case b => rfl
/-- As `wFin` for a shift, which gave a number for a NaN before global version 14: `nv`. -/
def wShift (f : Int → Int) (nv : IntVal) : Wp := fun Γ K _ s => popK s.stack fun v l =>
  numK v (fun a => Fits (f a) → K (s.setStack (.int (f a) :: l))) ∧ match nv with
    | .nan => True
    | .num m => match v with
      | .nan => Γ.gv < 14 → K (s.setStack (.int m :: l))
      | .any w => w = .int .nan → Γ.gv < 14 → K (s.setStack (.int m :: l))
      | _ => True

theorem shift_rule {i : Instr} (f : Int → Int) (nv : IntVal) (g : IntVal → VM Unit)
    (e : ∀ x, ExceptT.run (execInstr i) x = ExceptT.run (VM.popInt >>= fun x => g x) x)
    (e1 : ∀ a, g (.num a) = VM.pushIntQuiet (.num (f a)) false)
    (e2 : ∀ x, ExceptT.run (g .nan) x = ExceptT.run (VM.pushIntQuiet (if x.globalVersion ≥ 14 then .nan else nv) false) x) : Rule i (wShift f nv) := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw
  rw [e]
  have hw' : popIntK s.stack fun i l => (∀ a, i = .num a → (Fits (f a) → K (s.setStack (.int (f a) :: l)))) ∧
      (i = .nan → ∀ m, nv = .num m → Γ.gv < 14 → K (s.setStack (.int m :: l))) := by
    unfold wShift at hw
    cases hl : s.stack with
    | nil => trivial
    | cons v l =>
      rw [hl] at hw
      obtain ⟨h1, h2⟩ := hw
      have h1 := numK_ivK h1
      unfold popIntK
      unfold ivK at h1 ⊢
      cases v with
      | int n => exact ⟨h1, fun e => by cases e⟩
      | flag p d => exact ⟨h1, fun e => by cases e⟩
      | nan => exact ⟨h1, fun _ m e hg => by subst e; exact h2 hg⟩
      | any v => exact ⟨fun n e => ⟨h1.1 n e, fun e' => by cases e'⟩, fun e => ⟨h1.2 e, fun _ m e' hg => by subst e'; exact h2 e hg⟩⟩
      | _ => trivial
  refine Out.bind (Out.popInt' h rfl hw' ?_)
  intro i l y hw hh
  cases i with
  | nan =>
    rw [e2]
    split
    · exact Out.intLast (K := K) hK hh (i := .nan) (quiet := false) trivial
    · rename_i hg
      have hg : Γ.gv < 14 := by rw [← hh.den.gv]; omega
      cases nv with
      | nan => exact Out.intLast (K := K) hK hh (i := .nan) (quiet := false) trivial
      | num m =>
        refine Out.intLast (K := K) hK hh ?_
        intro _
        simp only [setStack_setStack, setStack_stack]
        exact hw.2 rfl m rfl hg
  | num a =>
    rw [e1]
    refine Out.intLast (K := K) hK hh ?_
    intro hf
    simp only [setStack_setStack, setStack_stack]
    exact hw.1 a rfl hf

theorem lshiftConst_rule (k : Nat) : Rule (.lshiftConst false k) (wShift (fun a => a * 2 ^ k) (.nanLshiftCpp k)) := by
  refine shift_rule _ _ ?f (fun x => ?h) ?a ?b
  case h => (vm_open; rfl)
  case a => (intro a; rfl)
  case b => (intro x; exact run_get_bind _ _)
theorem rshiftConst_rule (k : Nat) : Rule (.rshiftConst false k) (wShift (fun a => floorDivPow2 a k) (.nanRshiftCpp k)) := by
  refine shift_rule _ _ ?f (fun x => ?h) ?a ?b
  case h => (vm_open; rfl)
  case a => (intro a; rfl)
  case b => (intro x; exact run_get_bind _ _)
theorem addInt_rule (k : Int) : Rule (.addInt k) (wFin fun a => a + k) := by
  refine fin_rule _ ?f (fun x => ?h) ?a ?b
  case h => (vm_open; rfl)
  case a => (intro a; rfl)
  case b => rfl
theorem mulInt_rule (k : Int) : Rule (.mulInt k) (wFin fun a => a * k) := by
  refine fin_rule _ ?f (fun x => ?h) ?a ?b
  case h => (vm_open; rfl)
  case a => (intro a; rfl)
  case b => rfl

end TvmLean.Engine
