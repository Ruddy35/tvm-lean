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

def wPushRefSlice (c : Cell) : Wp := fun _ K _ s => ∀ c', Loaded c c' → K (s.setStack (.slice c' 0 0 0 :: s.stack))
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

/-- An instruction of a finite integer: nothing is known of a NaN. -/
def wFin (f : Int → Int) : Wp := fun _ K _ s => popK s.stack fun v l => finK v fun a => Fits (f a) → K (s.setStack (.int (f a) :: l))
theorem fin_rule {i : Instr} (f : Int → Int) (g : IntVal → VM Unit)
    (e : ∀ x, ExceptT.run (execInstr i) x = ExceptT.run (VM.popInt >>= fun x => g x) x)
    (e1 : ∀ a, g (.num a) = VM.pushIntQuiet (.num (f a)) false) : Rule i (wFin f) := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hw
  rw [e]
  have hw' : popIntK s.stack fun i l => ∃ a, i = .num a ∧ (Fits (f a) → K (s.setStack (.int (f a) :: l))) := by
    unfold wFin at hw
    cases hl : s.stack with
    | nil => trivial
    | cons v l => rw [hl] at hw; exact finK_ivK hw
  refine Out.bind (Out.popInt' h rfl hw' ?_)
  rintro i l y ⟨a, rfl, hw⟩ hh
  rw [e1]
  refine Out.intLast (K := K) hK hh ?_
  intro hf
  simp only [setStack_setStack, setStack_stack]
  exact hw hf

theorem negate_rule : Rule .negate (wFin fun a => -a) := by
  refine fin_rule _ ?f (fun x => ?h) ?a
  case h => (vm_open; rfl)
  case a => (intro a; rfl)
theorem lshiftConst_rule (k : Nat) : Rule (.lshiftConst false k) (wFin fun a => a * 2 ^ k) := by
  refine fin_rule _ ?f (fun x => ?h) ?a
  case h => (vm_open; rfl)
  case a => (intro a; rfl)
theorem rshiftConst_rule (k : Nat) : Rule (.rshiftConst false k) (wFin fun a => floorDivPow2 a k) := by
  refine fin_rule _ ?f (fun x => ?h) ?a
  case h => (vm_open; rfl)
  case a => (intro a; rfl)
theorem addInt_rule (k : Int) : Rule (.addInt k) (wFin fun a => a + k) := by
  refine fin_rule _ ?f (fun x => ?h) ?a
  case h => (vm_open; rfl)
  case a => (intro a; rfl)
theorem mulInt_rule (k : Int) : Rule (.mulInt k) (wFin fun a => a * k) := by
  refine fin_rule _ ?f (fun x => ?h) ?a
  case h => (vm_open; rfl)
  case a => (intro a; rfl)

end TvmLean.Engine
