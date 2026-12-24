import TvmLean.Proofs.Engine.RulesMore
import TvmLean.Proofs.Exec.Spec.ArithExt

/-!
# The engine: rules of the bitwise operations, `CONDSEL`, the loads of integers
-/

namespace TvmLean.Engine

open TvmLean Framed

/-! ## Two integers by a specification -/

/-- A finite integer, a type check otherwise; nothing is known of a NaN. -/
def finK (v : SVal) (f : Int → Prop) : Prop :=
  match v with
  | .int n => f n
  | .flag p _ => f (if p then -1 else 0)
  | .any v => (∀ n, v = .int (.num n) → f n) ∧ v ≠ .int .nan
  | .nan => False
  | _ => True

theorem finK_ivK {v : SVal} {f : Int → Prop} (h : finK v f) : ivK v fun i => ∃ n, i = .num n ∧ f n := by
  cases v with
  | int n => exact ⟨n, rfl, h⟩
  | flag p d => exact ⟨_, rfl, h⟩
  | any v => exact ⟨fun n e => ⟨n, rfl, h.1 n e⟩, fun e => absurd e h.2⟩
  | nan => exact h.elim
  | _ => trivial

/-- `AND`, `OR`, `XOR`: of two truth values a truth value. -/
def wBit (fl : Prop → Prop → Prop) (d : ∀ p q, Decidable p → Decidable q → Decidable (fl p q)) (g : Int → Int → Int) : Wp := fun _ K _ s =>
  popK s.stack fun vy l => popK l fun vx l => match vy with
    | .flag q dq => match vx with
      | .flag p dp => K (s.setStack (.flag (fl p q) (d p q dp dq) :: l))
      | vx => finK vx fun a => Fits a → K (s.setStack (.int (g a (if q then -1 else 0)) :: l))
    | vy => finK vy fun b => finK vx fun a => Fits a → Fits b → K (s.setStack (.int (g a b) :: l))

instance (n : Int) : Decidable (Fits n) := inferInstanceAs (Decidable (_ ∧ _))

theorem bit_rule {i : Instr} {fl : Prop → Prop → Prop} {d : ∀ p q, Decidable p → Decidable q → Decidable (fl p q)} {g : Int → Int → Int}
    (lost : Int → Int → Int → Bool)
    (hg : ∀ (p q : Prop) (dp : Decidable p) (dq : Decidable q),
      g (if p then -1 else 0) (if q then -1 else 0) = @ite Int (fl p q) (d p q dp dq) (-1) 0)
    (hspec : ∀ (st : VmState) (S : Stack) (x y : Int), st.stack = (S.push (.int (.num x))).push (.int (.num y)) →
      ExceptT.run (execInstr i) st = if ¬Fits x then (.error .rangeChk, { st with stack := S })
        else if ¬Fits y then (.error .rangeChk, { st with stack := S })
        else if lost x y (g x y) then (.error .intOv, { st with stack := S }) else (.ok (), { st with stack := S.push (.int (.num (g x y))) }))
    (f : IntVal → IntVal → VM Unit)
    (e : ∀ x, ExceptT.run (execInstr i) x = ExceptT.run (VM.checkUnderflow 2 >>= fun _ => VM.popInt >>= fun y => VM.popInt >>= fun x => f y x) x) :
    Rule i (wBit fl d g) := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw
  rw [e]
  refine Out.bind (Out.checkUnderflow h ?_)
  -- both popped as integers
  have hw' : popIntK s.stack fun iy l => popIntK l fun ix l => ∃ a b, iy = .num b ∧ ix = .num a ∧
      (Fits a → Fits b → ∃ v : SVal, v.den = .int (.num (g a b)) ∧ K (s.setStack (v :: l))) := by
    unfold wBit at hw
    cases hl : s.stack with
    | nil => trivial
    | cons vy l =>
      rw [hl] at hw
      cases l with
      | nil => 
        unfold popIntK
        cases vy <;> first | trivial | exact ⟨fun _ _ => trivial, fun _ => trivial⟩
      | cons vx l =>
        simp only [popK] at hw
        unfold popIntK
        have gen : ∀ {b : Int}, (finK vx fun a => Fits a → Fits b → K (s.setStack (.int (g a b) :: l))) →
            popIntK (vx :: l) fun ix l => ∃ a b', IntVal.num b = .num b' ∧ ix = .num a ∧
              (Fits a → Fits b' → ∃ v : SVal, v.den = .int (.num (g a b')) ∧ K (s.setStack (v :: l))) := by
          intro b hb
          have := finK_ivK hb
          unfold popIntK
          revert this
          cases vx with
          | any v =>
            intro this
            refine ⟨fun n e => ?_, fun e => ?_⟩
            · obtain ⟨m, e1, h1⟩ := this.1 n e
              exact ⟨m, b, rfl, e1, fun ha hb' => ⟨_, rfl, h1 ha hb'⟩⟩
            · obtain ⟨m, e1, _⟩ := this.2 e; cases e1
          | int => intro ⟨m, e1, h1⟩; exact ⟨m, b, rfl, e1, fun ha hb' => ⟨_, rfl, h1 ha hb'⟩⟩
          | flag => intro ⟨m, e1, h1⟩; exact ⟨m, b, rfl, e1, fun ha hb' => ⟨_, rfl, h1 ha hb'⟩⟩
          | nan => intro ⟨m, e1, _⟩; cases e1
          | _ => intro _; trivial
        cases vy with
        | flag q dq =>
          cases vx with
          | flag p dp =>
            refine ⟨_, _, rfl, rfl, fun _ _ => ⟨.flag (fl p q) (d p q dp dq), ?_, hw⟩⟩
            simp only [SVal.den]
            rw [hg p q dp dq]
          | int => exact ⟨_, _, rfl, rfl, fun ha _ => ⟨_, rfl, hw ha⟩⟩
          | nan => exact hw.elim
          | any v => exact ⟨fun n e => ⟨_, _, rfl, rfl, fun ha _ => ⟨_, rfl, hw.1 n e ha⟩⟩, fun e => absurd e hw.2⟩
          | _ => trivial
        | int b => exact gen hw
        | nan => exact hw.elim
        | any v => exact ⟨fun n e => gen (hw.1 n e), fun e => absurd e hw.2⟩
        | _ => trivial
  refine Out.bind (Out.popInt' h rfl hw' ?_)
  intro iy l y hw hh
  refine Out.bind (Out.popInt' hh (setStack_stack _) hw ?_)
  intro ix l y hw hh
  obtain ⟨a, b, rfl, rfl, hw⟩ := hw
  rw [setStack_setStack] at hh
  have e1 := hspec { y with stack := (y.stack.push (.int (.num a))).push (.int (.num b)) } y.stack a b rfl
  rw [e, VM.run_bind, VM.run_checkUnderflow, if_neg (by simp), VM.bindRes_ok, VM.run_bind, VM.run_popInt] at e1
  simp only [VM.back_push, Array.pop_push, VM.bindRes_ok, VM.run_bind, VM.run_popInt, Array.size_push, Nat.zero_lt_succ, dif_pos] at e1
  refine Eq.subst (motive := fun m => Out x₀ R m _) e1.symm ?_
  refine Out.iteRes (fun _ => hh.err' (e := .rangeChk) (by decide)) (fun ha => ?_)
  refine Out.iteRes (fun _ => hh.err' (e := .rangeChk) (by decide)) (fun hb => ?_)
  refine Out.iteRes (fun _ => hh.err' (e := .intOv) (by decide)) (fun _ => ?_)
  obtain ⟨v, e2, hw⟩ := hw (Decidable.not_not.mp ha) (Decidable.not_not.mp hb)
  rw [← e2]
  exact Here.next (hh.setStack' (l := v :: l) (by rw [hh.den.stack, setStack_stack]; rfl)) (hK _ (by last))

theorem and_rule : Rule .and_ (wBit And (fun _ _ _ _ => inferInstance) fun x y => (BitVec.ofInt 257 x &&& BitVec.ofInt 257 y).toInt) := by
  refine bit_rule logOpLost ?_ (fun st S x y hs => Spec.and_ st S x y hs) ?f (fun x => ?h)
  case h => (vm_open; rfl)
  · intro p q dp dq
    by_cases p <;> by_cases q <;> simp [*] <;> decide

theorem or_rule : Rule .or (wBit Or (fun _ _ _ _ => inferInstance) fun x y => (BitVec.ofInt 257 x ||| BitVec.ofInt 257 y).toInt) := by
  refine bit_rule logOpLost ?_ (fun st S x y hs => Spec.or st S x y hs) ?f (fun x => ?h)
  case h => (vm_open; rfl)
  · intro p q dp dq
    by_cases p <;> by_cases q <;> simp [*] <;> decide

/-! ## `CONDSEL` -/

def wCondSel : Wp := fun _ _ K' s => popK s.stack fun vy l => popK l fun vx l => popBoolK l fun p _ l =>
  (p → K' (s.setStack (vx :: l))) ∧ (¬p → K' (s.setStack (vy :: l)))

theorem condSel_rule : Rule (.contExt .condSel) wCondSel := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.pop'
  intro vy l y hw hh
  pop_next Out.pop'
  intro vx l y hw hh
  pop_next Out.popBool'
  intro p d l y hw hh
  refine Out.ite (fun hp => ?_) (fun hp => ?_)
  · exact Out.pushLast (K := K') hK' hh vx rfl (by simp only [setStack_setStack, setStack_stack]; exact hw.1 (by simpa using hp))
  · exact Out.pushLast (K := K') hK' hh vy rfl (by simp only [setStack_setStack, setStack_stack]; exact hw.2 (by simpa using hp))

/-! ## `LDI`, `PLDU`, `PLDI` -/

/-- A load of an integer of `k` bits (`{P}LD{I,U} k`, not quiet). -/
def wLoadInt (unsigned prefetch : Bool) (k : Nat) : Wp := fun _ K _ s => match k with
  | 0 => False
  | _ => popSliceK s.stack fun c b o r l => b + (o + k) ≤ c.bits.size →
    match unsigned with
    | true => match prefetch with
      | true => K (s.setStack (.int (Int.ofNat (bitsToNat (Slice.readBits ⟨c, b + o, r⟩ k))) :: l))
      | false => K (s.setStack (.slice c b (o + k) r :: .int (Int.ofNat (bitsToNat (Slice.readBits ⟨c, b + o, r⟩ k))) :: l))
    | false => match prefetch with
      | true => K (s.setStack (.int (bitsToIntSignedTwos (Slice.readBits ⟨c, b + o, r⟩ k)) :: l))
      | false => K (s.setStack (.slice c b (o + k) r :: .int (bitsToIntSignedTwos (Slice.readBits ⟨c, b + o, r⟩ k)) :: l))

/-- A number pushed that is not known to fit (else an exception). -/
theorem Out.pushNum {Γ : Ctx} {x₀ : VmState} {R : Array BitString} {s : SState} {x : VmState} (h : Here Γ x₀ R s x) (n : Int)
    {Q : Unit → VmState → Prop} (k : ∀ l, Here Γ x₀ R (s.setStack (.int n :: s.stack)) { x with stack := l } → Q () { x with stack := l }) :
    Out x₀ R (ExceptT.run (VM.pushIntQuiet (.num n) false) x) Q :=
  Out.pushIntQuiet h (i := .num n) (quiet := false) (F := fun v => v = .int n) (fun _ => rfl) fun _ l hv hh => k l (hv ▸ hh)

theorem loadInt_rule (unsigned prefetch : Bool) (k : Nat) : Rule (.loadInt unsigned prefetch false k) (wLoadInt unsigned prefetch k) := by
  rule_start
  cases k with
  | zero => exact hw.elim
  | succ k =>
    rw [if_neg (by simp)]
    refine Out.bind (Out.pure ?_)
    pop_next Out.popSlice'
    intro c b o r l y hw hh
    refine Out.ite (fun hb => ?_) (fun _ => hh.err' (e := .cellUnd) (by decide))
    have hw := hw (by simpa [Slice.haveBits, Nat.add_assoc] using hb)
    have e := Spec.loadInt { y with stack := y.stack.push (.slice ⟨c, b + o, r⟩) } y.stack ⟨c, b + o, r⟩ unsigned prefetch (k + 1) (Nat.succ_pos k) rfl
    simp only [Exec.reduceExecInstrRun, run_get_bind] at e
    rw [if_neg (by simp)] at e
    rw [VM.run_bind, VM.run_pure, VM.bindRes_ok, VM.run_bind, VM.run_popSlice] at e
    simp only [VM.back_push, Array.pop_push, VM.bindRes_ok, Array.size_push, Nat.zero_lt_succ, dif_pos] at e
    rw [if_pos hb, if_pos hb] at e
    refine Eq.subst (motive := fun m => Out x₀ R m _) e.symm ?_
    refine Out.iteRes (fun _ => ?_) (fun _ => hh.err' (e := .intOv) (by decide))
    have hs : y.stack = denStack l := by rw [hh.den.stack, setStack_stack]
    have ea : Value.slice (Slice.advanceBits ⟨c, b + o, r⟩ (k + 1)) = (SVal.slice c b (o + (k + 1)) r).den := by
      simp only [SVal.den, Slice.advanceBits, Nat.add_assoc]
    rw [ea, hs]
    cases unsigned with
    | true => cases prefetch with
      | true => exact Here.next (hh.setStack (.int _ :: l)) (hK _ (by last))
      | false => exact Here.next (hh.setStack (.slice c b (o + (k + 1)) r :: .int _ :: l)) (hK _ (by last))
    | false => cases prefetch with
      | true => exact Here.next (hh.setStack (.int _ :: l)) (hK _ (by last))
      | false => exact Here.next (hh.setStack (.slice c b (o + (k + 1)) r :: .int _ :: l)) (hK _ (by last))

end TvmLean.Engine
