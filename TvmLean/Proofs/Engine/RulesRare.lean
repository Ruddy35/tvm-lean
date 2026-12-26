import TvmLean.Proofs.Engine.RulesAny
import TvmLean.Proofs.Engine.RulesTuple
import TvmLean.Proofs.Engine.RulesBig
import TvmLean.Proofs.Engine.RulesDex
import TvmLean.Proofs.Engine.RulesClosure
import TvmLean.Proofs.Exec.Spec.Rand
import TvmLean.Proofs.Exec.Spec.ContMany
import TvmLean.Proofs.Exec.Spec.Dispatch
import TvmLean.Proofs.Exec.Spec.Globals
import TvmLean.Proofs.Exec.Spec.VarArgs

/-!
# The engine: instructions that few codes have

`RANDU256`, `RAND`, `SETRAND`: a number, and the parameters of the run with another seed (`seeded`: all but the entry 6 as they were). The forms with a number
on the stack (`TUPLEVAR`, `UNTUPLEVAR`, `SETGLOBVAR`, `GETGLOBVAR`, `CALLXVARARGS`): as those with it in the code, where it is a numeral.
`SETCONTCTRMANY`, `PREPAREDICT`.
-/

namespace TvmLean.Engine

open TvmLean Framed

set_option maxHeartbeats 1000000

/-! ## Any values of a kind -/

theorem stVarInt_rule (g : Bool) (k : Nat) : Rule (.cellExt (.stVarInt g k)) (wAny 2 [[.builder]]) := by any_steps
theorem isTuple_rule : Rule (.tupleOp .isTuple) (wAny 1 [[.lit (-1)], [.lit 0]]) := by any_steps
theorem sha256U_rule : Rule (.cryptoOp .sha256U) (wAny 1 [[.int]]) := by any_steps
theorem cmp3_rule : Rule .cmp (wAny 2 [[.int]]) := by any_steps

/-! ## `LDVARUINT32` and its like -/

/-- `LDVAR{U,}INT{16,32}`: the length in bytes in the first `lb` bits. -/
def loadVarK (g : Bool) (lb : Nat) (K : SState → Prop) (s : SState) : Prop := popSliceK s.stack fun c b o r l =>
  b + (o + lb) ≤ c.bits.size → b + (o + lb) + bitsToNat (Slice.readBits ⟨c, b + o, r⟩ lb) * 8 ≤ c.bits.size →
    K (s.setStack (.slice c (b + (o + lb) + bitsToNat (Slice.readBits ⟨c, b + o, r⟩ lb) * 8) 0 r ::
      .int (match g with
        | true => bitsToIntSignedTwos (Slice.readBits ⟨c, b + (o + lb), r⟩ (bitsToNat (Slice.readBits ⟨c, b + o, r⟩ lb) * 8))
        | false => Int.ofNat (bitsToNat (Slice.readBits ⟨c, b + (o + lb), r⟩ (bitsToNat (Slice.readBits ⟨c, b + o, r⟩ lb) * 8)))) :: l))

def wLdVarInt (g : Bool) (k : Nat) : Wp := fun _ K _ s => match k with
  | 16 => loadVarK g 4 K s
  | 32 => loadVarK g 5 K s
  | _ => False

theorem ldVarInt_rule (g : Bool) (k : Nat) : Rule (.cellExt (.ldVarInt g k)) (wLdVarInt g k) := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  have main : ∀ lb, loadVarK g lb K s → Out x₀ R (ExceptT.run (do
      let s0 ← VM.popSlice
      let (lenBytes, s1) ← liftM (s0.takeBitsAsNatCellUnd lb)
      if !s1.haveBits (lenBytes * 8) then throw .cellUnd
      VM.push (.int (.num (if g then bitsToIntSignedTwos (s1.readBits (lenBytes * 8)) else Int.ofNat (bitsToNat (s1.readBits (lenBytes * 8))))))
      VM.push (.slice (s1.advanceBits (lenBytes * 8)))) x) (fun _ y => Next Γ x₀ R n y) := by
    intro lb hw
    unfold loadVarK at hw
    pop_next Out.popSlice'
    intro c b o r l y hw hh
    by_cases h4 : Slice.haveBits ⟨c, b + o, r⟩ lb = true
    · have e : Slice.takeBitsAsNatCellUnd ⟨c, b + o, r⟩ lb = .ok (bitsToNat (Slice.readBits ⟨c, b + o, r⟩ lb), ⟨c, b + (o + lb), r⟩) := by
        rw [Slice.takeBitsAsNatCellUnd, if_pos h4]
        simp only [Slice.advanceBits, Nat.add_assoc]; rfl
      rw [e]
      refine Out.bind (Out.pure ?_)
      have h4' : b + (o + lb) ≤ c.bits.size := by simpa [Slice.haveBits, Nat.add_assoc] using h4
      refine Out.ite (fun _ => Out.bind (Out.throw hh (e := .cellUnd) (by decide))) (fun hb => Out.bind (Out.pure ?_))
      have hw := hw h4' (by simpa [Slice.haveBits] using hb)
      refine Out.bind (Out.push hh (.int _) fun hh => ?_)
      refine Out.pushLast (K := K) hK hh (.slice c (b + (o + lb) + bitsToNat (Slice.readBits ⟨c, b + o, r⟩ lb) * 8) 0 r) rfl ?_
      simp only [setStack_setStack, setStack_stack]
      cases g <;> exact hw
    · have e : Slice.takeBitsAsNatCellUnd ⟨c, b + o, r⟩ lb = .error .cellUnd := by
        rw [Slice.takeBitsAsNatCellUnd, if_neg h4]; rfl
      rw [e]
      exact hh.err' (e := .cellUnd) (by decide)
  unfold wLdVarInt at hw
  split at hw
  · exact main 4 hw
  · exact main 5 hw
  · exact hw.elim

/-! ## `XLOAD` -/

/-- A library looked for (`VM.loadLibrary`): some cell, or none. -/
theorem Out.loadLibrary {Γ : Ctx} {x₀ : VmState} {R : Array BitString} {s : SState} {x : VmState} (h : Here Γ x₀ R s x) (hash : BitString)
    {Q : Option Cell → VmState → Prop} (k : ∀ o y, Here Γ x₀ R s y → Q o y) : Out x₀ R (ExceptT.run (VM.loadLibrary hash) x) Q := by
  unfold VM.loadLibrary
  rw [run_get_bind]
  have hF := LoadFrame.admitLibrary x hash
  have hN := (VmState.admitLibrary_frame x hash).2
  generalize x.admitLibrary hash = A at hF hN
  obtain ⟨y, refused⟩ := A
  simp only at hF hN
  have hh : Here Γ x₀ R s y := by
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10, h11, h12, h13, h14⟩ := h
    have hm : Γ.mll = none → y.librariesMissed = #[] := fun hn => by rw [(hN (h7.trans hn)).1]; exact h14 hn
    unfold LoadFrame at hF
    rw [hF]
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10, h11, h12, h13, hm⟩
  simp only
  rw [VM.run_bind, VM.run_set, VM.bindRes_ok]
  exact Out.ite (fun _ => Out.pure (k _ _ hh)) (fun _ => Out.bind (Out.pure (Out.pure (k _ _ hh))))

/-- `XLOAD`: an ordinary cell is itself; what a library cell stands for is any cell. -/
def wXload : Wp := fun Γ K _ s => popCellK s.stack fun c l =>
  (match Nat.ble 5 Γ.lo with
    | true => c.special = false → K (s.setStack (.cell c :: l))
    | false => c.special = false ∨ Γ.gv < 5 → K (s.setStack (.cell c :: l))) ∧ (c.special = true → 5 ≤ Γ.gv → ∀ c' : Cell, K (s.setStack (.cell c' :: l)))
theorem xload_rule : Rule (.cellExt (.xload false)) wXload := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.popCell'
  intro c l y hw hh
  rw [run_get_bind]
  have hg : y.globalVersion = Γ.gv := hh.den.gv
  have hw : (c.special = false ∨ Γ.gv < 5 → K (s.setStack (.cell c :: l))) ∧ (c.special = true → 5 ≤ Γ.gv → ∀ c' : Cell, K (s.setStack (.cell c' :: l))) := by
    refine ⟨fun h => ?_, hw.2⟩
    have hw := hw.1
    split at hw
    · rename_i hlo
      exact hw (h.resolve_right (by have := Nat.le_of_ble_eq_true hlo; have := hΓ.ver; omega))
    · exact hw h
  refine Out.ite (fun hv => ?_) (fun hv => ?_)
  · refine Out.bind (Out.push hh (.cell c) fun hh => ?_)
    exact Out.pure (hh.next (hK _ (by simp only [setStack_setStack, setStack_stack]; exact hw.1 (.inr (hg ▸ hv)))))
  · have hv : 5 ≤ Γ.gv := by rw [← hg]; omega
    have hl : ∀ {Q : Unit → VmState → Prop}, (∀ y, Here Γ x₀ R (s.setStack l) y → Q () y) →
        Out x₀ R (ExceptT.run (VM.registerCellLoadSpecial c) y) Q := by
      intro Q k
      unfold VM.registerCellLoadSpecial
      rw [VM.run_bind, VM.run_modify, VM.bindRes_ok, run_get_bind]
      exact Out.ite (fun _ => (hh.load c).err' (e := .outOfGas) (by decide)) (fun _ => Out.pure (k _ (hh.load c)))
    refine Out.bind (Out.pure ?_)
    refine Out.bind (hl fun y hh => ?_)
    have err : ∀ {f : Except Excno Cell → VM Unit}, f (.error .cellUnd) = throw .cellUnd → ∀ y, Here Γ x₀ R (s.setStack l) y →
        Out x₀ R (ExceptT.run (pure (.error .cellUnd) >>= f) y) (fun _ y => Next Γ x₀ R n y) := by
      intro f hf y hh
      refine Out.bind (Out.pure ?_)
      rw [hf]
      exact Out.throw hh (by decide)
    refine Out.ite (fun hc => ?_) (fun hc => ?_)
    · refine Out.bind (Out.pure ?_)
      exact Out.pushLast (K := K) hK hh (.cell c) rfl (by simp only [setStack_setStack, setStack_stack]; exact hw.1 (.inl (by simpa using hc)))
    · have hs : c.special = true := by simpa using hc
      refine Out.ite (fun _ => err rfl _ hh) (fun _ => ?_)
      split
      · refine Out.ite (fun _ => err rfl _ hh) (fun _ => ?_)
        refine Out.bind (Out.loadLibrary hh _ fun o y hh => ?_)
        cases o with
        | none => exact err rfl _ hh
        | some c' =>
          refine Out.bind (Out.pure ?_)
          exact Out.pushLast (K := K) hK hh (.cell c') rfl (by simp only [setStack_setStack, setStack_stack]; exact hw.2 hs hv c')
      · exact err rfl _ hh

/-! ## `CONDSELCHK` -/

theorem condSelChk_rule : Rule (.contExt .condSelChk) wCondSel := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  pop_next Out.pop'
  intro vy l y hw hh
  pop_next Out.pop'
  intro vx l y hw hh
  refine Out.ite (fun _ => Out.bind (Out.throw hh (e := .typeChk) (by decide))) (fun _ => Out.bind (Out.pure ?_))
  pop_next Out.popBool'
  intro p d l y hw hh
  refine Out.ite (fun hp => ?_) (fun hp => ?_)
  · exact Out.pushLast (K := K') hK' hh vx rfl (by simp only [setStack_setStack, setStack_stack]; exact hw.1 (by simpa using hp))
  · exact Out.pushLast (K := K') hK' hh vy rfl (by simp only [setStack_setStack, setStack_stack]; exact hw.2 (by simpa using hp))

/-! ## The seed of the random numbers -/

/-- The parameters of the run with the seed `v`. -/
@[irreducible] def seeded (p : Array Value) (v : Value) : Array Value := (tupleExtendSetIndex p 6 v).1

theorem seeded_get (p : Array Value) (v : Value) (i : Nat) (h : i ≠ 6) : (seeded p v)[i]! = p[i]! := by
  unfold seeded tupleExtendSetIndex
  by_cases h6 : 6 < p.size
  · rw [if_pos h6]
    simp only [Array.set!_eq_setIfInBounds, getElem!_def, Array.getElem?_setIfInBounds]
    rw [if_neg (by omega)]
  · rw [if_neg h6]
    split
    · rfl
    · simp only [Array.set!_eq_setIfInBounds, getElem!_def, Array.getElem?_setIfInBounds]
      rw [if_neg (by omega), Array.getElem?_append]
      by_cases hi : i < p.size
      · rw [if_pos hi]
      · rw [if_neg hi, Array.getElem?_eq_none (xs := p) (by omega), Array.getElem?_replicate]
        by_cases hj : i - p.size < 6 + 1 - p.size
        · rw [if_pos hj]; rfl
        · rw [if_neg hj]

/-- The parameters of the message are in the first of the globals, whatever others there are. -/
theorem inMsgValue_head (a : SVal) (l : List SVal) (i : Nat) : inMsgValue (denList (a :: l)).toArray i = inMsgValue (denList [a]).toArray i := by
  unfold inMsgValue
  simp only [denList, List.getElem!_toArray, List.getElem!_cons_zero]

theorem inMsgValue_seeded (p : Array Value) (v : Value) (i : Nat) :
    inMsgValue (denList [.any (.tuple (seeded p v))]).toArray i = inMsgValue (denList [.any (.tuple p)]).toArray i := by
  unfold inMsgValue
  simp only [denList, SVal.den, List.getElem!_toArray, List.getElem!_cons_zero, seeded_get p v 17 (by decide)]

/-- The seed after a random number. -/
@[irreducible] def nextSeed (p : Array Value) : Value := match (p[6]? : Option Value) with
  | some (.int (.num seed)) => .int (.num (Int.ofNat (bytesToNatBE ((sha512Digest (natToBytesBEFixed seed.toNat 32)).extract 0 32))))
  | _ => .null

/-- The globals with another seed. -/
def seedK (l : List SVal) (f : Array Value → List SVal → Prop) : Prop := match l with
  | [] => False
  | v :: l => match v with
    | .any w => match w with
      | .tuple p => f p l
      | _ => False
    | _ => False

theorem seedK_eq {l : List SVal} {f : Array Value → List SVal → Prop} (h : seedK l f) : ∃ p l', l = .any (.tuple p) :: l' ∧ f p l' := by
  unfold seedK at h
  split at h
  · exact h.elim
  · split at h
    · split at h
      · exact ⟨_, _, rfl, h⟩
      · exact h.elim
    · exact h.elim

section
variable {Γ : Ctx} {x₀ : VmState} {R : Array BitString} {s : SState} {x : VmState}

theorem Here.c7 (h : Here Γ x₀ R s x) {p : Array Value} {l : List SVal} (e : s.c7 = .any (.tuple p) :: l) :
    x.regs.c7 = (Value.tuple p :: denList l).toArray := by
  have h2 := h.den.regs
  rw [h2]
  unfold SState.regs
  rw [e]
  rfl

theorem setSeed (p : Array Value) (l : List SVal) (v : Value) :
    (Value.tuple p :: denList l).toArray.set! 0 (.tuple (tupleExtendSetIndex p 6 v).1) = (denList (.any (.tuple (seeded p v)) :: l)).toArray := by
  unfold seeded; simp [denList, SVal.den]

theorem Out.consumeGas (h : Here Γ x₀ R s x) (a : Int) {Q : Unit → VmState → Prop} (k : ∀ y, Here Γ x₀ R s y → Q () y) :
    Out x₀ R (ExceptT.run (VM.consumeGas a) x) Q := by
  unfold VM.consumeGas
  refine Out.bind (Out.gas h _ fun y hh => ?_)
  rw [run_get_bind]
  exact Out.ite (fun _ => hh.err' (e := .outOfGas) (by decide)) (fun _ => Out.pure (k y hh))

/-- `VM.generateRandu256`: some number, and the next seed. -/
theorem Out.randu (h : Here Γ x₀ R s x) {p : Array Value} {l : List SVal} (e : s.c7 = .any (.tuple p) :: l) {Q : Int → VmState → Prop}
    (k : ∀ (n : Nat) y, Here Γ x₀ R (s.setC7 (.any (.tuple (seeded p (nextSeed p))) :: l)) y → Q (Int.ofNat n) y) :
    Out x₀ R (ExceptT.run VM.generateRandu256 x) Q := by
  unfold VM.generateRandu256
  rw [run_get_bind]
  have h7 := h.c7 e
  have h0 : x.regs.c7[0]? = some (.tuple p) := by rw [h7]; simp
  simp only [h0]
  refine Out.ite (fun _ => h.err' (e := .typeChk) (by decide)) (fun _ => ?_)
  split
  · exact h.err' (e := .rangeChk) (by decide)
  · rename_i seed h6
    refine Out.ite (fun _ => h.err' (e := .rangeChk) (by decide)) (fun _ => ?_)
    have hn : nextSeed p = .int (.num (Int.ofNat (bytesToNatBE ((sha512Digest (natToBytesBEFixed seed.toNat 32)).extract 0 32)))) := by
      unfold nextSeed; rw [h6]
    have hh := h.setC7 (.any (.tuple (seeded p (nextSeed p))) :: l)
    rw [← setSeed, ← h7, hn] at hh
    rw [hn] at k
    generalize tupleExtendSetIndex p 6 _ = t at hh ⊢
    obtain ⟨t, tpay⟩ := t
    refine Out.bind (Out.pure ?_)
    rw [VM.run_bind, VM.run_set, VM.bindRes_ok]
    refine Out.ite (fun _ => ?_) (fun _ => ?_)
    · refine Out.bind (Out.consumeGas hh _ fun y hh => ?_)
      refine Out.bind (Out.consumeGas hh _ fun y hh => ?_)
      exact Out.pure (k _ y hh)
    · refine Out.bind (Out.pure ?_)
      refine Out.bind (Out.consumeGas hh _ fun y hh => ?_)
      exact Out.pure (k _ y hh)
  · exact h.err' (e := .rangeChk) (by decide)
  · exact h.err' (e := .typeChk) (by decide)

end

/-- `RANDU256`. -/
def wRandu : Wp := fun _ K _ s => seedK s.c7 fun p l => ∀ n : Nat,
  K ((s.setC7 (.any (.tuple (seeded p (nextSeed p))) :: l)).setStack (.int (Int.ofNat n) :: s.stack))
theorem randu_rule : Rule (.tonEnvOp .randu256) wRandu := by
  rule_start
  obtain ⟨p, l, e, hw⟩ := seedK_eq hw
  refine Out.bind (Out.randu h e fun n y hh => ?_)
  have hw := hw n
  generalize Int.ofNat n = N at hw ⊢
  exact Out.pushNum hh N fun y hh => hh.next (hK _ (by cases s; exact hw))

/-- `RAND`. -/
def wRand : Wp := fun _ K _ s => popFinK s.stack fun _ l => seedK s.c7 fun p g => ∀ n : Int,
  K ((s.setC7 (.any (.tuple (seeded p (nextSeed p))) :: g)).setStack (.int n :: l))
theorem rand_rule : Rule (.tonEnvOp .rand) wRand := by
  rule_start
  pop_next Out.popFin'
  intro m l y hw hh
  obtain ⟨p, g, e, hw⟩ := seedK_eq hw
  refine Out.bind (Out.randu hh (p := p) (l := g) (by cases s; exact e) fun n y hh => ?_)
  exact Out.pushNum hh _ fun y hh => hh.next (hK _ (by cases s; exact hw _))

/-- `SETRAND`, `ADDRAND`. -/
def wSetRand (mix : Bool) : Wp := fun _ K _ s => popFinK s.stack fun m l => seedK s.c7 fun p g => match mix with
  | true => ∀ n : Int, K ((s.setStack l).setC7 (.any (.tuple (seeded p (.int (.num n)))) :: g))
  | false => K ((s.setStack l).setC7 (.any (.tuple (seeded p (.int (.num m)))) :: g))
theorem setRand_rule (mix : Bool) : Rule (.tonEnvOp (.setRand mix)) (wSetRand mix) := by
  intro Γ N K K' hΓ hK hK' s x₀ R x h hc hH hw
  vm_open
  pop_next Out.popFin'
  intro m l y hw hh
  obtain ⟨p, g, e, hw⟩ := seedK_eq hw
  have e : (s.setStack l).c7 = .any (.tuple p) :: g := by cases s; exact e
  refine Out.ite (fun _ => Out.bind (Out.throw hh (e := .rangeChk) (by decide))) (fun _ => Out.bind (Out.pure ?_))
  rw [run_get_bind]
  have h7 := hh.c7 e
  have h0 : y.regs.c7[0]? = some (.tuple p) := by rw [h7]; simp
  simp only [h0]
  refine Out.ite (fun _ => Out.bind (Out.throw hh (e := .typeChk) (by decide))) (fun _ => Out.bind (Out.pure ?_))
  -- the seed put there
  have done : ∀ n : Int, K ((s.setStack l).setC7 (.any (.tuple (seeded p (.int (.num n)))) :: g)) → ∀ r, tupleExtendSetIndex p 6 (.int (.num n)) = r →
      Out x₀ R (ExceptT.run (do
        set ({ y with regs := { y.regs with c7 := y.regs.c7.set! 0 (.tuple r.1) } } : VmState)
        if r.2 > 0 then VM.consumeGas (Int.ofNat r.2 * tupleEntryGasPrice)
        VM.consumeGas (Int.ofNat y.regs.c7.size * tupleEntryGasPrice)) y) (fun _ y => Next Γ x₀ R N y) := by
    intro n hw r hr
    have hh := hh.setC7 (.any (.tuple (seeded p (.int (.num n)))) :: g)
    rw [← setSeed, ← h7, hr] at hh
    rw [VM.run_bind, VM.run_set, VM.bindRes_ok]
    refine Out.ite (fun _ => ?_) (fun _ => ?_)
    · refine Out.bind (Out.consumeGas hh _ fun y hh => ?_)
      exact Out.consumeGas hh _ fun y hh => hh.next (hK _ hw)
    · refine Out.bind (Out.pure ?_)
      exact Out.consumeGas hh _ fun y hh => hh.next (hK _ hw)
  cases mix with
  | false => exact Out.bind (Out.pure (done m hw _ rfl))
  | true =>
    simp only [if_true]
    split
    · exact Out.bind (Out.throw hh (e := .rangeChk) (by decide))
    · refine Out.ite (fun _ => Out.bind (Out.throw hh (e := .rangeChk) (by decide))) (fun _ => ?_)
      exact Out.bind (Out.pure (Out.bind (Out.pure (done _ (hw _) _ rfl))))
    · exact Out.bind (Out.throw hh (e := .rangeChk) (by decide))
    · exact Out.bind (Out.throw hh (e := .typeChk) (by decide))

/-! ## A count or a number on the stack -/

/-- A number on the stack that is written out. -/
def litK (l : List SVal) (f : Nat → List SVal → Prop) : Prop := match l with
  | [] => False
  | v :: l => match v with
    | .int n => match n with
      | .ofNat n => f n l
      | .negSucc _ => False
    | _ => False

theorem litK_eq {l : List SVal} {f : Nat → List SVal → Prop} (h : litK l f) : ∃ n l', l = .int (Int.ofNat n) :: l' ∧ f n l' := by
  unfold litK at h
  split at h
  · exact h.elim
  · split at h
    · split at h
      · exact ⟨_, _, rfl, h⟩
      · exact h.elim
    · exact h.elim

/-- `TUPLEVAR`. -/
def wMktupleVar : Wp := fun Γ K K' s => litK s.stack fun n l => wMktuple n Γ K K' (s.setStack l)
theorem mktupleVar_rule : Rule (.tupleOp .mktupleVar) wMktupleVar := by
  intro Γ m K K' hΓ hK hK' s x₀ R x h hc hH hw
  obtain ⟨n, l, hl, hw⟩ := litK_eq hw
  have hs : x.stack = (denStack l).push (.int (.num (Int.ofNat n))) := by rw [h.den.stack, hl]; rfl
  rw [Spec.mktupleVar x (denStack l) _ hs]
  refine Out.iteRes (fun _ => h.err (e := .rangeChk) (by decide) _) (fun _ => ?_)
  refine Out.iteRes (fun _ => h.err (e := .rangeChk) (by decide) _) (fun _ => ?_)
  refine Out.iteRes (fun hn => ?_) (fun _ => h.err (e := .stkUnd) (by decide) _)
  have hn : n ≤ l.length := by rw [denStack_size] at hn; exact hn
  unfold wMktuple at hw
  rw [setStack_stack] at hw
  have hw := revK_eq (splitK_eq hw hn)
  rw [List.append_nil, setStack_setStack] at hw
  refine Here.next (Here.gas (h.setStack' (l := .tuple (l.take n).reverse :: l.drop n) ?_) _) (hK _ hw)
  rw [show (Int.ofNat n).toNat = n from rfl, denStack_drop hn, denStack, SVal.den]
  congr 2
  rw [denList_reverse, ← denStack_top hn]

/-- `UNTUPLEVAR`. -/
def wUntupleVar : Wp := fun _ K _ s => litK s.stack fun n l => match l with
  | [] => False
  | v :: l => match v with
    | .tuple t => t.length = n → revK t l fun l => K (s.setStack l)
    | .any w => match w with
      | .tuple ps => ps.size = n → K (s.setStack (anyList ps n ++ l))
      | _ => False
    | _ => False
theorem untupleVar_rule : Rule (.tupleOp .untupleVar) wUntupleVar := by
  intro Γ m K K' hΓ hK hK' s x₀ R x h hc hH hw
  obtain ⟨n, l, hl, hw⟩ := litK_eq hw
  cases l with
  | nil => exact hw.elim
  | cons v l =>
    have done : ∀ (items : Array Value) (l' : List SVal), v.den = .tuple items →
        (items.size = n → denStack l ++ items = denStack l' ∧ K (s.setStack l')) →
        Out x₀ R (ExceptT.run (execInstr (.tupleOp .untupleVar)) x) (fun _ y => Next Γ x₀ R m y) := by
      intro items l' hv hk
      have hs : x.stack = ((denStack l).push (.tuple items)).push (.int (.num (Int.ofNat n))) := by rw [h.den.stack, hl, ← hv]; rfl
      rw [Spec.untupleVar x (denStack l) items _ hs]
      refine Out.iteRes (fun _ => h.err (e := .rangeChk) (by decide) _) (fun _ => ?_)
      refine Out.iteRes (fun _ => h.err (e := .rangeChk) (by decide) _) (fun _ => ?_)
      refine Out.iteRes (fun _ => h.err (e := .typeChk) (by decide) _) (fun hn => ?_)
      obtain ⟨e1, hk⟩ := hk (Classical.byContradiction hn)
      exact Here.next (Here.gas (h.setStack' e1) _) (hK _ hk)
    simp only at hw
    split at hw
    · rename_i t
      refine done (denList t).toArray (t.reverse ++ l) (by rw [SVal.den]) fun hn => ⟨?_, revK_eq (hw (by simpa [denList_eq] using hn))⟩
      rw [denStack_append, ← denList_reverse t.reverse, List.reverse_reverse]
    · split at hw
      · rename_i ps
        refine done ps (anyList ps n ++ l) (by rw [SVal.den]) fun hn => ⟨?_, hw hn⟩
        rw [denStack_append, anyList_den ps n (by omega), ← hn]
        simp
      · exact hw.elim
    · exact hw.elim

/-- `PREPAREDICT`. -/
def wPrepareDict (k : Nat) : Wp := fun _ K _ s => K (s.setStack (.cont s.c3 :: .int (Int.ofNat (k &&& 16383)) :: s.stack))
theorem prepareDict_rule (k : Nat) : Rule (.prepareDict k) (wPrepareDict k) := by
  rule_start
  refine Out.bind (Out.small h _ fun y hh => ?_)
  rw [run_get_bind]
  refine Out.pushLast (K := K) hK hh (.cont s.c3) ?_ (by last)
  rw [hh.den.regs]; cases s; rfl

/-! ## `SETCONTCTRMANY` -/

/-- The registers `is` of `s` that are in the mask saved in `k`. -/
def saveMany (s : SState) (mask : Nat) : List Nat → SCont → Option SCont
  | [], k => some k
  | i :: is, k => match Nat.beq (mask &&& 2 ^ i) 0 with
    | true => saveMany s mask is k
    | false => match k.save (·.defAt i s) with
      | some k => saveMany s mask is k
      | none => none

def wSetContCtrMany (mask : Nat) : Wp := fun _ K _ s => match s.stack with
  | [] => False
  | v :: l => match v with
    | .cont k => match saveMany s mask [0, 1, 2, 3, 4, 5, 6, 7] k with
      | some k => K (s.setStack (.cont k :: l))
      | none => False
    | _ => False

theorem saveMany_loop {s : SState} {st : VmState} (hr : st.regs = s.regs) (mask : Nat) (n i : Nat) (h : i + n = 8) (k k' : SCont)
    (hk : saveMany s mask (List.range' i n) k = some k') : setContCtrManyLoop st mask n i k.den = .ok k'.den := by
  induction n generalizing i k with
  | zero => cases hk; rfl
  | succ n ih =>
    rw [List.range'_succ] at hk
    unfold saveMany at hk
    unfold setContCtrManyLoop setContCtrManyStep
    split at hk
    · rename_i hb
      rw [if_pos (Nat.eq_of_beq_eq_true hb)]
      exact ih (i + 1) (by omega) k hk
    · rename_i hb
      rw [if_neg (Nat.ne_of_beq_eq_false hb)]
      split at hk
      · rename_i k1 hs
        have e := save_define (v := regVal s i) (silent := decide (14 ≤ st.globalVersion)) (fun r r' h => defAt_den _ h) hs
        have hv : st.getCtr i = .ok (regVal s i) := by
          have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
          have no : (∀ r : SRegs, r.defAt i s = none) → False := by
            intro hn
            simp only [SCont.save, hn] at hs
            split at hs <;> cases hs
          unfold VmState.getCtr
          rw [hr]
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
            | rfl
            | exact (no fun r => by cases r <;> rfl).elim
        rw [hv]
        simp only [e]
        exact ih (i + 1) (by omega) k1 hk
      · cases hk

theorem setContCtrMany_rule (mask : Nat) : Rule (.contExt (.setContCtrMany mask)) (wSetContCtrMany mask) := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw
  unfold wSetContCtrMany at hw
  split at hw
  · exact hw.elim
  · rename_i v l hl
    split at hw
    · rename_i k
      split at hw
      · rename_i k' hk
        have hs : x.stack = (denStack l).push (.cont k.den) := by rw [h.den.stack, hl, denStack, SVal.den]
        rw [Spec.setContCtrMany x (denStack l) k.den mask hs]
        refine Out.iteRes (fun _ => ?_) (fun _ => h.err' (e := .rangeChk) (by decide))
        rw [saveMany_loop (st := { x with stack := denStack l }) h.den.regs mask 8 0 rfl k k' hk]
        exact Here.next (h.setStack' (l := .cont k' :: l) (by rw [denStack, SVal.den])) (hK _ hw)
      · exact hw.elim
    · exact hw.elim

/-- `SETGLOBVAR`. -/
def wSetGlobVar : Wp := fun Γ K K' s => litK s.stack fun n l => match l with
  | [] => False
  | _ => wSetGlob n Γ K K' (s.setStack l)
theorem setGlobVar_rule : Rule (.tonEnvOp .setGlobVar) wSetGlobVar := by
  intro Γ m K K' hΓ hK hK' s x₀ R x h hc hH hw
  obtain ⟨k, l', hl, hw⟩ := litK_eq hw
  have hr : x.regs.c7 = (denList s.c7).toArray := by rw [h.den.regs]; rfl
  have hc7 : (s.setStack l').c7 = s.c7 := by cases s; rfl
  cases l' with
  | nil => exact hw.elim
  | cons v l =>
    simp only at hw
    unfold wSetGlob popK at hw
    rw [hc7, setStack_stack] at hw
    simp only [setStack_setStack] at hw
    -- the state with the globals `t`
    have done : ∀ t : List SVal, (tupleExtendSetIndex (denList s.c7).toArray k v.den).1 = (denList t).toArray → K ((s.setStack l).setC7 t) →
        Out x₀ R (ExceptT.run (execInstr (.tonEnvOp .setGlobVar)) x) (fun _ y => Next Γ x₀ R m y) := by
      intro t ht hw
      rw [Spec.setGlobVar x (denStack l) v.den (Int.ofNat k) (by rw [h.den.stack, hl]; rfl), hr, show (Int.ofNat k).toNat = k from rfl, ht]
      refine Out.iteRes (fun _ => ?_) (fun _ => h.err (e := .rangeChk) (by decide) _)
      have hh := (h.setStack l).setC7 t
      split
      · exact Here.next (Here.gas hh _) (hK _ hw)
      · exact Here.next hh (hK _ hw)
    have same : (s.setStack l).setC7 s.c7 = s.setStack l := by cases s; rfl
    split at hw
    · rename_i hb
      exact done _ (setGlob_den _ _ _ (by simpa [Nat.blt_eq] using hb)) hw
    · rename_i hb
      have hk : ¬k < s.c7.length := fun h => by simp [(Nat.blt_eq).mpr h] at hb
      split at hw
      · rename_i o
        cases o with
        | none => exact done s.c7 (setGlob_null _ _ hk) (same ▸ hw.1 rfl)
        | some c => exact done _ (setGlob_some _ k (.cell c) hk (notNull_any (w := .cell c) nofun)) (hw.2 c rfl)
      · rename_i w
        by_cases hn : w = .null
        · subst hn; exact done s.c7 (setGlob_null _ _ hk) (same ▸ hw.1 rfl)
        · exact done _ (setGlob_some _ k (.any w) hk (notNull_any hn)) (hw.2 hn)
      · rename_i h1 h2
        have : v = .null := by
          cases v <;> first | rfl | exact (h1 _ rfl).elim | exact (h2 _ rfl).elim | (simp [notNull] at hb; done)
        subst this
        exact done s.c7 (setGlob_null _ _ hk) (same ▸ hw)

/-- `GETGLOBVAR`. -/
def wGetGlobVar : Wp := fun Γ K K' s => litK s.stack fun n l => wGetGlob n Γ K K' (s.setStack l)
theorem getGlobVar_rule : Rule (.tonEnvOp .getGlobVar) wGetGlobVar := by
  intro Γ m K K' hΓ hK hK' s x₀ R x h hc hH hw
  obtain ⟨k, l, hl, hw⟩ := litK_eq hw
  have hs : x.stack = (denStack l).push (.int (.num (Int.ofNat k))) := by rw [h.den.stack, hl]; rfl
  have hr : x.regs.c7 = (denList s.c7).toArray := by rw [h.den.regs]; rfl
  have hsz : (denList s.c7).toArray.size = s.c7.length := by rw [denList_eq]; simp
  have hc7 : (s.setStack l).c7 = s.c7 := by cases s; rfl
  rw [Spec.getGlobVar x (denStack l) _ hs, hr]
  refine Out.iteRes (fun _ => ?_) (fun _ => h.err (e := .rangeChk) (by decide) _)
  have hw := globK_eq hw
  rw [hc7, setStack_stack, setStack_setStack] at hw
  refine Out.iteRes (fun hk => ?_) (fun hk => ?_)
  · have hk : k < s.c7.length := by rw [hsz] at hk; exact hk
    rw [List.getElem?_eq_getElem hk] at hw
    exact Here.next (h.setStack' (l := s.c7[k] :: l) (by rw [denStack]; congr 1; exact denList_get _ _ _ (List.getElem?_eq_getElem hk))) (hK _ hw)
  · have hk : ¬k < s.c7.length := by rw [hsz] at hk; exact hk
    rw [List.getElem?_eq_none (by omega)] at hw
    exact Here.next (h.setStack' (l := .null :: l) (by rw [denStack, SVal.den])) (hK _ hw)

/-- `SETGASLIMIT`. -/
def wSetGasLimit : Wp := fun _ K _ s => popFinK s.stack fun _ l => K (s.setStack l)
theorem setGasLimit_rule : Rule (.tonEnvOp .setGasLimit) wSetGasLimit := by
  rule_start
  pop_next Out.popFin'
  intro m l y hw hh
  rw [run_get_bind]
  refine Out.ite (fun _ => Out.bind (Out.throw hh (e := .outOfGas) (by decide))) (fun _ => Out.bind (Out.pure ?_))
  rw [VM.run_set]
  exact Here.next (hh.gas _) (hK _ hw)

/-! ## `THROWARGANY` -/

def wThrowArgAny : Wp := fun _ _ K' s => popNatK s.stack 65535 fun e l => popK l fun v l => K' ((s.setStack l).raised (Int.ofNat e) v)
theorem throwArgAny_rule : Rule (.throwAny true false false) wThrowArgAny := by
  rule_start
  refine Out.bind (Out.checkUnderflow h ?_)
  refine Out.bind (Out.pure ?_)
  pop_next Out.popNat'
  intro e l y _ hw hh
  pop_next Out.pop'
  intro v l y hw hh
  rw [setStack_setStack] at hh
  exact Out.raised hh (Int.ofNat e) v (hK' _ hw)

/-! ## `CALLXVARARGS` -/

/-- A call that passes all values, of plain code without a `c0` of its own, and takes `r` results. -/
theorem _root_.TvmLean.VM.run_call_results (st : VmState) (code : Slice) (saved : Continuation) (cregs : OrdCregs) (hc0 : cregs.c0 = none) (r : Int) :
    ExceptT.run (VM.call (.ordinary code saved cregs OrdCdata.empty) (-1) r) st =
      (.ok (), { st with regs := { st.regs with c0 := st.retContArgs #[] r }, cc := .ordinary code saved cregs OrdCdata.empty }) := by
  unfold VM.call VM.callComputeStacks
  simp only [VM.run_bind, VM.run_get, VM.bindRes_ok, hc0, Option.isSome_none, Bool.false_eq_true, if_false]
  simp [VM.run_bind, VM.run_set, VM.run_get, VM.bindRes_ok, VM.run_pure, OrdCdata.empty]
  obtain ⟨stack, regs, cc, cp, gas⟩ := st
  cases cc <;> rfl

/-- As `callArgsK`, all values passed. -/
def callAllK (k : SCont) (na : Option Nat) (K : SState → Prop) (s : SState) (l : List SVal) : Prop :=
  match k with
  | .code _ _ _ => match k.hasC0? with
    | some false => K (((s.setStack l).setC0 (s.retWith [] na)).setCc k)
    | _ => False
  | _ => False

/-- A number of values on the stack, -1 for all. -/
def countK (l : List SVal) (f : Int → List SVal → Prop) : Prop := match l with
  | [] => False
  | v :: l => match v with
    | .int n => match decide (-1 ≤ n) with
      | true => f n l
      | false => False
    | _ => False

theorem countK_eq {l : List SVal} {f : Int → List SVal → Prop} (h : countK l f) : ∃ n l', l = .int n :: l' ∧ -1 ≤ n ∧ f n l' := by
  unfold countK at h
  split at h
  · exact h.elim
  · split at h
    · split at h
      · rename_i hn; exact ⟨_, _, rfl, by simpa using hn, h⟩
      · exact h.elim
    · exact h.elim

/-- `CALLXVARARGS`, the counts written out. -/
def wCallxVarArgs : Wp := fun _ K _ s => countK s.stack fun r l => countK l fun p l => match l with
  | [] => False
  | v :: l => match v with
    | .cont k => match p with
      | .ofNat p => callArgsK k p (resultsOf r) K s l
      | .negSucc _ => callAllK k (resultsOf r) K s l
    | _ => False

theorem callxVarArgs_rule : Rule .callxVarArgs wCallxVarArgs := by
  intro Γ m K K' hΓ hK hK' s x₀ R x h hc hH hw
  obtain ⟨r, l1, e1, hr, hw⟩ := countK_eq hw
  obtain ⟨p, l2, e2, hp, hw⟩ := countK_eq hw
  split at hw
  · exact hw.elim
  · rename_i v l
    split at hw
    · rename_i k
      have hs : x.stack = (((denStack l).push (.cont k.den)).push (.int (.num p))).push (.int (.num r)) := by
        rw [h.den.stack, e1, e2]; rfl
      rw [Spec.callxVarArgs x (denStack l) k.den p r hs]
      refine Out.iteRes (fun _ => h.err (e := .rangeChk) (by decide) _) (fun _ => ?_)
      refine Out.iteRes (fun _ => h.err (e := .rangeChk) (by decide) _) (fun _ => ?_)
      have hh := h.setStack l
      cases p with
      | ofNat p' => exact callArgs_sound hK hh hc r hr hw
      | negSucc n =>
        obtain rfl : n = 0 := by omega
        simp only at hw
        unfold callAllK at hw
        split at hw
        · rename_i t c ρ
          split at hw
          · rename_i hk
            have h0 : ρ.den.c0 = none := by
              have := hasC0?_den hk
              simpa [SCont.den, Continuation.hasC0] using this
            have hret := hh.retContWith (setStack_inCode hc) [] r hr
            have e3 : (s.setStack l).retWith [] (resultsOf r) = s.retWith [] (resultsOf r) := by cases s; rfl
            rw [SCont.den, show Int.negSucc 0 = -1 from rfl, VM.run_call_results _ _ _ _ h0]
            rw [show (#[] : Stack) = denStack [] from rfl, hret, e3]
            exact Here.next ((hh.setC0 (s.retWith [] (resultsOf r))).setCc (.code t c ρ)) (hK _ hw)
          · exact hw.elim
        · exact hw.elim
    · exact hw.elim

end TvmLean.Engine
