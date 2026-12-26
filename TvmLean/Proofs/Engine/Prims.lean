import TvmLean.Proofs.Engine.Wp
import TvmLean.Proofs.Exec.Spec.FlowRef
import TvmLean.Proofs.Exec.Closure
import TvmLean.Proofs.Exec.LibraryFree

/-!
# The engine: more primitives of the handlers

The stack by depth (`VM.fetch`, `VM.swap`), the registers, the jumps and calls, the exceptions an
instruction throws, cell loads.
-/

namespace TvmLean.Engine

open TvmLean Framed

/-- A read of the state. -/
theorem run_get_bind {α : Type} (f : VmState → VM α) (x : VmState) : ExceptT.run (get >>= f) x = ExceptT.run (f x) x := by
  rw [VM.run_bind, VM.run_get, VM.bindRes_ok]

/-- The handler of the instruction of the goal. -/
macro "vm_open" : tactic => `(tactic| simp only [Exec.reduceExecInstrRun, Exec.reduceInnerDispatchRun, run_get_bind])

/-! ## States that differ -/

section
variable {α β : Type} {Γ : Ctx} {x₀ : VmState} {R : Array BitString} {s : SState} {x : VmState} {Q : α → VmState → Prop}

/-- A state that differs in what a symbolic state does not say. -/
theorem Here.same (h : Here Γ x₀ R s x) {y : VmState} (e1 : y.stack = x.stack) (e2 : y.regs = x.regs) (e3 : y.cc = x.cc)
    (e4 : y.cp = x.cp) (e5 : y.globalVersion = x.globalVersion) (e6 : y.libraries = x.libraries)
    (e7 : y.maxLibraryLoads = x.maxLibraryLoads) (e8 : y.chainJumps = x.chainJumps) (e9 : y.cstate = x.cstate)
    (e10 : y.librariesRefused = x.librariesRefused) (e11 : y.librariesMissed = x.librariesMissed) : Here Γ x₀ R s y := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10, h11, h12, h13, h14⟩ := h
  exact ⟨⟨e1.trans h1, e2.trans h2, e3.trans h3, e4.trans h4, e5.trans h5, e6.trans h6, e7.trans h7, by rw [e8]; exact h8,
    by rw [e9]; exact h9⟩, ⟨e9.trans h10.1, (congrArg Regs.c2 e2).trans h10.2.1, e5.trans h10.2.2.1, e6.trans h10.2.2.2.1, e7.trans h10.2.2.2.2.1, e4.trans h10.2.2.2.2.2.1, (congrArg Regs.c1 e2).trans h10.2.2.2.2.2.2⟩, e9.trans h11, h12, e10.trans h13, fun hm => e11.trans (h14 hm)⟩

theorem Here.gas (h : Here Γ x₀ R s x) (g : GasLimits) : Here Γ x₀ R s { x with gas := g } :=
  h.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem Here.load (h : Here Γ x₀ R s x) (c : Cell) : Here Γ x₀ R s (x.registerCellLoad c) := by
  rw [VmState.registerCellLoad_eq]
  exact h.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem Here.chkSgn (h : Here Γ x₀ R s x) : Here Γ x₀ R s x.registerChkSgnCall := by
  unfold VmState.registerChkSgnCall
  split
  · exact h.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · simp only
    split <;> exact h.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- The registers and the current continuation changed. -/
theorem Here.setRegs (h : Here Γ x₀ R s x) {s' : SState} {y : VmState} (e1 : s'.stack = s.stack) (e2 : y.regs = s'.regs)
    (e3 : y.cc = s'.cc.den) (e8 : s'.ch = s.ch) (hy : y = { x with regs := y.regs, cc := y.cc }) (hc2 : y.regs.c2 = x.regs.c2)
    (hc1 : y.regs.c1 = x.regs.c1 := by rfl) : Here Γ x₀ R s' y := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10, h11, h12, h13, h14⟩ := h
  rw [hy]
  exact ⟨⟨h1.trans (by rw [e1]), e2, e3, h4, h5, h6, h7, by rw [e8]; exact h8, h9⟩, ⟨h10.1, hc2.trans h10.2.1, h10.2.2.1, h10.2.2.2.1, h10.2.2.2.2.1, h10.2.2.2.2.2.1, hc1.trans h10.2.2.2.2.2.2⟩, h11, h12, h13, h14⟩

/-! ## The stack by depth -/

/-- `VM.fetch k`: the value at depth `k`. -/
def fetchK (l : List SVal) (k : Nat) (f : SVal → Prop) : Prop :=
  match l with
  | [] => True
  | v :: l => match k with
    | 0 => f v
    | k + 1 => fetchK l k f

theorem fetchK_get {l : List SVal} {k : Nat} {f : SVal → Prop} (h : fetchK l k f) (hk : k < l.length) :
    ∃ v, l[k]? = some v ∧ f v := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    cases k with
    | zero => exact ⟨a, rfl, h⟩
    | succ k => exact ih h (by simpa using hk)

theorem Out.fetch {k : Nat} {F : SVal → Prop} (h : Here Γ x₀ R s x) (hw : fetchK s.stack k F) {Q : Value → VmState → Prop}
    (g : ∀ v, F v → Q v.den x) : Out x₀ R (ExceptT.run (VM.fetch k) x) Q := by
  rw [VM.run_fetch]
  have e := h.den.stack
  split
  · rename_i hk
    rw [e, denStack_size] at hk
    obtain ⟨v, h1, h2⟩ := fetchK_get hw hk
    have := denStack_at s.stack k v h1
    rw [e]
    show Q _ x
    rw [show (denStack s.stack)[(denStack s.stack).size - 1 - k]! = v.den from this]
    exact g v h2
  · exact h.err' (by decide)

/-- The list with the value at depth `k` replaced, built at once. -/
def setK (l : List SVal) (k : Nat) (v : SVal) (f : List SVal → Prop) : Prop :=
  match l with
  | [] => True
  | a :: l => match k with
    | 0 => f (v :: l)
    | k + 1 => setK l k v fun l' => f (a :: l')

theorem setK_set {l : List SVal} {k : Nat} {v : SVal} {f : List SVal → Prop} (h : setK l k v f) (hk : k < l.length) :
    f (l.set k v) := by
  induction l generalizing k f with
  | nil => simp at hk
  | cons a l ih =>
    cases k with
    | zero => exact h
    | succ k => exact ih (f := fun l' => f (a :: l')) h (by simpa using hk)

/-- `VM.swap i j`. -/
def swapK (l : List SVal) (i j : Nat) (f : List SVal → Prop) : Prop :=
  fetchK l i fun vi => fetchK l j fun vj => setK l i vj fun l => setK l j vi f

theorem Out.swap {i j : Nat} {F : List SVal → Prop} (h : Here Γ x₀ R s x) (hw : swapK s.stack i j F) {Q : Unit → VmState → Prop}
    (g : ∀ l, F l → Here Γ x₀ R (s.setStack l) { x with stack := denStack l } → Q () { x with stack := denStack l }) :
    Out x₀ R (ExceptT.run (VM.swap i j) x) Q := by
  rw [VM.run_swap]
  have e := h.den.stack
  split
  · rename_i hk
    rw [e, denStack_size] at hk
    have hi : i < s.stack.length := Nat.lt_of_le_of_lt (Nat.le_max_left i j) hk
    have hj : j < s.stack.length := Nat.lt_of_le_of_lt (Nat.le_max_right i j) hk
    obtain ⟨vi, h1, h2⟩ := fetchK_get hw hi
    obtain ⟨vj, h3, h4⟩ := fetchK_get h2 hj
    have h5 := setK_set h4 hi
    have h6 := setK_set h5 (by simpa using hj)
    have e1 : ((Array.set! (Array.set! x.stack (x.stack.size - 1 - i) x.stack[x.stack.size - 1 - j]!) (x.stack.size - 1 - j)
        x.stack[x.stack.size - 1 - i]!) : Stack) = denStack ((s.stack.set i vj).set j vi) := by
      rw [e, show (denStack s.stack)[(denStack s.stack).size - 1 - i]! = vi.den from denStack_at _ i vi h1,
        show (denStack s.stack)[(denStack s.stack).size - 1 - j]! = vj.den from denStack_at _ j vj h3, denStack_set _ i vj hi]
      have h7 := denStack_set (s.stack.set i vj) j vi (by simpa using hj)
      rw [denStack_size] at h7 ⊢
      rw [List.length_set] at h7
      exact h7
    show Q () { x with stack := _ }
    rw [e1]
    exact g _ h6 (h.setStack _)
  · exact h.err' (by decide)

/-! ## Jumps, exceptions -/

def SState.setCc : SState → SCont → SState
  | ⟨l, c0, c1, c2, c3, c4, c5, c7, _, ch⟩, k => ⟨l, c0, c1, c2, c3, c4, c5, c7, k, ch⟩

def SState.setC0 : SState → SCont → SState
  | ⟨l, _, c1, c2, c3, c4, c5, c7, cc, ch⟩, k => ⟨l, k, c1, c2, c3, c4, c5, c7, cc, ch⟩

def SState.setC4 : SState → Cell → SState
  | ⟨l, c0, c1, c2, c3, _, c5, c7, cc, ch⟩, k => ⟨l, c0, c1, c2, c3, k, c5, c7, cc, ch⟩

def SState.setC5 : SState → Cell → SState
  | ⟨l, c0, c1, c2, c3, c4, _, c7, cc, ch⟩, k => ⟨l, c0, c1, c2, c3, c4, k, c7, cc, ch⟩

/-- The continuation of the code after an instruction, its `c0` saved (`VmState.retCont`). -/
def SState.ret (s : SState) : SCont :=
  match s with
  | ⟨_, c0, _, _, _, _, _, _, cc, _⟩ => match cc with
    | .code r c _ => .code r c (.mk (some c0) none none none none none none)
    | _ => .quit 0

theorem Here.setCc (h : Here Γ x₀ R s x) (k : SCont) : Here Γ x₀ R (s.setCc k) { x with cc := k.den } := by
  have h2 := h.den.regs
  cases s
  exact h.setRegs rfl h2 rfl rfl rfl rfl

theorem Here.setC0 (h : Here Γ x₀ R s x) (k : SCont) :
    Here Γ x₀ R (s.setC0 k) { x with regs := { x.regs with c0 := k.den } } := by
  have h2 := h.den.regs
  have h3 := h.den.cc
  cases s
  exact h.setRegs rfl (by simp only [h2]; rfl) h3 rfl rfl rfl

theorem Here.setC4 (h : Here Γ x₀ R s x) (c : Cell) : Here Γ x₀ R (s.setC4 c) { x with regs := { x.regs with c4 := c } } := by
  have h2 := h.den.regs
  have h3 := h.den.cc
  cases s
  exact h.setRegs rfl (by simp only [h2]; rfl) h3 rfl rfl rfl

theorem Here.setC5 (h : Here Γ x₀ R s x) (c : Cell) : Here Γ x₀ R (s.setC5 c) { x with regs := { x.regs with c5 := c } } := by
  have h2 := h.den.regs
  have h3 := h.den.cc
  cases s
  exact h.setRegs rfl (by simp only [h2]; rfl) h3 rfl rfl rfl

def SState.setC3 : SState → SCont → SState
  | ⟨l, c0, c1, c2, _, c4, c5, c7, cc, ch⟩, k => ⟨l, c0, c1, c2, k, c4, c5, c7, cc, ch⟩

theorem Here.setC3 (h : Here Γ x₀ R s x) (k : SCont) : Here Γ x₀ R (s.setC3 k) { x with regs := { x.regs with c3 := k.den } } := by
  have h2 := h.den.regs
  have h3 := h.den.cc
  cases s
  exact h.setRegs rfl (by simp only [h2]; rfl) h3 rfl rfl rfl

theorem Here.retCont (h : Here Γ x₀ R s x) (hc : s.InCode) : x.retCont = s.ret.den := by
  have h2 := h.den.regs
  have h3 := h.den.cc
  obtain ⟨r, c, hc⟩ := hc
  unfold VmState.retCont
  rw [h3, h2]
  obtain ⟨_, c0, _, _, _, _, _, _, cc, _⟩ := s
  subst hc
  rfl

theorem Here.after (h : Here Γ x₀ R s x) : After Γ x₀ R s x := ⟨h.den, h.com, h.mll₀, h.refused, h.missed⟩

/-- What `P` says of the instruction's outcome at a good state. -/
theorem Here.next {n : Nat} (h : Here Γ x₀ R s x) (hl : Later Γ n s) : Next Γ x₀ R n x := ⟨s, h.after, hl⟩

/-- An ordinary cell loaded (`VM.loadCellSlice`). -/
theorem Out.loadCellSlice (h : Here Γ x₀ R s x) {c : Cell} (hc : c.special = false) {Q : Slice → VmState → Prop}
    (k : Here Γ x₀ R s (x.registerCellLoad c) → Q (Slice.ofCell c) (x.registerCellLoad c)) :
    Out x₀ R (ExceptT.run (VM.loadCellSlice c) x) Q := by
  have e : ExceptT.run (VM.loadCellSlice c) x = if (x.registerCellLoad c).gasExhaustedNow then (.error .outOfGas, x.registerCellLoad c)
      else (.ok (Slice.ofCell c), x.registerCellLoad c) := by
    vm_simp [hc]
  rw [e]
  exact Out.iteRes (fun _ => (h.load c).err' (by decide)) (fun _ => k (h.load c))

/-- From version 4 on what the libraries followed from a cell lead to does not depend on what is noted on the way, nor on the
libraries refused, if it is a cell. -/
theorem resolveAux_ok {libs : Array Cell} {gv : Nat} (hv : 4 ≤ gv) {R : Array BitString} {r : Cell} (fuel : Nat) (c : Cell)
    (l l' : Array LibraryLoadStep) (h : (libraryResolveLoadsAux libs gv R fuel c l).2 = .ok r) :
    (libraryResolveLoadsAux libs gv #[] fuel c l').2 = .ok r := by
  induction fuel generalizing c l l' with
  | zero => simp only [libraryResolveLoadsAux] at h; cases h
  | succ fuel ih =>
    unfold libraryResolveLoadsAux at h ⊢
    split at h
    · rename_i hc; rw [if_pos hc]; exact h
    rename_i hc; rw [if_neg hc]
    split at h
    · cases h
    rename_i hb; rw [if_neg hb]
    dsimp only at h ⊢
    split at h
    · cases h
    rw [if_neg (by simp)]
    rw [libraryFindLoads_free _ hv] at h ⊢
    revert h
    cases libs.toList.findSome? _ with
    | none => exact id
    | some root =>
      dsimp only
      split
      · exact id
      · exact ih _ _ _

/-- What a cell loads as does not depend on the libraries refused, if it loads. -/
theorem resolveLoads_ok {libs : Array Cell} {gv : Nat} {R : Array BitString} {c r : Cell}
    (h : (libraryResolveLoads libs gv c R).2 = .ok r) : (libraryResolveLoads libs gv c).2 = .ok r := by
  by_cases hv : 4 ≤ gv
  · rw [libraryResolveLoads_ok hv] at h ⊢
    exact resolveAux_ok hv _ _ _ _ h
  · unfold libraryResolveLoads at h ⊢
    split at h
    · cases h
    · cases h
    · rename_i ls root hr
      split at h
      · split at h
        · rename_i root' hr'
          cases h
          split
          · rename_i hf; rw [hf] at hr'; cases hr'
          · rename_i hf; rw [hf] at hr'; cases hr'
          · rename_i hf; rw [hf] at hr'; cases hr'; simp
        · cases h
      · rename_i hR
        cases h
        have : R = #[] := by
          have : decide (gv < 4) = true := by simp; omega
          rw [this, Bool.true_and] at hR
          simpa using hR
        subst this
        rw [hr]
        simp

/-- The cell `c` loads as, with these libraries: itself if it is ordinary. -/
def resolvedCell (libs : Array Cell) (gv : Nat) (c : Cell) : Cell :=
  match (libraryResolveLoads libs gv c).2 with
  | .ok r => r
  | .error _ => c

/-- What `CTOS` loads for the cell `c`: the cell itself if it is ordinary; else (a library cell) what its library holds. -/
structure Loaded (libs : Array Cell) (gv : Nat) (c c' : Cell) : Prop where
  eq : c.special = false → c' = c
  is : c' = resolvedCell libs gv c

theorem Loaded.elim {libs : Array Cell} {gv : Nat} {c : Cell} {P : Cell → Prop} (hc : c.special = false) (h : P c) : ∀ c', Loaded libs gv c c' → P c' :=
  fun _ hl => hl.eq hc ▸ h

/-- The cell loaded as a term, not a variable. -/
theorem Loaded.term {libs : Array Cell} {gv : Nat} {c : Cell} {P : Cell → Prop} (h : P (resolvedCell libs gv c)) : ∀ c', Loaded libs gv c c' → P c' :=
  fun _ hl => hl.is ▸ h

theorem loaded_self {libs : Array Cell} {gv : Nat} {c : Cell} (hc : c.special = false) : Loaded libs gv c c := by
  refine ⟨fun _ => rfl, ?_⟩
  unfold resolvedCell libraryResolveLoads libraryChainBound libraryResolveLoadsAux
  simp [hc]

theorem loadCellSlice_ofCell {c : Cell} {st y : VmState} {sl : Slice} (h : ExceptT.run (VM.loadCellSlice c) st = (.ok sl, y)) :
    ∃ c', sl = Slice.ofCell c' ∧ c' = resolvedCell st.libraries st.globalVersion c := by
  simp only [VM.loadCellSlice, VM.registerCellLoad, VM.run_bind, VM.run_get, VM.bindRes_ok, VM.run_set] at h
  obtain ⟨hF, _⟩ := LoadFrame.registerCellLoads st (.cell c :: (st.libraryLoads c).toList)
  generalize st.registerCellLoads (.cell c :: (st.libraryLoads c).toList) = R at h hF
  obtain ⟨st', ex⟩ := R
  unfold LoadFrame at hF
  have h1 : st'.libraries = st.libraries := by have := congrArg VmState.libraries hF; exact this
  have h2 : st'.globalVersion = st.globalVersion := by have := congrArg VmState.globalVersion hF; exact this
  cases ex with
  | true =>
    simp only [if_true, VM.run_throw, VM.bindRes_error] at h
    cases h
  | false =>
    simp only [Bool.false_eq_true, if_false, VM.run_pure, VM.bindRes_ok, VM.run_bind, VM.run_get] at h
    split at h
    · rename_i r hr
      simp only [VM.run_pure] at h
      injection h with h _
      injection h with h
      refine ⟨r, h.symm, ?_⟩
      rw [h1, h2] at hr
      unfold resolvedCell
      rw [resolveLoads_ok hr]
    · cases h

/-- Any cell loaded (`VM.loadCellSlice`). -/
theorem Out.loadAny (h : Here Γ x₀ R s x) (c : Cell) {Q : Slice → VmState → Prop}
    (k : ∀ c' y, Loaded Γ.libs Γ.gv c c' → Here Γ x₀ R s y → Q (Slice.ofCell c') y) :
    Out x₀ R (ExceptT.run (VM.loadCellSlice c) x) Q := by
  by_cases hc : c.special = false
  · exact Out.loadCellSlice h hc fun hh => k c _ (loaded_self hc) hh
  · obtain ⟨hF, hE, hN⟩ := loadCellSlice_frame c x
    generalize hr : ExceptT.run (VM.loadCellSlice c) x = r at hF hE hN
    obtain ⟨r, y⟩ := r
    simp only at hF hE hN
    have hh : Here Γ x₀ R s y := by
      obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10, h11, h12, h13, h14⟩ := h
      have hm : Γ.mll = none → y.librariesMissed = #[] := fun hn => by rw [hN (h7.trans hn)]; exact h14 hn
      unfold LoadFrame at hF
      rw [hF]
      exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10, h11, h12, h13, hm⟩
    cases r with
    | error e => exact hh.err' (hE e rfl)
    | ok sl =>
      obtain ⟨c', rfl, hc'⟩ := loadCellSlice_ofCell hr
      exact k c' y ⟨fun h => absurd h hc, by rw [hc', h.den.libs, h.den.gv]⟩ hh

/-- The first `n` values; stuck if there are fewer (then the jump raises an exception). -/
def firstK (n : Nat) (l : List SVal) (f : List SVal → Prop) : Prop :=
  match n with
  | 0 => f []
  | n + 1 => match l with
    | [] => False
    | v :: l => firstK n l fun a => f (v :: a)

theorem firstK_spec {n : Nat} {l : List SVal} {f : List SVal → Prop} (h : firstK n l f) : n ≤ l.length ∧ f (l.take n) := by
  induction n generalizing l f with
  | zero => exact ⟨Nat.zero_le _, h⟩
  | succ n ih => cases l with
    | nil => exact h.elim
    | cons v l => obtain ⟨h, h'⟩ := ih h; exact ⟨Nat.succ_le_succ h, h'⟩

/-- The values of the stack that stay when a continuation is entered that takes `na` of them. -/
def keepK (na : Option Nat) (l : List SVal) (f : List SVal → Prop) : Prop :=
  match na with
  | none => f l
  | some n => firstK n l f

/-- The top `n` values, taken from the bottom of the rest. -/
theorem denStack_first {l : List SVal} {n : Nat} (h : n ≤ l.length) :
    (denStack l).extract ((denStack l).size - n) (denStack l).size = denStack (l.take n) := by
  have e : denStack l = denStack (l.drop n) ++ denStack (l.take n) := by rw [← denStack_append, List.take_append_drop]
  have h1 : (denStack (l.take n)).size = n := by rw [denStack_size, List.length_take]; omega
  have h2 : (denStack l).size - n = (denStack (l.drop n)).size := by rw [denStack_size, denStack_size, List.length_drop]
  rw [h2, e, Array.extract_append]
  simp

/-- A jump (`VM.jump`). -/
def jumpK (k : SCont) (K : SState → Prop) (s : SState) : Prop :=
  match k with
  | .any _ => False
  | .clo t c r l na => match s with
    | ⟨l', c0, c1, c2, c3, c4, c5, c7, _, ch⟩ => keepK na l' fun l' => K ⟨l' ++ l, c0, c1, c2, c3, c4, c5, c7, .code t c r, ch⟩
  | k => K (s.setCc k)

theorem Out.jump {n : Nat} {K : SState → Prop} (hK : ∀ s, K s → Later Γ n s) (h : Here Γ x₀ R s x) {k : SCont}
    (hw : jumpK k K s) : Out x₀ R (ExceptT.run (VM.jump k.den) x) (fun _ y => Next Γ x₀ R n y) := by
  have hh := h.setCc k
  cases k with
  | any k => exact hw.elim
  | code r c ρ => rw [SCont.den, VM.run_jump_ordinary]; exact hh.next (hK _ hw)
  | quit n => rw [SCont.den, VM.run_jump_quit]; exact hh.next (hK _ hw)
  | excQuit => rw [SCont.den, VM.run_jump_excQuit]; exact hh.next (hK _ hw)
  | clo t c ρ l na =>
    obtain ⟨l', c0, c1, c2, c3, c4, c5, c7, cc, ch⟩ := s
    have hx : x.stack = denStack l' := h.den.stack
    have key : ∀ (l1 : List SVal) (g : GasLimits), K ⟨l1 ++ l, c0, c1, c2, c3, c4, c5, c7, .code t c ρ, ch⟩ →
        Next Γ x₀ R n { x with stack := denStack l ++ denStack l1, gas := g, cc := (SCont.code t c ρ).den } := by
      intro l1 g hw
      rw [← denStack_append]
      exact (((h.setStack (l1 ++ l)).setCc (.code t c ρ)).gas g).next (hK _ hw)
    have key0 : ∀ (l1 : List SVal) (g : GasLimits), denStack l = #[] → K ⟨l1 ++ l, c0, c1, c2, c3, c4, c5, c7, .code t c ρ, ch⟩ →
        Next Γ x₀ R n { x with stack := denStack l1, gas := g, cc := (SCont.code t c ρ).den } := by
      intro l1 g he hw
      have := key l1 g hw
      rwa [he, Array.empty_append] at this
    cases na with
    | none =>
      rw [SCont.den, VM.run_jump_ordinary_cdata, if_neg (by simp), ← denStack_toArray, VmState.closureStack_mk]
      simp only [show ¬ (0 : Int) ≤ -1 by decide, false_and, if_false]
      split
      · rename_i he
        have := key0 l' x.gas (by simpa using he) hw
        rw [← hx] at this
        exact this
      · rw [hx]; exact key l' _ hw
    | some k =>
      obtain ⟨hk, hw⟩ := firstK_spec hw
      have h1 : (if 0 ≤ Int.ofNat k ∧ (Int.ofNat k).toNat < x.stack.size then x.stack.extract (x.stack.size - (Int.ofNat k).toNat) x.stack.size
          else x.stack) = denStack (l'.take k) := by
        rw [hx, show (Int.ofNat k).toNat = k from rfl]
        split
        · exact denStack_first hk
        · rename_i hc
          have : ¬k < l'.length := fun h => hc ⟨Int.natCast_nonneg _, by rw [denStack_size]; exact h⟩
          rw [List.take_of_length_le (by omega)]
      rw [SCont.den, VM.run_jump_ordinary_cdata, if_neg (by rw [hx, denStack_size]; simp; omega), ← denStack_toArray, VmState.closureStack_mk]
      simp only [h1]
      split
      · rename_i he
        have he : denStack l = #[] := by simpa using he
        split
        · exact key0 _ _ he hw
        · rename_i hc
          have := key0 (l'.take k) x.gas he hw
          rw [← h1, if_neg hc] at this
          exact this
      · exact key _ _ hw
  | _ =>
    simp only [SCont.den, VM.run_jump_whileCond, VM.run_jump_whileBody, VM.run_jump_untilBody, VM.run_jump_repeatBody,
      VM.run_jump_againBody, VM.run_jump_envelope]
    exact hh.next (hK _ hw)

/-- A jump to a continuation written out raises no exception: what it leads to does not look at what it started from. -/
theorem Out.jump_ok {n : Nat} {K : SState → Prop} {k : SCont} {s' : SState} {y x₁ : VmState} (hw : jumpK k K s')
    (hst : y.stack = denStack s'.stack) (h : Out x₁ R (ExceptT.run (VM.jump k.den) y) (fun _ y => Next Γ x₁ R n y)) (hc : x₁.cstate = x₀.cstate := by rfl)
    (hm : x₁.maxLibraryLoads = x₀.maxLibraryLoads := by rfl) :
    Out x₀ R (ExceptT.run (VM.jump k.den) y) (fun _ y => Next Γ x₀ R n y) := by
  have ok : ∃ z, ExceptT.run (VM.jump k.den) y = (.ok (), z) := by
    cases k with
    | any k => exact hw.elim
    | code r c ρ => rw [SCont.den, VM.run_jump_ordinary]; exact ⟨_, rfl⟩
    | quit n => rw [SCont.den, VM.run_jump_quit]; exact ⟨_, rfl⟩
    | excQuit => rw [SCont.den, VM.run_jump_excQuit]; exact ⟨_, rfl⟩
    | clo t c ρ l na => cases na with
      | none =>
        rw [SCont.den, VM.run_jump_ordinary_cdata, if_neg (by simp)]
        exact ⟨_, rfl⟩
      | some k =>
        obtain ⟨l', c0, c1, c2, c3, c4, c5, c7, cc, ch⟩ := s'
        obtain ⟨hk, -⟩ := firstK_spec hw
        rw [SCont.den, VM.run_jump_ordinary_cdata, if_neg (by rw [hst, denStack_size]; simp; omega)]
        exact ⟨_, rfl⟩
    | _ =>
      simp only [SCont.den, VM.run_jump_whileCond, VM.run_jump_whileBody, VM.run_jump_untilBody, VM.run_jump_repeatBody,
        VM.run_jump_againBody, VM.run_jump_envelope]
      exact ⟨_, rfl⟩
  obtain ⟨z, hz⟩ := ok
  rw [hz] at h ⊢
  obtain ⟨s, hs, hl⟩ := h
  exact ⟨s, ⟨hs.den, hs.com.trans hc, hm.symm.trans hs.mll₀, hs.refused, hs.missed⟩, hl⟩

/-- Whether a continuation has a saved `c0`, if this is known (of code: only it is called). -/
def SCont.hasC0? (k : SCont) : Option Bool :=
  match k with
  | .code _ _ r => match r with
    | .none => some false
    | .mk c0 _ _ _ _ _ _ => match c0 with
      | some _ => some true
      | none => some false
  | _ => none

theorem hasC0?_den {k : SCont} {b : Bool} (h : k.hasC0? = some b) : k.den.hasC0 = b := by
  cases k with
  | code r c ρ =>
    cases ρ with
    | none =>
      cases h
      simp [SCont.den, Continuation.hasC0, SRegs.den, OrdCregs.empty]
    | mk c0 => cases c0 with
      | none => cases h; simp [SCont.den, Continuation.hasC0, SRegs.den, denOpt]
      | some => cases h; simp [SCont.den, Continuation.hasC0, SRegs.den, denOpt]
  | _ => cases h

/-- A call (`VM.call`): a jump if the continuation has its own `c0`. -/
def callK (k : SCont) (K : SState → Prop) (s : SState) : Prop :=
  match k.hasC0? with
  | none => False
  | some true => K (s.setCc k)
  | some false => K ((s.setC0 s.ret).setCc k)

theorem Out.call {n : Nat} {K : SState → Prop} (hK : ∀ s, K s → Later Γ n s) (h : Here Γ x₀ R s x) (hc : s.InCode)
    {k : SCont} (hw : callK k K s) : Out x₀ R (ExceptT.run (VM.call k.den) x) (fun _ y => Next Γ x₀ R n y) := by
  have hr := h.retCont hc
  have hcall : k.hasC0? = some false → ExceptT.run (VM.call k.den) x =
      (.ok (), { x with regs := { x.regs with c0 := s.ret.den }, cc := k.den }) → 
      Out x₀ R (ExceptT.run (VM.call k.den) x) (fun _ y => Next Γ x₀ R n y) := by
    intro hk e
    refine Out.ok e ?_
    unfold callK at hw
    rw [hk] at hw
    exact ((h.setC0 s.ret).setCc k).next (hK _ hw)
  cases k with
  | any k => exact hw.elim
  | code r c ρ =>
    cases ρ with
    | none =>
      refine hcall rfl ?_
      rw [← hr]
      exact VM.run_call_plain x r (.quit 0)
    | mk c0 c1 c2 c3 c4 c5 c7 =>
      cases c0 with
      | none =>
        refine hcall rfl ?_
        rw [← hr]
        rw [SCont.den, VM.run_call_ordinary_noC0 _ _ _ _ _ rfl, if_neg (by simp [OrdCdata.empty])]
        simp [VmState.callClosure, VmState.callSaved, VmState.retContWith, VmState.retCont, OrdCdata.empty]
        rfl
      | some k0 =>
        refine Out.ok (a := ()) (y := { x with cc := (SCont.code r c (.mk (some k0) c1 c2 c3 c4 c5 c7)).den }) ?_ ((h.setCc _).next (hK _ hw))
        rw [SCont.den, VM.run_call_ordinary_cdata, if_pos (show (SRegs.mk (some k0) c1 c2 c3 c4 c5 c7).den.c0.isSome = true from rfl),
          VM.run_jump_ordinary]
  | _ => exact hw.elim

/-- The handler `excQuit` ends the run without a commit on an exception of code at least 2. -/
theorem later_excQuit {n : Nat} {e : Int} (he : 2 ≤ e) (hc : s.cc = .excQuit) (hs : s.stack = [.int e, .int 0]) :
    Later Γ n s := by
  refine ⟨fun m _ x hd h1 h2 => ?_⟩
  refine hd.com _ ?_
  have := kept_excQuit (cs := x.cstate) (st := x) (e := e) (hd.cc.trans (by rw [hc]; rfl)) (hd.stack.trans (by rw [hs]; rfl)) he rfl h1 h2 m
  rw [VmState.runCont_continue] at this
  exact this.1

/-- As `later_excQuit` with any argument, for a number the code gives. -/
theorem later_excArg {n : Nat} {e : Int} {l : List SVal} (he : 2 ≤ e ∧ e ≤ 65535) (hc : s.cc = .excQuit) (hs : s.stack = .int e :: l)
    (hch : s.ch < freeNestedContJump) : Later Γ n s := by
  refine ⟨fun m _ x hd h1 h2 => ?_⟩
  refine runWith_excQuit (cs := x.cstate) (e := e) (s := denStack l) (hd.cc.trans (by rw [hc]; rfl)) (hd.stack.trans (by rw [hs]; rfl))
    ⟨by omega, he.2⟩ (Nat.lt_of_le_of_lt hd.chain hch) rfl h1 h2 (.all hd.com rfl) ?_
  have : ¬((~~~ e) = -1 ∨ (~~~ e) = -2) := by rw [VM.int_complement]; omega
  unfold VmState.haltResult
  rw [if_neg this]
  exact hd.com _ rfl

/-- The state after the exception `e` with the argument `v` is thrown to the handler. -/
def SState.raised : SState → Int → SVal → SState
  | ⟨_, c0, c1, c2, c3, c4, c5, c7, _, ch⟩, e, v => ⟨[.int e, v], c0, c1, c2, c3, c4, c5, c7, c2, ch⟩

@[reducible] def SState.thrown (s : SState) (e : Int) : SState := s.raised e (.int 0)

/-- **An exception thrown by an instruction** is fine: that is what is known of the handler. -/
theorem later_raised {n : Nat} (hH : s.Handled Γ n) {e : Int} {v : SVal} (he : 2 ≤ e) (hv : v = .int 0 ∨ e ≤ 65535) : Later Γ n (s.raised e v) := by
  obtain ⟨l, c0, c1, c2, c3, c4, c5, c7, cc, ch⟩ := s
  obtain ⟨hH, hch⟩ := hH
  simp only at hH hch
  subst hch
  have code : ∀ (t : Slice) (c : Code t) (r : SRegs) (l : List SVal) (h : SCont), h.den = c2.den →
      (∀ (e : Int) (v : Value) (k0 k3 : Continuation) (c4 c5 : Cell) (c7 : List Value), Later Γ n (handlerState t c r l h c1 e v k0 k3 c4 c5 c7)) →
      Later Γ n ⟨[.int e, v] ++ l, c0, c1, c2, c3, c4, c5, c7, .code t c r, 0⟩ := by
    intro t c r l h hd hk
    refine Later.of_den (s' := handlerState t c r l h c1 e v.den c0.den c3.den c4 c5 (denList c7)) ?_ ?_ rfl (Nat.le_refl 0)
      (hk e v.den c0.den c3.den c4 c5 (denList c7))
    · rfl
    · unfold handlerState SState.regs
      simp only [denList_any, hd, SCont.den]
  unfold Handler HandlerK at hH
  split at hH
  · rcases hv with rfl | hv
    · exact later_excQuit he rfl rfl
    · exact later_excArg ⟨he, hv⟩ rfl rfl (show 0 < freeNestedContJump by decide)
  · rename_i t c r
    exact code t c r [] _ rfl hH
  · rename_i t c r l na
    cases na with
    | none => exact later_clo (code t c r l _ rfl hH)
    | some => exact hH.elim
  · exact hH.elim

theorem Here.raised (h : Here Γ x₀ R s x) (e : Int) (v : SVal) :
    Here Γ x₀ R (s.raised e v) ((x.throwExceptionArg e v.den).consumeGas exceptionGasPrice) := by
  have h2 : x.regs.c2 = s.c2.den := by rw [h.den.regs]; rfl
  have := ((h.setStack [.int e, v]).setCc s.c2).gas (x.gas.consume exceptionGasPrice)
  rw [VM.throwExceptionArg_eq, h2]
  cases s
  exact this

theorem Out.raised {n : Nat} (h : Here Γ x₀ R s x) (e : Int) (v : SVal) (hl : Later Γ n (s.raised e v)) :
    Out x₀ R (ExceptT.run (VM.throwToHandler fun st => st.throwExceptionArg e v.den) x) (fun _ y => Next Γ x₀ R n y) := by
  have hh := h.raised e v
  rw [VM.run_throwToHandler]
  split
  · exact hh.err' (e := .outOfGas) (by decide)
  · split
    · exact hh.err' (e := .stkUnd) (by decide)
    · exact hh.next hl

/-- An exception thrown by an instruction (`VM.throwToHandler`): from 2 on the handler is known to be fine; 0 and 1 are a normal exit, if the
handler is the first. -/
def throwK (e : Int) (K : SState → Prop) (s : SState) : Prop :=
  match decide (2 ≤ e) with
  | true => True
  | false => K (s.thrown e)

theorem Out.throwToHandler {n : Nat} {K : SState → Prop} (hK : ∀ s, K s → Later Γ n s) (hH : s.Handled Γ n) (h : Here Γ x₀ R s x) {e : Int}
    (hw : throwK e K s) :
    Out x₀ R (ExceptT.run (VM.throwToHandler fun st => st.throwException e) x) (fun _ y => Next Γ x₀ R n y) := by
  refine Out.raised h e (.int 0) ?_
  unfold throwK at hw
  split at hw
  · rename_i he; exact later_raised hH (by simpa using he) (Or.inl rfl)
  · exact hK _ hw

end

end TvmLean.Engine
