import TvmLean.Proofs.Exec.FineStep
import TvmLean.Proofs.Exec.Spec.Dispatch

/-!
# The engine: symbolic states

A symbolic execution by proof by reflection (TvmLean/Proofs/Engine/Wp.lean): a function over the states
defined here computes the proposition left to prove of a run of the VM, one theorem says that it implies
the property of the run, and the kernel evaluates the function.

The embedding is deep where the executor looks, shallow where it does not: the shape of a state (the
stack, the registers, the continuations, the code as a tree of decoded instructions) is made of the
constructors below, what the contract computes with (integers, cells, bits) are terms of Lean as they
are, which the kernel carries along without looking at them. `den` gives what a symbolic object stands for.
-/

namespace TvmLean.Engine

open TvmLean

/-! ## The code -/

/-- The slice of code `s` starts with the instruction `i`, which needs the global version `v`; `r` is the
code after it. -/
structure Dec (s : Slice) (i : Instr) (v : Nat) (r : Slice) : Prop where
  bits : s.bitsRemaining ≠ 0
  ver : cp0RequiredVersion s.opcode24 = v
  dec : ∃ n, decodeCp0WithBits s = .ok (i, n, r)

/-- The end of a cell of the code that goes on in its reference `c` (an implicit `JMPREF`). -/
structure JmpRef (s : Slice) (c : Cell) : Prop where
  bits : s.bitsRemaining = 0
  refs : s.refsRemaining ≠ 0
  pos : s.refPos < s.cell.refs.size
  cell : s.cell.refs[s.refPos]! = c
  ord : c.special = false

/-- The instructions that carry a piece of code which the run may enter. -/
inductive SubKind | pushCont | pushRefCont | ifref | ifnotref | ifjmpref | ifnotjmpref | callref | jmpref | ifrefElse | ifelseRef

/-- What the slice `t` of the code is to the instruction `i` of the kind `k`. -/
def SubKind.Is (k : SubKind) (i : Instr) (t : Slice) : Prop :=
  match k with
  | .pushCont => i = .pushCont t
  | .pushRefCont => ∃ c : Cell, c.special = false ∧ i = .pushRefCont c ∧ t = Slice.ofCell c
  | .ifref => (t.cell.special = false ∧ t = Slice.ofCell t.cell) ∧ i = .ifref t
  | .ifnotref => (t.cell.special = false ∧ t = Slice.ofCell t.cell) ∧ i = .ifnotref t
  | .ifjmpref => (t.cell.special = false ∧ t = Slice.ofCell t.cell) ∧ i = .ifjmpref t
  | .ifnotjmpref => (t.cell.special = false ∧ t = Slice.ofCell t.cell) ∧ i = .ifnotjmpref t
  | .jmpref => (t.cell.special = false ∧ t = Slice.ofCell t.cell) ∧ i = .jmpRef t
  | .ifrefElse => (t.cell.special = false ∧ t = Slice.ofCell t.cell) ∧ i = .ifrefElse t
  | .ifelseRef => (t.cell.special = false ∧ t = Slice.ofCell t.cell) ∧ i = .ifelseRef t
  | .callref => (t.cell.special = false ∧ t = Slice.ofCell t.cell) ∧ i = .callRef t

/-- The jump `i` (`DICTIGETJMP`, `DICTIGETJMPZ`, ...) through the dictionary `root` of keys of `n` bits finds the code `t`
at `idx`. -/
def Found (i : Instr) (idx : Int) (root : Cell) (n : Nat) (t : Slice) : Prop :=
  ∃ (u z : Bool) (key : BitString) (loads : List Cell), i = .dictGetExec u false z ∧ n ≤ 1023 ∧
    dictKeyBits? idx n u = some key ∧ dictLookupLoads root key = .ok (some t, loads)

/-- The jump `i` through the dictionary `root` of keys of `n` bits finds nothing at `idx`; `z`: it pushes the key back. -/
def Missing (i : Instr) (idx : Int) (root : Cell) (n : Nat) (z : Bool) : Prop :=
  ∃ (u : Bool) (key : BitString) (loads : List Cell), i = .dictGetExec u false z ∧ n ≤ 1023 ∧
    dictKeyBits? idx n u = some key ∧ dictLookupLoads root key = .ok (none, loads)

/-- Code decoded: the tree of its instructions, each with the proof that it is what the bits say
(which the kernel never looks at when it evaluates the executor). -/
inductive Code : Slice → Type
  /-- Not decoded: the executor stops there. -/
  | unk (s : Slice) : Code s
  /-- The end of the code: an implicit `RET`. -/
  | ret (s : Slice) (h : s.bitsRemaining = 0 ∧ s.refsRemaining = 0) : Code s
  | jmpref (s : Slice) (c : Cell) (h : JmpRef s c) (next : Code (Slice.ofCell c)) : Code s
  | op (s r : Slice) (i : Instr) (v : Nat) (h : Dec s i v r) (next : Code r) : Code s
  /-- An instruction with the code `t` in it (`PUSHCONT`, `IFREF`, ...). -/
  | sub (s r t : Slice) (i : Instr) (k : SubKind) (v : Nat) (h : Dec s i v r) (hk : k.Is i t) (body : Code t)
    (next : Code r) : Code s
  /-- `IFREFELSEREF`. -/
  | sub2 (s r t f : Slice) (v : Nat) (h : Dec s (.ifrefElseRef t f) v r) (ht : t.cell.special = false ∧ t = Slice.ofCell t.cell)
    (hf : f.cell.special = false ∧ f = Slice.ofCell f.cell) (body : Code t) (other : Code f) (next : Code r) : Code s
  /-- `COMMIT`. -/
  | commit (s r : Slice) (v : Nat) (h : Dec s (.tonEnvOp .commit) v r) (next : Code r) : Code s
  /-- A jump through the dictionary of the methods, for one key. -/
  | tab (s r t : Slice) (i : Instr) (v : Nat) (h : Dec s i v r) (idx : Int) (root : Cell) (n : Nat) (hf : Found i idx root n t)
    (body : Code t) : Code s
  /-- The same for a key that is not in it. -/
  | miss (s r : Slice) (i : Instr) (v : Nat) (h : Dec s i v r) (idx : Int) (root : Cell) (n : Nat) (z : Bool)
    (hf : Missing i idx root n z) (next : Code r) : Code s

/-! ## Values, continuations -/

mutual

/-- A value of the stack. -/
inductive SVal
  | int (n : Int)
  | nan
  | null
  | cell (c : Cell)
  /-- The slice of `c` from the bit `b + o` and the reference `r`: `o` a numeral, what a load of so many bits adds to. -/
  | slice (c : Cell) (b o r : Nat)
  | builder (b : Builder)
  | tuple (l : List SVal)
  | cont (k : SCont)
  /-- A truth value: -1 if `p`, else 0. -/
  | flag (p : Prop) (d : Decidable p)
  /-- A cell or null (a dictionary, an optional reference). -/
  | maybe (o : Option Cell)
  /-- Any value. -/
  | any (v : Value)

/-- A continuation. -/
inductive SCont
  | quit (n : Int)
  | excQuit
  /-- The code `c` with saved registers. -/
  | code (s : Slice) (c : Code s) (r : SRegs)
  | whileCond (cond body after : SCont)
  | whileBody (cond body after : SCont)
  | untilBody (body after : SCont)
  | repeatBody (body after : SCont) (n : Nat)
  | againBody (body : SCont)
  /-- A continuation with saved registers around it. -/
  | env (k : SCont) (r : SRegs)
  /-- The code `c` with saved registers and values that come under the stack when it is entered (`SETCONTVARARGS`, the return from a
  call that passed some values only), the top first; `na`: of the stack it is entered with only so many values stay. -/
  | clo (s : Slice) (c : Code s) (r : SRegs) (l : List SVal) (na : Option Nat)
  /-- Any continuation. -/
  | any (k : Continuation)

/-- The registers saved in a continuation. -/
inductive SRegs
  | none
  | mk (c0 c1 c2 c3 : Option SCont) (c4 c5 : Option Cell) (c7 : Option (List SVal))

end

mutual

def SVal.den : SVal → Value
  | .int n => .int (.num n)
  | .nan => .int .nan
  | .null => .null
  | .cell c => .cell c
  | .slice c b o r => .slice ⟨c, b + o, r⟩
  | .builder b => .builder b
  | .tuple l => .tuple (denList l).toArray
  | .cont k => .cont k.den
  | .flag p _ => .int (.num (if p then -1 else 0))
  | .maybe o => match o with | .some c => .cell c | .none => .null
  | .any v => v

def denList : List SVal → List Value
  | [] => []
  | v :: l => v.den :: denList l

def SCont.den : SCont → Continuation
  | .quit n => .quit n
  | .excQuit => .excQuit
  | .code s _ r => .ordinary s (.quit 0) r.den OrdCdata.empty
  | .whileCond c b a => .whileCond c.den b.den a.den
  | .whileBody c b a => .whileBody c.den b.den a.den
  | .untilBody b a => .untilBody b.den a.den
  | .repeatBody b a n => .repeatBody b.den a.den n
  | .againBody b => .againBody b.den
  | .env k r => .envelope k.den r.den OrdCdata.empty
  | .clo s _ r l na => .ordinary s (.quit 0) r.den { stack := (denList l).reverse.toArray, nargs := match na with | .some n => Int.ofNat n | .none => -1 }
  | .any k => k

def SRegs.den : SRegs → OrdCregs
  | .none => OrdCregs.empty
  | .mk c0 c1 c2 c3 c4 c5 c7 =>
    { c0 := denOpt c0, c1 := denOpt c1, c2 := denOpt c2, c3 := denOpt c3, c4 := c4, c5 := c5
      c7 := match c7 with | .some l => .some (denList l).toArray | .none => .none }

def denOpt : Option SCont → Option Continuation
  | .none => .none
  | .some k => .some k.den

end

theorem denList_eq (l : List SVal) : denList l = l.map SVal.den := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [denList, ih]; rfl

/-- The stack of the VM for a list of values, the top first. -/
def denStack : List SVal → Stack
  | [] => #[]
  | v :: l => (denStack l).push v.den

theorem denStack_toArray (l : List SVal) : denStack l = (denList l).reverse.toArray := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [denStack, ih, denList]; simp

theorem denStack_append (a b : List SVal) : denStack (a ++ b) = denStack b ++ denStack a := by
  simp only [denStack_toArray, denList_eq]; simp

/-- A state of a run: the stack (the top first), the registers, the current continuation. What it does not
say (the gas, the loaded cells, the counters) is any. -/
structure SState where
  stack : List SVal
  c0 : SCont
  c1 : SCont
  c2 : SCont
  c3 : SCont
  c4 : Cell
  c5 : Cell
  c7 : List SVal
  cc : SCont
  /-- At most so many continuations entered since the last instruction. -/
  ch : Nat

/-- The registers of a symbolic state. -/
def SState.regs (s : SState) : Regs :=
  { c0 := s.c0.den, c1 := s.c1.den, c2 := s.c2.den, c3 := s.c3.den, c4 := s.c4, c5 := s.c5, c7 := (denList s.c7).toArray }

def SState.setStack : SState → List SVal → SState
  | ⟨_, c0, c1, c2, c3, c4, c5, c7, cc, ch⟩, l => ⟨l, c0, c1, c2, c3, c4, c5, c7, cc, ch⟩

/-- What the runs are about, the same along a run. -/
structure Ctx where
  /-- The property of the results of the runs. -/
  P : StepResult → Prop
  /-- What has to hold at a normal exit: of the exit code, `c4` and `c5`. -/
  End : Int → Cell → Cell → Prop
  /-- What has to hold at a `COMMIT`. -/
  Com : Cell → Cell → Prop
  gv : Nat
  /-- A lower bound of the global version. -/
  lo : Nat
  libs : Array Cell
  mll : Option Nat

/-- What a context has to satisfy. -/
structure Ctx.Ok (Γ : Ctx) : Prop where
  ver : Γ.lo ≤ Γ.gv
  fin : ∀ (ec : Int) (st : VmState), ec = -1 ∨ ec = -2 → (∀ r : StepResult, r.state.cstate = st.cstate → Γ.P r) →
    Γ.End ec st.regs.c4 st.regs.c5 → Γ.P (VmState.haltResult ec st)
  com : ∀ c4 c5, Γ.Com c4 c5 → ∀ r : StepResult, r.state.cstate = { c4, c5, committed := true } → Γ.P r

/-- The symbolic state `s` stands for the state `x`. The results that commit nothing more than `x` satisfy the
property. -/
structure Den (Γ : Ctx) (s : SState) (x : VmState) : Prop where
  stack : x.stack = denStack s.stack
  regs : x.regs = s.regs
  cc : x.cc = s.cc.den
  cp : x.cp = 0
  gv : x.globalVersion = Γ.gv
  libs : x.libraries = Γ.libs
  mll : x.maxLibraryLoads = Γ.mll
  chain : x.chainJumps ≤ s.ch
  com : ∀ r : StepResult, r.state.cstate = x.cstate → Γ.P r

/-- Every run of `n` steps from a state `s` stands for has the property. -/
def Good (Γ : Ctx) (n : Nat) (s : SState) : Prop :=
  ∀ x : VmState, Den Γ s x → x.librariesRefused = #[] → x.librariesMissed = #[] → Γ.P (VmState.runWith execInstr n x)

/-- Every run of fewer than `n` steps. (A structure: the evaluation of what is left of a run stops there.) -/
structure Later (Γ : Ctx) (n : Nat) (s : SState) : Prop where
  good : ∀ m, m < n → Good Γ m s

/-! ## The stack -/

theorem denStack_size (l : List SVal) : (denStack l).size = l.length := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [denStack, Array.size_push, ih]; rfl

theorem denStack_at (l : List SVal) (k : Nat) (v : SVal) (h : l[k]? = some v) : (denStack l).at k = v.den := by
  induction l generalizing k with
  | nil => simp at h
  | cons a l ih =>
    have e : (denStack (a :: l)).size = l.length + 1 := denStack_size _
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      show (denStack (a :: l))[(denStack (a :: l)).size - 1 - 0]! = _
      rw [e, denStack, VM.getElem!_push, if_pos (by rw [denStack_size]; omega)]
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      have hk : k < l.length := by
        rcases Nat.lt_or_ge k l.length with h' | h'
        · exact h'
        · rw [List.getElem?_eq_none h'] at h; cases h
      show (denStack (a :: l))[(denStack (a :: l)).size - 1 - (k + 1)]! = _
      rw [e, denStack, VM.getElem!_push, if_neg (by rw [denStack_size]; omega), ← ih k h]
      show _ = (denStack l)[(denStack l).size - 1 - k]!
      rw [denStack_size]
      congr 1
      omega

theorem denStack_set (l : List SVal) (k : Nat) (v : SVal) (h : k < l.length) :
    (denStack l).set! ((denStack l).size - 1 - k) v.den = denStack (l.set k v) := by
  induction l generalizing k with
  | nil => simp at h
  | cons a l ih =>
    have e : (denStack (a :: l)).size = l.length + 1 := denStack_size _
    cases k with
    | zero =>
      rw [e, denStack, VM.set!_push, if_pos (by rw [denStack_size]; omega)]
      rfl
    | succ k =>
      simp only [List.length_cons] at h
      rw [e, denStack, VM.set!_push, if_neg (by rw [denStack_size]; omega), List.set_cons_succ, denStack, ← ih k (by omega)]
      congr 2
      rw [denStack_size]
      omega

end TvmLean.Engine
