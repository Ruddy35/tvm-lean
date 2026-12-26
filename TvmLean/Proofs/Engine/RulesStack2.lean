import TvmLean.Proofs.Engine.RulesBits

/-!
# The engine: rules of blocks of the stack, of null, of the flags of missing values
-/

namespace TvmLean.Engine

open TvmLean Framed

/-! ## Blocks -/

/-- The first `n` values and the others. -/
def splitK (l : List SVal) (n : Nat) (f : List SVal → List SVal → Prop) : Prop :=
  match n with
  | 0 => f [] l
  | n + 1 => match l with
    | [] => True
    | a :: l => splitK l n fun t d => f (a :: t) d

/-- `a ++ b`, built at once. -/
def concatK (a b : List SVal) (f : List SVal → Prop) : Prop :=
  match a with
  | [] => f b
  | v :: a => concatK a b fun l => f (v :: l)

theorem splitK_eq {l : List SVal} {n : Nat} {f : List SVal → List SVal → Prop} (h : splitK l n f) (hn : n ≤ l.length) :
    f (l.take n) (l.drop n) := by
  induction n generalizing l f with
  | zero => simpa [splitK] using h
  | succ n ih =>
    cases l with
    | nil => simp at hn
    | cons a l => exact ih (f := fun t d => f (a :: t) d) h (by simpa using hn)

theorem concatK_eq {a b : List SVal} {f : List SVal → Prop} (h : concatK a b f) : f (a ++ b) := by
  induction a generalizing f with
  | nil => exact h
  | cons v a ih => exact ih (f := fun l => f (v :: l)) h

theorem denStack_drop {l : List SVal} {n : Nat} (hn : n ≤ l.length) :
    (denStack l).take ((denStack l).size - n) = denStack (l.drop n) := by
  have h : denStack l = denStack (l.drop n) ++ denStack (l.take n) := by rw [← denStack_append, List.take_append_drop]
  have hs : (denStack l).size - n = (denStack (l.drop n)).size := by rw [denStack_size, denStack_size, List.length_drop]
  rw [hs]
  conv => lhs; rw [h]
  simp

theorem denStack_top {l : List SVal} {n : Nat} (hn : n ≤ l.length) :
    (denStack l).extract ((denStack l).size - n) = denStack (l.take n) := by
  have h : denStack l = denStack (l.drop n) ++ denStack (l.take n) := by rw [← denStack_append, List.take_append_drop]
  have hs : (denStack l).size - n = (denStack (l.drop n)).size := by rw [denStack_size, denStack_size, List.length_drop]
  rw [hs]
  conv => lhs; rw [h]
  apply Array.ext'
  simp

theorem denStack_mid {l : List SVal} {n k : Nat} (hn : n + k ≤ l.length) :
    (denStack l).extract ((denStack l).size - (n + k)) ((denStack l).size - n) = denStack ((l.drop n).take k) := by
  have h : denStack l = denStack (l.drop (n + k)) ++ (denStack ((l.drop n).take k) ++ denStack (l.take n)) := by
    rw [← denStack_append, ← denStack_append]
    congr 1
    rw [← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hs : (denStack l).size - (n + k) = (denStack (l.drop (n + k))).size := by rw [denStack_size, denStack_size, List.length_drop]
  have hs' : (denStack l).size - n = (denStack (l.drop (n + k))).size + (denStack ((l.drop n).take k)).size := by
    rw [denStack_size, denStack_size, denStack_size, List.length_drop, List.length_take, List.length_drop]; omega
  rw [hs, hs']
  conv => lhs; rw [h]
  apply Array.ext'
  simp

/-- An instruction that puts the list `g l` in the place of a stack of at least `d` values. -/
theorem block_rule {i : Instr} {w : List SVal → (List SVal → Prop) → Prop} (d : Nat) (g : List SVal → List SVal)
    (hw : ∀ l f, w l f → d ≤ l.length → f (g l))
    (e1 : ∀ (x : VmState) (l : List SVal), x.stack = denStack l → d ≤ l.length →
      ExceptT.run (execInstr i) x = (.ok (), { x with stack := denStack (g l) }))
    (e2 : ∀ (x : VmState) (l : List SVal), x.stack = denStack l → ¬d ≤ l.length → ExceptT.run (execInstr i) x = (.error .stkUnd, x)) :
    Rule i (fun _ K _ s => w s.stack fun l => K (s.setStack l)) := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw'
  have hs := h.den.stack
  by_cases hd : d ≤ s.stack.length
  · rw [e1 x _ hs hd]
    exact Here.next (h.setStack _) (hK _ (hw _ _ hw' hd))
  · rw [e2 x _ hs hd]; exact h.err' (by decide)

def wBlkdrop (k : Nat) : Wp := fun _ K _ s => splitK s.stack k fun _ l => K (s.setStack l)
theorem blkdrop_rule (k : Nat) : Rule (.blkdrop k) (wBlkdrop k) := by
  refine block_rule (w := fun l f => splitK l k fun _ d => f d) k (fun l => l.drop k) (fun l f h hd => splitK_eq h hd) (fun x l hs hk => ?_) (fun x l hs hk => ?_)
  · vm_open; rw [VM.run_ite, if_pos (by rw [hs, denStack_size]; exact hk), hs, VM.run_modify]; simp only [hs, denStack_drop hk]
  · vm_open; rw [VM.run_ite, if_neg (by rw [hs, denStack_size]; exact hk)]; rfl

def wBlkdrop2 (k n : Nat) : Wp := fun _ K _ s => splitK s.stack n fun t l => splitK l k fun _ l => concatK t l fun l => K (s.setStack l)
theorem blkdrop2_rule (k n : Nat) : Rule (.blkdrop2 k n) (wBlkdrop2 k n) := by
  refine block_rule (w := fun l f => splitK l n fun t l => splitK l k fun _ l => concatK t l f) (n + k)
    (fun l => l.take n ++ (l.drop n).drop k)
    (fun l f h hd => concatK_eq (splitK_eq (splitK_eq h (by omega)) (by rw [List.length_drop]; omega))) (fun x l hs hk => ?_) (fun x l hs hk => ?_)
  · vm_open
    have : (denStack l).size - (n + k) + k = (denStack l).size - n := by rw [denStack_size]; omega
    rw [VM.run_ite, if_pos (by rw [hs, denStack_size]; omega), VM.run_modify, hs, Nat.add_comm k n, denStack_drop hk, this,
      denStack_top (by omega), denStack_append, List.drop_drop]
  · vm_open; rw [VM.run_ite, if_neg (by rw [hs, denStack_size]; omega)]; rfl

def wBlkSwap (k n : Nat) : Wp := fun _ K _ s => splitK s.stack n fun t l => splitK l k fun b l => concatK t l fun l => concatK b l fun l => K (s.setStack l)
theorem blkSwap_rule (k n : Nat) : Rule (.blkSwap k n) (wBlkSwap k n) := by
  refine block_rule (w := fun l f => splitK l n fun t l => splitK l k fun b l => concatK t l fun l => concatK b l f) (n + k)
    (fun l => (l.drop n).take k ++ (l.take n ++ (l.drop n).drop k))
    (fun l f h hd => concatK_eq (concatK_eq (splitK_eq (splitK_eq h (by omega)) (by rw [List.length_drop]; omega)))) (fun x l hs hk => ?_) (fun x l hs hk => ?_)
  · vm_open
    rw [VM.run_ite, if_pos (by rw [hs, denStack_size]; omega), VM.run_modify, hs, Nat.add_comm k n, denStack_drop hk, denStack_top (by omega),
      denStack_mid hk, denStack_append, denStack_append, List.drop_drop]
  · vm_open; rw [VM.run_ite, if_neg (by rw [hs, denStack_size]; omega)]; rfl

theorem xchg_rule (x y : Nat) : Rule (.xchg x y) (wStk [.swap x y]) := by
  intro Γ n K K' hΓ hK hK' s x₀ R st h hc hH hw
  vm_open
  split
  · exact h.err' (e := .invOpcode) (by decide)
  · refine Out.bind (Out.pure ?_)
    refine Out.ite (fun _ => ?_) (fun _ => h.err' (e := .stkUnd) (by decide))
    exact Out.stkLast h hw fun l y hl hh => hh.next (hK _ hl)

/-- `f` of `l` after `n` pushes of the value at depth `y`. -/
def againK (y : Nat) (n : Nat) (l : List SVal) (f : List SVal → Prop) : Prop :=
  match n with
  | 0 => f l
  | n + 1 => fetchK l y fun v => againK y n (v :: l) f

/-- The stack `l` after `n` pushes of the value at depth `y`. -/
def again (y : Nat) (n : Nat) (l : List SVal) : List SVal :=
  match n with
  | 0 => l
  | n + 1 => again y n (l[y]?.getD .null :: l)

theorem againK_eq {y n : Nat} {l : List SVal} {f : List SVal → Prop} (h : againK y n l f) (hy : y < l.length) : f (again y n l) := by
  induction n generalizing l with
  | zero => exact h
  | succ n ih =>
    obtain ⟨v, h1, h2⟩ := fetchK_get h hy
    have := ih h2 (by simp only [List.length_cons]; omega)
    rw [again, h1]; exact this

theorem run_again {y : Nat} (L : List Nat) : ∀ (l : List SVal) (x : VmState), x.stack = denStack l → y < l.length →
    ExceptT.run (forIn L PUnit.unit fun _ _ => (do let v ← VM.fetch y; VM.push v; pure (ForInStep.yield PUnit.unit) : VM (ForInStep PUnit))) x =
      (.ok PUnit.unit, { x with stack := denStack (again y L.length l) }) := by
  induction L with
  | nil => intro l x hs hy; show (Except.ok PUnit.unit, x) = _; rw [List.length_nil, again, ← hs]
  | cons a L ih =>
    intro l x hs hy
    have hv : l[y]? = some l[y] := List.getElem?_eq_getElem hy
    have e : (denStack l)[(denStack l).size - 1 - y]! = l[y].den := denStack_at l y _ hv
    rw [List.forIn_cons, VM.run_bind, VM.run_bind, VM.run_fetch, if_pos (by rw [hs, denStack_size]; exact hy), hs, e]
    have ih := ih (l[y] :: l) { x with stack := denStack (l[y] :: l) } rfl (by simp only [List.length_cons]; omega)
    rw [VM.bindRes_ok, VM.run_bind, VM.run_push, VM.bindRes_ok, VM.run_pure, VM.bindRes_ok, hs]
    refine Eq.trans ih ?_
    rw [List.length_cons, again, hv]; rfl

/-- `BLKPUSH n, y`. -/
def wBlkPush (n y : Nat) : Wp := fun _ K _ s => againK y n s.stack fun l => K (s.setStack l)
theorem blkPush_rule (n y : Nat) : Rule (.blkPush n y) (wBlkPush n y) := by
  refine block_rule (w := fun l f => againK y n l f) (y + 1) (again y n) (fun l f h hd => againK_eq h hd) (fun x l hs hk => ?_) (fun x l hs hk => ?_)
  · vm_open
    rw [VM.run_ite, if_pos (by rw [hs, denStack_size]; omega), Std.Range.forIn_eq_forIn_range']
    have := run_again (y := y) (List.range' 0 n 1) l x hs (by omega)
    rw [List.length_range'] at this
    simpa [Std.Range.size] using this
  · vm_open; rw [VM.run_ite, if_neg (by rw [hs, denStack_size]; omega)]; rfl

/-- `DEPTH`. -/
def wDepth : Wp := fun _ K _ s => K (s.setStack (.int (Int.ofNat s.stack.length) :: s.stack))
theorem depth_rule : Rule .depth wDepth := by
  rule_start
  refine Out.smallLast (K := K) hK h (.int (Int.ofNat s.stack.length)) ?_ hw
  rw [h.den.stack, denStack_size]; rfl

/-! ## Null -/

def wPushNull : Wp := fun _ K _ s => K (s.setStack (.null :: s.stack))
theorem pushNull_rule : Rule .pushNull wPushNull := by
  rule_start
  exact Out.pushLast (K := K) hK h .null rfl hw

/-- `ISNULL`: a truth value. -/
noncomputable def wIsNull : Wp := fun _ K _ s => popK s.stack fun v l => match v with
  | .null => K (s.setStack (.int (-1) :: l))
  | .maybe o => K (s.setStack (.flag (o = none) inferInstance :: l))
  | .any w => K (s.setStack (.flag (w = .null) (Classical.propDecidable _) :: l))
  | _ => K (s.setStack (.int 0 :: l))

theorem isNull_rule : Rule .isNull wIsNull := by
  rule_start
  pop_next Out.pop'
  intro v l y hw hh
  cases v with
  | null => exact Out.smallLast (K := K) hK hh (.int (-1)) rfl (by last)
  | maybe o => cases o with
    | none => exact Out.smallLast (K := K) hK hh (.flag (none = none) inferInstance) rfl (by last)
    | some c => exact Out.smallLast (K := K) hK hh (.flag (some c = none) inferInstance) rfl (by last)
  | any v =>
    by_cases hv : v = .null
    · subst hv
      exact Out.smallLast (K := K) hK hh (.flag (Value.null = .null) (Classical.propDecidable _)) (by rw [SVal.den, if_pos rfl]) (by last)
    · have e : Value.int (.num 0) = (SVal.flag (v = .null) (Classical.propDecidable _)).den := by rw [SVal.den, if_neg hv]
      have key := Out.smallLast (K := K) hK hh (.flag (v = .null) (Classical.propDecidable _)) e (by last)
      cases v <;> first | exact absurd rfl hv | exact key
  | _ => exact Out.smallLast (K := K) hK hh (.int 0) rfl (by last)

end TvmLean.Engine
