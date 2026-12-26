import TvmLean.Proofs.Exec.FineStep
import TvmLean.Proofs.Exec.FramedAddr
import TvmLean.Proofs.Exec.FramedDictOptRef
import TvmLean.Proofs.Exec.Spec.DictSetGet
import TvmLean.Proofs.Exec.Spec.DictDelGet

/-!
# The writes of a well-formed dictionary as steps with few outcomes

The specifications of `DICT*SET*`, `DICT*ADD*`, `DICT*REPLACE*`, `DICT*DEL`, `DICT*SETGET`, `DICT*DELGET` on a
dictionary known well-formed end in a run `Dict.setRun`, `Dict.setRunSet`, `Dict.delRun`, `Dict.setGetRun`,
`Dict.delGetRun`: a `match` on a result no run knows, then loads and charges whose gas nothing depends on. Here
each of them for a fast step (`Framed.Fine`, TvmLean/Proofs/Exec/FineStep.lean), by its outcomes on the stack:

* an exception of the write ends the run, whatever its number (`Fine.steps`: a computation framed in the sense of
  `Framed.Steps` fails only with a code of 2 or more);
* a write that changes the dictionary leaves a new root, a variable of which the run keeps what it is
  (`Dict.setRes … = .ok …`) and that it is well-formed;
* a write that changes nothing leaves the root it was given.

`Fine.option`: a `match` on an optional value the run does not know (`dictKeyBits?`: the key of an index), split.
-/

namespace TvmLean.Framed

open TvmLean

/-- The root of a dictionary as a stack value. -/
def rootValue : Option Cell → Value
  | none => .null
  | some c => .cell c

/-! ## A framed computation as the outcome of a step -/

/-- What a step knows of the state `s` it runs a computation from. -/
structure FineAt (cs : CommittedState) (R : Array BitString) (mll : Option Nat) (s : VmState) : Prop where
  com : s.cstate = cs
  refused : s.librariesRefused = R
  missed : mll = none → s.librariesMissed = #[]
  lib : s.maxLibraryLoads = mll
  c2 : s.regs.c2 = .excQuit

variable {P : StepResult → Prop} {cs : CommittedState} {fuel : Nat} {R : Array BitString} {mll : Option Nat} {s : VmState}

/-- **The outcome of a framed computation**: fine if the run goes on well from every stack it may leave. -/
theorem Fine.steps {m : VM Unit} {T : Stack → Stack → Prop} (hm : Steps m (fun _ a b => T a b))
    (h0 : FineAt cs R mll s)
    (h : ∀ b, T s.stack b → ∀ g lc ll ck n, n < fuel →
      P (VmState.runWith execInstr n (onward { s with stack := b } g lc ll ck))) :
    Fine P cs fuel R mll (ExceptT.run m s) := by
  obtain ⟨f, hok, herr, hmis⟩ := hm s
  generalize hr : ExceptT.run m s = r at f hok herr hmis
  obtain ⟨x, t⟩ := r
  dsimp only at f hok herr hmis
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (show t.cstate = s.cstate by rw [f]).trans h0.com
  · dsimp only; rw [f.librariesRefused]; exact h0.refused
  · intro hn; dsimp only; rw [hmis (h0.lib.trans hn)]; exact h0.missed hn
  · cases x with
    | error e => exact ⟨herr e rfl, by dsimp only; rw [f.regs]; exact h0.c2⟩
    | ok u =>
      intro g lc ll ck n hn
      have e : onward t g lc ll ck = onward { s with stack := t.stack } g lc ll ck :=
        (congrArg (onward · g lc ll ck) f).trans rfl
      exact e ▸ h _ (hok u rfl) g lc ll ck n hn

/-- The outcome of a `match` on an optional value the run does not know, split. -/
theorem Fine.option {α : Type} {o o' : Option α} (f : Option α → Except Excno Unit × VmState) (ho : o = o')
    (hn : o' = none → Fine P cs fuel R mll (f none)) (hs : ∀ a, o' = some a → Fine P cs fuel R mll (f (some a))) :
    Fine P cs fuel R mll (f o) := by
  subst ho
  cases h : o with
  | none => exact hn h
  | some a => exact hs a h

/-! ## The computations -/

theorem Steps.loadOrd (cells : List Cell) : Steps (VM.loadOrd cells) (fun _ a b => b = a) := by
  intro st
  rw [VM.run_loadOrd]
  split
  · rw [VmState.loadsUntilOut_eq]
    refine ⟨rfl, ?_, ?_, fun _ => rfl⟩
    · intro a h; cases h
    · intro e h; cases h; decide
  · rw [VmState.loadsAfter_eq]
    refine ⟨rfl, fun _ _ => rfl, ?_, fun _ => rfl⟩
    intro e h; cases h

theorem errReal_storeB (vb b : Builder) : ErrReal (DictMap.storeB vb b) := by
  unfold DictMap.storeB
  exact builderAppendBuilderChecked_real b vb

theorem resolverCellUnd_reject : ResolverCellUnd Cell.rejectSpecial := by
  intro c e h
  unfold Cell.rejectSpecial at h
  split at h
  · cases h; exact Or.inl rfl
  · cases h

theorem setResRaw_real {root : Option Cell} {key : BitString} {vb : Builder} {mode : DictSetMode} {e : Excno}
    (h : Dict.setResRaw root key vb mode = .error e) : 2 ≤ e.toInt := by
  unfold Dict.setResRaw at h
  exact dictSetGenAuxWithCells_real _ resolverCellUnd_reject _ (errReal_storeB vb) mode _ root key rfl e h

theorem setRes_real {root : Option Cell} {key : BitString} {vb : Builder} {mode : DictSetMode} {e : Excno}
    (h : Dict.setRes root key vb mode = .error e) : 2 ≤ e.toInt := by
  unfold Dict.setRes at h
  split at h
  · cases h
  · rename_i e' h'
    cases h; exact setResRaw_real h'

theorem setSetRes_real {root : Option Cell} {key : BitString} {vb : Builder} {e : Excno}
    (h : Dict.setSetRes root key vb = .error e) : 2 ≤ e.toInt := by
  unfold Dict.setSetRes at h
  split at h
  · cases h
  · cases h; decide
  · rename_i e' h'
    cases h; exact setResRaw_real h'

theorem delRes_real {root : Option Cell} {key : BitString} {e : Excno} {l : List Cell}
    (h : Dict.delRes root key = .error (e, l)) : 2 ≤ e.toInt := by
  unfold Dict.delRes at h
  split at h
  · cases h
  · rename_i e' l' h'
    cases h
    exact dictDeleteWithLoads_err root key _ resolverCellUnd_reject _ _ h'

/-- A set that changes the dictionary leaves a root. -/
theorem setRes_changed {root r : Option Cell} {key : BitString} {vb : Builder} {mode : DictSetMode} {created : Nat}
    {rest : List Cell} (h : Dict.setRes root key vb mode = .ok (r, true, created, rest)) : ∃ c, r = some c := by
  cases r with
  | some c => exact ⟨c, rfl⟩
  | none => exact absurd (Dict.setRes_none h) (by decide)

/-- **A set in the mode `add` or `replace`**: changed, or as it was. -/
theorem Steps.setRun {root : Option Cell} {key : BitString} {vb : Builder} {mode : DictSetMode} (hm : mode ≠ .set) :
    Steps (Dict.setRun root key vb mode) (fun _ a b =>
      (∃ c created rest, Dict.setRes root key vb mode = .ok (some c, true, created, rest) ∧
        b = (a.push (.cell c)).push (.int (.num (-1)))) ∨
      (∃ created rest, Dict.setRes root key vb mode = .ok (root, false, created, rest) ∧
        b = (a.push (rootValue root)).push (.int (.num 0)))) := by
  unfold Dict.setRun
  split
  · rename_i e he
    refine Steps.mono (Steps.bind (Steps.loadOrd _) (fun _ => Steps.throw e (setRes_real he) (fun _ _ _ => False))) ?_
    rintro _ a b ⟨_, _, _, h⟩
    exact h.elim
  · rename_i r ok created rest hres
    have hmode : (mode == .set) = false := by cases mode <;> first | rfl | exact absurd rfl hm
    simp only [hmode, Bool.false_eq_true, if_false]
    refine Steps.mono (P := fun _ a b => b = (a.push (rootValue r)).push (.int (.num (if ok then -1 else 0)))) ?_ ?_
    · cases r <;>
      · refine Steps.mono (Steps.bind (Steps.loadOrd _) (fun _ => Steps.bind (Steps.chargeDictSetCreates _ _ _)
          (fun _ => Steps.bind (Steps.push _) (fun _ => Steps.pushSmallInt _)))) ?_
        rintro _ a b ⟨_, a1, h1, _, a2, h2, _, a3, h3, h4⟩
        subst h1; subst h2; subst h3; subst h4
        rfl
    rintro _ a b rfl
    cases ok with
    | true =>
      obtain ⟨c, rfl⟩ := setRes_changed hres
      exact Or.inl ⟨c, created, rest, hres, rfl⟩
    | false =>
      have hr := Dict.setRes_unchanged hres
      subst hr
      exact Or.inr ⟨created, rest, hres, rfl⟩

/-- **A set in the mode `set`**: a new root. -/
theorem Steps.setRunSet {root : Option Cell} {key : BitString} {vb : Builder} :
    Steps (Dict.setRunSet root key vb) (fun _ a b =>
      ∃ c created rest, Dict.setSetRes root key vb = .ok (c, created, rest) ∧ b = a.push (.cell c)) := by
  unfold Dict.setRunSet
  split
  · rename_i e he
    refine Steps.mono (Steps.bind (Steps.loadOrd _) (fun _ => Steps.throw e (setSetRes_real he) (fun _ _ _ => False))) ?_
    rintro _ a b ⟨_, _, _, h⟩
    exact h.elim
  · rename_i c created rest hres
    refine Steps.mono (Steps.bind (Steps.loadOrd _) (fun _ => Steps.bind (Steps.chargeDictSetCreates _ _ _)
      (fun _ => Steps.push _))) ?_
    rintro _ a b ⟨_, a1, h1, _, a2, h2, h3⟩
    subst h1; subst h2; subst h3
    exact ⟨c, created, rest, hres, rfl⟩

/-- A delete that finds nothing leaves the root. -/
theorem deleteWithLoads_none_root {root r : Option Cell} {key : BitString} {res : Cell → Except Excno Cell} {created : Nat}
    {loaded : Array Cell} (h : dictDeleteWithLoads root key res = .ok (none, r, created, loaded)) : r = root := by
  unfold dictDeleteWithLoads at h
  cases root with
  | none => simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.1.symm
  | some c =>
    dsimp only at h
    rw [dictDeleteAuxWithLoads.eq_def] at h
    dsimp only [bind, Except.bind] at h
    repeat' (first | (cases h; done) | (simp [pure, Except.pure] at h; done) | split at h)
    all_goals (simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h)
    all_goals first | exact h.2.1.symm | (simp at h)

theorem delRes_unchanged {root r : Option Cell} {key : BitString} {created : Nat} {rest : List Cell}
    (h : Dict.delRes root key = .ok (false, r, created, rest)) : r = root := by
  unfold Dict.delRes at h
  split at h
  · rename_i old r' cr loaded hres
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, rfl, -, -⟩ := h
    cases old with
    | some v => cases h1
    | none => exact deleteWithLoads_none_root hres
  · cases h

/-- **A delete**: the key deleted, the last one or not, or nothing found. -/
theorem Steps.delRun {root : Option Cell} {key : BitString} :
    Steps (Dict.delRun root key) (fun _ a b =>
      (∃ c created rest, Dict.delRes root key = .ok (true, some c, created, rest) ∧
        b = (a.push (.cell c)).push (.int (.num (-1)))) ∨
      (∃ created rest, Dict.delRes root key = .ok (true, none, created, rest) ∧
        b = (a.push .null).push (.int (.num (-1)))) ∨
      (∃ created rest, Dict.delRes root key = .ok (false, root, created, rest) ∧
        b = (a.push (rootValue root)).push (.int (.num 0)))) := by
  unfold Dict.delRun
  split
  · rename_i e l he
    refine Steps.mono (Steps.bind (Steps.loadOrd _) (fun _ => Steps.throw e (delRes_real he) (fun _ _ _ => False))) ?_
    rintro _ a b ⟨_, _, _, h⟩
    exact h.elim
  · rename_i found r created rest hres
    refine Steps.mono (P := fun _ a b => b = (a.push (rootValue r)).push (.int (.num (if found then -1 else 0)))) ?_ ?_
    · cases r <;>
      · refine Steps.mono (Steps.bind (Steps.loadOrd _) (fun _ => Steps.bind (Steps.chargeDictSetCreates _ _ _)
          (fun _ => Steps.bind (Steps.push _) (fun _ => Steps.pushSmallInt _)))) ?_
        rintro _ a b ⟨_, a1, h1, _, a2, h2, _, a3, h3, h4⟩
        subst h1; subst h2; subst h3; subst h4
        rfl
    rintro _ a b rfl
    cases found with
    | true =>
      cases r with
      | some c => exact Or.inl ⟨c, created, rest, hres, rfl⟩
      | none => exact Or.inr (Or.inl ⟨created, rest, hres, rfl⟩)
    | false =>
      have hr := delRes_unchanged hres
      subst hr
      exact Or.inr (Or.inr ⟨created, rest, hres, rfl⟩)

/-- **A lookup**: the value found (with `byRef` the reference it consists of), or none. -/
theorem Steps.getRun {root : Cell} {key : BitString} {byRef : Bool} :
    Steps (Dict.getRun root key byRef) (fun _ a b =>
      (∃ v, Dict.value (some root) key = some v.toCellRemaining ∧
        b = (a.push (if byRef then .cell (v.cell.refs[v.refPos]!) else .slice v)).push (.int (.num (-1)))) ∨
      (Dict.value (some root) key = none ∧ b = a.push (.int (.num 0)))) := by
  unfold Dict.getRun Dict.value
  cases hg : Dict.get (some root) key with
  | none =>
    refine Steps.mono (Steps.bind (Steps.loadOrd _) (fun _ => Steps.pushSmallInt 0)) ?_
    rintro _ a b ⟨_, a1, h1, h2⟩
    subst h1; subst h2
    exact Or.inr ⟨rfl, rfl⟩
  | some v =>
    dsimp only
    cases byRef with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      refine Steps.mono (Steps.bind (Steps.loadOrd _) (fun _ => Steps.bind (Steps.push _) (fun _ => Steps.pushSmallInt _))) ?_
      rintro _ a b ⟨_, a1, h1, _, a2, h2, h3⟩
      subst h1; subst h2; subst h3
      exact Or.inl ⟨v, rfl, rfl⟩
    | true =>
      simp only [if_true]
      split
      · refine Steps.mono (Steps.bind (Steps.loadOrd _) (fun _ => Steps.bind (Steps.push _) (fun _ => Steps.pushSmallInt _))) ?_
        rintro _ a b ⟨_, a1, h1, _, a2, h2, h3⟩
        subst h1; subst h2; subst h3
        exact Or.inl ⟨v, rfl, rfl⟩
      · refine Steps.mono (Steps.bind (Steps.loadOrd _) (fun _ => Steps.throw .dictErr (by decide) (fun _ _ _ => False))) ?_
        rintro _ a b ⟨_, _, _, h⟩
        exact h.elim

/-! ## The computations as the outcomes of a step

`a`, `rv`: the stack before and the root's value, written out (the hypotheses `hs`, `hrv` by `rfl`); `key'`: the
key simplified. -/

theorem Fine.setRun {root : Option Cell} {key key' : BitString} {vb : Builder} {mode : DictSetMode} {n : Nat} {a : Stack} {rv : Value}
    (h0 : FineAt cs R mll s) (hm : mode ≠ .set) (hwf : Dict.WF root n) (hk : key.size = n) (hkey : key = key') (hs : s.stack = a)
    (hrv : rootValue root = rv)
    (h1 : ∀ c created rest, Dict.setRes root key' vb mode = .ok (some c, true, created, rest) → Dict.WF (some c) n →
      ∀ g lc ll ck k, k < fuel → P (VmState.runWith execInstr k
        (onward { s with stack := (a.push (.cell c)).push (.int (.num (-1))) } g lc ll ck)))
    (h2 : ∀ created rest, Dict.setRes root key' vb mode = .ok (root, false, created, rest) →
      ∀ g lc ll ck k, k < fuel → P (VmState.runWith execInstr k
        (onward { s with stack := (a.push rv).push (.int (.num 0)) } g lc ll ck))) :
    Fine P cs fuel R mll (ExceptT.run (Dict.setRun root key vb mode) s) := by
  subst hs; subst hrv; subst hkey
  refine Fine.steps (Steps.setRun hm) h0 ?_
  rintro b (⟨c, created, rest, hres, rfl⟩ | ⟨created, rest, hres, rfl⟩)
  · exact h1 c created rest hres (Dict.WF.setRes hwf hk hres)
  · exact h2 created rest hres

theorem Fine.setRunSet {root : Option Cell} {key key' : BitString} {vb : Builder} {n : Nat} {a : Stack}
    (h0 : FineAt cs R mll s) (hwf : Dict.WF root n) (hk : key.size = n) (hkey : key = key') (hs : s.stack = a)
    (h1 : ∀ c created rest, Dict.setSetRes root key' vb = .ok (c, created, rest) → Dict.WF (some c) n →
      ∀ g lc ll ck k, k < fuel → P (VmState.runWith execInstr k
        (onward { s with stack := a.push (.cell c) } g lc ll ck))) :
    Fine P cs fuel R mll (ExceptT.run (Dict.setRunSet root key vb) s) := by
  subst hs; subst hkey
  refine Fine.steps Steps.setRunSet h0 ?_
  rintro b ⟨c, created, rest, hres, rfl⟩
  exact h1 c created rest hres (Dict.WF.setSet hwf hk hres)

theorem Fine.delRun {root : Option Cell} {key key' : BitString} {n : Nat} {a : Stack} {rv : Value}
    (h0 : FineAt cs R mll s) (hwf : Dict.WF root n) (hk : key.size = n) (hkey : key = key') (hs : s.stack = a) (hrv : rootValue root = rv)
    (h1 : ∀ c created rest, Dict.delRes root key' = .ok (true, some c, created, rest) → Dict.WF (some c) n →
      ∀ g lc ll ck k, k < fuel → P (VmState.runWith execInstr k
        (onward { s with stack := (a.push (.cell c)).push (.int (.num (-1))) } g lc ll ck)))
    (h2 : ∀ created rest, Dict.delRes root key' = .ok (true, none, created, rest) →
      ∀ g lc ll ck k, k < fuel → P (VmState.runWith execInstr k
        (onward { s with stack := (a.push .null).push (.int (.num (-1))) } g lc ll ck)))
    (h3 : ∀ created rest, Dict.delRes root key' = .ok (false, root, created, rest) →
      ∀ g lc ll ck k, k < fuel → P (VmState.runWith execInstr k
        (onward { s with stack := (a.push rv).push (.int (.num 0)) } g lc ll ck))) :
    Fine P cs fuel R mll (ExceptT.run (Dict.delRun root key) s) := by
  subst hs; subst hrv; subst hkey
  refine Fine.steps Steps.delRun h0 ?_
  rintro b (⟨c, created, rest, hres, rfl⟩ | ⟨created, rest, hres, rfl⟩ | ⟨created, rest, hres, rfl⟩)
  · exact h1 c created rest hres (Dict.WF.delRes hwf hk hres)
  · exact h2 created rest hres
  · exact h3 created rest hres

theorem Fine.getRun {root : Cell} {key key' : BitString} {a : Stack} (h0 : FineAt cs R mll s) (hkey : key = key')
    (hs : s.stack = a)
    (h1 : ∀ v, Dict.value (some root) key' = some v.toCellRemaining →
      ∀ g lc ll ck k, k < fuel → P (VmState.runWith execInstr k
        (onward { s with stack := (a.push (.slice v)).push (.int (.num (-1))) } g lc ll ck)))
    (h2 : Dict.value (some root) key' = none → ∀ g lc ll ck k, k < fuel → P (VmState.runWith execInstr k
        (onward { s with stack := a.push (.int (.num 0)) } g lc ll ck))) :
    Fine P cs fuel R mll (ExceptT.run (Dict.getRun root key false) s) := by
  subst hs; subst hkey
  refine Fine.steps Steps.getRun h0 ?_
  rintro b (⟨v, hv, rfl⟩ | ⟨hv, rfl⟩)
  · exact h1 v hv
  · exact h2 hv

theorem Fine.getRunRef {root : Cell} {key key' : BitString} {a : Stack} (h0 : FineAt cs R mll s) (hkey : key = key')
    (hs : s.stack = a)
    (h1 : ∀ v : Slice, Dict.value (some root) key' = some v.toCellRemaining →
      ∀ g lc ll ck k, k < fuel → P (VmState.runWith execInstr k
        (onward { s with stack := (a.push (.cell (v.cell.refs[v.refPos]!))).push (.int (.num (-1))) } g lc ll ck)))
    (h2 : Dict.value (some root) key' = none → ∀ g lc ll ck k, k < fuel → P (VmState.runWith execInstr k
        (onward { s with stack := a.push (.int (.num 0)) } g lc ll ck))) :
    Fine P cs fuel R mll (ExceptT.run (Dict.getRun root key true) s) := by
  subst hs; subst hkey
  refine Fine.steps Steps.getRun h0 ?_
  rintro b (⟨v, hv, rfl⟩ | ⟨hv, rfl⟩)
  · exact h1 v hv
  · exact h2 hv

end TvmLean.Framed
