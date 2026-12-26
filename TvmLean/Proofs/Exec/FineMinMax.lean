import TvmLean.Proofs.Exec.FineDict
import TvmLean.Proofs.Exec.Dict.Near

/-!
# `DICT*MIN`/`MAX` and `DICT*REMMIN`/`REMMAX` on a well-formed dictionary as steps with few outcomes

As TvmLean/Proofs/Exec/FineDict.lean for the walks to the first or the last key: the value found is that of the key in
the dictionary's map, and of a `REM` form the new root is what the deletion of that key leaves (`dictDeleteWithLoads`),
well-formed again.
-/

namespace TvmLean.Framed

open TvmLean

/-- The value, the key and `-1` pushed on `a`. -/
def pushFound (a : Stack) (v : Slice) (key : BitString) (invertFirst byRef intKey : Bool) : Stack :=
  ((a.push (if byRef then .cell (v.cell.refs[v.refPos]!) else .slice v)).push
    (if intKey then .int (.num (if invertFirst then bitsToIntSignedTwos key else Int.ofNat (bitsToNat key)))
      else .slice (Slice.ofCell (Cell.mkOrdinary key #[])))).push (.int (.num (-1)))

/-- What `DICT*MIN`/`MAX` leave of a well-formed dictionary: it has a key, and so a first and a last one. -/
def MinMaxWF (root : Cell) (n : Nat) (invertFirst remove byRef intKey : Bool) (a b : Stack) : Prop :=
  ∃ v key, key.size = n ∧ Dict.value (some root) key = some v.toCellRemaining ∧
    if remove then ∃ r created loaded, dictDeleteWithLoads (some root) key = .ok (some v, r, created, loaded) ∧
      Dict.WF r n ∧ b = pushFound (a.push (rootValue r)) v key invertFirst byRef intKey
    else b = pushFound a v key invertFirst byRef intKey

/-- The walk to the first or the last key of a root finds one. -/
theorem minMax_some {root : Cell} {n : Nat} {fetchMax invertFirst : Bool} {r : Cell → Except Excno Cell} {l : Array Cell}
    (h : dictMinMaxWithCells (some root) n fetchMax invertFirst r = .ok (none, l)) : False := by
  unfold dictMinMaxWithCells at h
  dsimp only [bind, Except.bind] at h
  split at h
  · cases h
  · cases h

/-- The key found and `-1` pushed. -/
theorem Steps.pushKey (key : BitString) (invertFirst intKey : Bool) :
    Steps (if intKey = true then do
        VM.pushIntQuiet (IntVal.num (if invertFirst = true then bitsToIntSignedTwos key else Int.ofNat (bitsToNat key))) false
        VM.push (Value.int (IntVal.num (-1)))
      else do
        VM.consumeGas cellCreateGasPrice
        VM.push (Value.slice (Slice.ofCell (Cell.mkOrdinary key)))
        VM.push (Value.int (IntVal.num (-1))) : VM Unit)
      (fun _ a b => b = (a.push (if intKey then .int (.num (if invertFirst then bitsToIntSignedTwos key else Int.ofNat (bitsToNat key)))
        else .slice (Slice.ofCell (Cell.mkOrdinary key #[])))).push (.int (.num (-1)))) := by
  cases intKey with
  | true =>
    simp only [if_true]
    refine Steps.mono (Steps.bind (Steps.pushIntQuiet_num _) (fun _ => Steps.push _)) ?_
    rintro _ a b ⟨_, a1, h1, h2⟩
    subst h1; subst h2; rfl
  | false =>
    simp only [Bool.false_eq_true, if_false]
    refine Steps.mono (Steps.bind (Steps.consumeGas _) (fun _ => Steps.bind (Steps.push _) (fun _ => Steps.push _))) ?_
    rintro _ a b ⟨_, a1, h1, _, a2, h2, h3⟩
    subst h1; subst h2; subst h3; rfl

/-- The value found, the key and `-1` pushed (`K`: what pushes the key). -/
theorem Steps.pushValue {K : VM Unit} (v : Slice) (key : BitString) (invertFirst byRef intKey : Bool)
    (hK : Steps K (fun _ a b => b = (a.push (if intKey then .int (.num (if invertFirst then bitsToIntSignedTwos key
      else Int.ofNat (bitsToNat key))) else .slice (Slice.ofCell (Cell.mkOrdinary key #[])))).push (.int (.num (-1))))) :
    Steps (if byRef = true then
        if (v.bitsRemaining == 0 && v.refsRemaining == 1) = true then do
          VM.push (Value.cell v.cell.refs[v.refPos]!)
          K
        else do
          MonadExcept.throw Excno.dictErr
          K
      else do
        VM.push (Value.slice v)
        K : VM Unit) (fun _ a b => b = pushFound a v key invertFirst byRef intKey) := by
  cases byRef with
  | true =>
    simp only [if_true]
    split
    · refine Steps.mono (Steps.bind (Steps.push _) (fun _ => hK)) ?_
      rintro _ a b ⟨_, a1, h1, h2⟩
      subst h1; subst h2; rfl
    · refine Steps.mono (Steps.bind (Steps.throw .dictErr (by decide) (fun _ _ _ => False)) (fun _ => hK)) ?_
      rintro _ a b ⟨_, _, h, _⟩
      exact h.elim
  | false =>
    simp only [Bool.false_eq_true, if_false]
    refine Steps.mono (Steps.bind (Steps.push _) (fun _ => hK)) ?_
    rintro _ a b ⟨_, a1, h1, h2⟩
    subst h1; subst h2; rfl

/-- **`DICT*MIN`/`MAX` on a well-formed dictionary.** -/
theorem Steps.minMaxTail_wf {root : Cell} {n : Nat} (hwf : Dict.WF (some root) n) (fetchMax invertFirst remove byRef intKey : Bool) :
    Steps (DictTail.minMaxTail (some root) n fetchMax invertFirst remove byRef intKey)
      (fun _ a b => MinMaxWF root n invertFirst remove byRef intKey a b) := by
  unfold DictTail.minMaxTail
  simp only [VM.cellResolver, VM.pushSmallInt, bind_assoc, pure_bind]
  refine Steps.keep_bind (Steps.registerCellLoad _) (fun _ => ?_)
  refine Steps.keep_bind Steps.get (fun x => ?_)
  have hr := resolvesOrdinary_library x.libraries x.globalVersion x.librariesRefused
  split
  · rename_i e he
    refine Steps.keep_bind Steps.get (fun y => ?_)
    refine Steps.mono (Steps.bind (Steps.forLoads _) (fun _ => Steps.throw e (dictMinMaxWithCells_real he) (fun _ _ _ => False))) ?_
    rintro _ a b ⟨_, _, _, h⟩
    exact h.elim
  · rename_i loaded hres
    exact (minMax_some hres).elim
  · rename_i val0 keyBits loaded0 hres
    obtain ⟨hsz, hval, -⟩ := Dict.minMax_value_ok hr hwf hres
    refine Steps.keep_bind (Steps.forLoads _) (fun _ => ?_)
    have hval0 := Steps.pushValue val0 keyBits invertFirst byRef intKey (Steps.pushKey keyBits invertFirst intKey)
    cases remove
    · simp only [Bool.false_eq_true, if_false, gt_iff_lt, Nat.lt_irrefl]
      refine Steps.mono (Steps.bind (Steps.forLoads _) (fun _ => hval0)) ?_
      rintro _ a b ⟨_, a1, h1, h2⟩
      subst h1
      exact ⟨val0, keyBits, hsz, hval, h2⟩
    · simp only [if_true]
      refine Steps.keep_bind Steps.get (fun y => ?_)
      have hdr := Dict.deleteWithLoads_resolve (resolvesOrdinary_library y.libraries y.globalVersion y.librariesRefused)
        (key := keyBits) (by rw [hsz]; exact hwf)
      rw [hdr]
      split
      · rename_i e l hdel
        refine Steps.mono (Steps.bind (Steps.forLoads _) (fun _ => Steps.throw e
          (dictDeleteWithLoads_err _ _ _ resolverCellUnd_reject _ _ hdel) (fun _ _ _ => False))) ?_
        rintro _ a b ⟨_, _, _, h⟩
        exact h.elim
      · rename_i old r created loaded hdel
        split
        · refine Steps.mono (Steps.throw .dictErr (by decide) (fun _ _ _ => False)) ?_
          rintro _ a b h
          exact h.elim
        · rename_i oldVal
          have hval' := (Dict.value_delete (by rw [hsz]; exact hwf) hdel).1
          have hwf' : Dict.WF r n := hsz ▸ Dict.WF.delete (by rw [hsz]; exact hwf) hdel
          have hrest := Steps.pushValue oldVal keyBits invertFirst byRef intKey (Steps.pushKey keyBits invertFirst intKey)
          refine Steps.keep_bind (Steps.forLoads _) (fun _ => ?_)
          have hend : ∀ a b, b = pushFound (a.push (rootValue r)) oldVal keyBits invertFirst byRef intKey →
              MinMaxWF root n invertFirst true byRef intKey a b := fun a b h =>
            ⟨oldVal, keyBits, hsz, hval', r, created, loaded, hdel, hwf', h⟩
          cases r <;>
            (refine Steps.mono (Steps.bind (Steps.chargeDictSetCreates _ _ _) (fun _ => Steps.bind (Steps.push _) (fun _ => hrest))) ?_
             rintro _ a b ⟨_, a1, h1, _, a2, h2, h3⟩
             subst h1; subst h2
             exact hend _ _ h3)

/-! ## As the outcome of a step -/

/-- **`DICT*MIN`/`MAX` with its operands**: the walk, on the stack under them. -/
theorem run_minMax (st : VmState) (a : Stack) (root : Cell) (n : Int) (args5 : Nat)
    (hs : st.stack = (a.push (.cell root)).push (.int (.num n)))
    (hn : 0 ≤ n ∧ n ≤ (if (args5 &&& 4) = 4 then (if (args5 &&& 2) = 2 then 256 else 257) else 1023)) :
    ExceptT.run (execInstr (.dictGetMinMax args5)) st =
      ExceptT.run (DictTail.minMaxTail (some root) n.toNat (decide ((args5 &&& 8) = 8)) (!decide ((args5 &&& 2) = 2))
        (decide ((args5 &&& 16) = 16)) (decide ((args5 &&& 1) = 1)) (decide ((args5 &&& 4) = 4))) { st with stack := a } := by
  rw [DictTail.minMaxHandler_eq]
  unfold DictTail.minMax
  have h2 : ¬ st.stack.size < 2 := by rw [hs]; simp
  have hn1 : ¬ n < 0 := by omega
  by_cases h4 : (args5 &&& 4) = 4 <;> by_cases h5 : (args5 &&& 2) = 2 <;> simp only [h4, h5, if_true, if_false] at hn ⊢ <;>
    (have hn' : ¬ n.toNat > _ := Nat.not_lt.mpr (Int.toNat_le.mpr hn.2)
     vm_simp [hs, hn1, hn', VM.popNatUpTo, VM.popMaybeCell, VM.checkUnderflow])

variable {P : StepResult → Prop} {cs : CommittedState} {fuel : Nat} {R : Array BitString} {mll : Option Nat} {s : VmState}

/-- `DICT*MIN`/`MAX`: the value of a key of the dictionary. -/
theorem Fine.minMax {root : Cell} {n : Nat} {fetchMax invertFirst byRef intKey : Bool} {a : Stack} (h0 : FineAt cs R mll s)
    (hwf : Dict.WF (some root) n) (hs : s.stack = a)
    (h1 : ∀ v key, key.size = n → Dict.value (some root) key = some v.toCellRemaining →
      ∀ g lc ll ck k, k < fuel → P (VmState.runWith execInstr k
        (onward { s with stack := ((a.push (if byRef then .cell (v.cell.refs[v.refPos]!) else .slice v)).push
          (if intKey then .int (.num (if invertFirst then bitsToIntSignedTwos key else Int.ofNat (bitsToNat key)))
            else .slice (Slice.ofCell (Cell.mkOrdinary key #[])))).push (.int (.num (-1))) } g lc ll ck))) :
    Fine P cs fuel R mll (ExceptT.run (DictTail.minMaxTail (some root) n fetchMax invertFirst false byRef intKey) s) := by
  subst hs
  refine Fine.steps (Steps.minMaxTail_wf hwf fetchMax invertFirst false byRef intKey) h0 ?_
  rintro b ⟨v, key, hk, hv, rfl⟩
  exact h1 v key hk hv

/-- `DICT*REMMIN`/`REMMAX`: the value of a key, the dictionary left without it. -/
theorem Fine.remMinMax {root : Cell} {n : Nat} {fetchMax invertFirst byRef intKey : Bool} {a : Stack} (h0 : FineAt cs R mll s)
    (hwf : Dict.WF (some root) n) (hs : s.stack = a)
    (h1 : ∀ v key c created loaded, key.size = n → Dict.value (some root) key = some v.toCellRemaining →
      dictDeleteWithLoads (some root) key = .ok (some v, some c, created, loaded) → Dict.WF (some c) n →
      ∀ g lc ll ck k, k < fuel → P (VmState.runWith execInstr k
        (onward { s with stack := (((a.push (.cell c)).push (if byRef then .cell (v.cell.refs[v.refPos]!) else .slice v)).push
          (if intKey then .int (.num (if invertFirst then bitsToIntSignedTwos key else Int.ofNat (bitsToNat key)))
            else .slice (Slice.ofCell (Cell.mkOrdinary key #[])))).push (.int (.num (-1))) } g lc ll ck)))
    (h2 : ∀ v key created loaded, key.size = n → Dict.value (some root) key = some v.toCellRemaining →
      dictDeleteWithLoads (some root) key = .ok (some v, none, created, loaded) →
      ∀ g lc ll ck k, k < fuel → P (VmState.runWith execInstr k
        (onward { s with stack := (((a.push .null).push (if byRef then .cell (v.cell.refs[v.refPos]!) else .slice v)).push
          (if intKey then .int (.num (if invertFirst then bitsToIntSignedTwos key else Int.ofNat (bitsToNat key)))
            else .slice (Slice.ofCell (Cell.mkOrdinary key #[])))).push (.int (.num (-1))) } g lc ll ck))) :
    Fine P cs fuel R mll (ExceptT.run (DictTail.minMaxTail (some root) n fetchMax invertFirst true byRef intKey) s) := by
  subst hs
  refine Fine.steps (Steps.minMaxTail_wf hwf fetchMax invertFirst true byRef intKey) h0 ?_
  rintro b ⟨v, key, hk, hv, r, created, loaded, hdel, hwf', rfl⟩
  cases r with
  | some c => exact h1 v key c created loaded hk hv hdel hwf'
  | none => exact h2 v key created loaded hk hv hdel

end TvmLean.Framed
