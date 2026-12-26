import TvmLean.Proofs.Exec.FramedDict
import TvmLean.Proofs.Exec.Dict.Map
import TvmLean.Proofs.Exec.Spec.DictSet

/-!
# A lookup in a well-formed dictionary the run does not know, by its map

`DICT{I,U}GET` on any dictionary cell is framed (TvmLean/Proofs/Exec/FramedDict.lean): the value found is any
slice. For a dictionary known to be well-formed (`Dict.WF`, what an invariant says of a dictionary of the
data) the outcomes are those of its map: the value found is what `Dict.value` has under the key, and where
nothing is found it has nothing (`runWith_dictGetInt_value`).
-/

namespace TvmLean.Framed

/-- What `DICT{I,U}GET` leaves on the stack `s` under its arguments, by the map of the dictionary: the value of
the key and `-1`, or `0` if it has none (or the index is no key). -/
def DictOkValue (root : Cell) (idx : Int) (n : Nat) (unsigned : Bool) (s : Stack) (s' : Stack) : Prop :=
  (∃ v key, dictKeyBits? idx n unsigned = some key ∧ Dict.value (some root) key = some v.toCellRemaining ∧
      s' = (s.push (.slice v)).push (.int (.num (-1)))) ∨
    ((∀ key, dictKeyBits? idx n unsigned = some key → Dict.value (some root) key = none) ∧
      s' = s.push (.int (.num 0)))

/-- The tail of `DICTGET` on a well-formed dictionary, by its map. -/
theorem Steps.getTail_value (root : Cell) (key : BitString) {n : Nat} (hwf : Dict.WF (some root) n)
    (hk : key.size = n) :
    Steps (DictTail.getTail (some root) key false) (fun _ s s' =>
      (∃ v, Dict.value (some root) key = some v.toCellRemaining ∧ s' = (s.push (.slice v)).push (.int (.num (-1)))) ∨
        (Dict.value (some root) key = none ∧ s' = s.push (.int (.num 0)))) := by
  unfold DictTail.getTail
  simp only [VM.cellResolver, bind_assoc, pure_bind]
  refine Steps.mono (Steps.bind (Steps.registerCellLoad root) (fun _ => Steps.bind Steps.get
    (fun x => (?_ : Steps _ (fun _ s s' =>
      (∃ v, Dict.value (some root) key = some v.toCellRemaining ∧ s' = (s.push (.slice v)).push (.int (.num (-1)))) ∨
        (Dict.value (some root) key = none ∧ s' = s.push (.int (.num 0)))))))) ?_
  · have hr := DictMap.lookup_resolve _ (resolvesOrdinary_library x.libraries x.globalVersion x.librariesRefused) hwf hk
    split
    · rename_i e he
      have he2 : 2 ≤ e.toInt := by
        rcases dictLookupWithCells_err _ _ _ (resolverCellUnd_library _ _ _) e he with h | h <;> (subst h; decide)
      refine Steps.mono (Steps.bind Steps.get (fun _ => Steps.bind (Steps.forLoads _) (fun _ =>
        Steps.throw e he2 (fun _ s s' =>
          (∃ v, Dict.value (some root) key = some v.toCellRemaining ∧ s' = (s.push (.slice v)).push (.int (.num (-1)))) ∨
            (Dict.value (some root) key = none ∧ s' = s.push (.int (.num 0))))))) ?_
      rintro _ s s'' ⟨_, s1, h1, _, s2, h2, h3⟩
      rw [h1] at h2; rw [h2] at h3; exact h3
    · rename_i loaded hl
      rw [hr] at hl
      have hv : Dict.value (some root) key = none := by simp [Dict.value, Dict.get, hl]
      refine Steps.mono (Steps.bind (Steps.forLoads _) (fun _ => Steps.push (.int (.num 0)))) ?_
      rintro _ s s'' ⟨_, s1, h1, h2⟩
      exact Or.inr ⟨hv, by rw [h2, h1]⟩
    · rename_i v loaded hl
      rw [hr] at hl
      have hv : Dict.value (some root) key = some v.toCellRemaining := by simp [Dict.value, Dict.get, hl]
      simp only [Bool.false_eq_true, if_false]
      refine Steps.mono (Steps.bind (Steps.forLoads _) (fun _ => Steps.bind (Steps.push _)
        (fun _ => Steps.push (.int (.num (-1)))))) ?_
      rintro _ s s'' ⟨_, s1, h1, _, s2, h2, h3⟩
      exact Or.inl ⟨_, hv, by rw [h3, h2, h1]⟩
  · rintro _ s s'' ⟨_, s1, h1, _, s2, h2, h3⟩
    rw [h1] at h2; rw [h2] at h3; exact h3

/-- **`DICT{I,U}GET` on a well-formed dictionary is framed, by its map.** -/
theorem dictGetInt_framed_value (st : VmState) (s : Stack) (idx : Int) (root : Cell) (n : Int) (unsigned : Bool)
    (hwf : Dict.WF (some root) n.toNat)
    (hs : st.stack = ((s.push (.int (.num idx))).push (.cell root)).push (.int (.num n))) :
    ExecFramed (.dictGet true unsigned false) (DictOkValue root idx n.toNat unsigned s) st := by
  have e := run_dictGetInt st s idx root n unsigned hs
  have hframe : ∀ s0, Frame st { st with stack := s0 } := fun _ => rfl
  split at e
  · split at e
    · rename_i hk
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e]
      · exact hframe _
      · exact fun _ => Or.inr ⟨fun key h => by (rw [hk] at h; cases h), rfl⟩
      · intro e' h; cases h
      · exact fun _ => rfl
    · rename_i key hk
      obtain ⟨g1, g2, g3, g4⟩ := Steps.getTail_value root key hwf (dictKeyBits?_size hk) { st with stack := s }
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e]
      · exact (hframe s).trans g1
      · intro h
        rcases g2 () h with ⟨v, hv, h'⟩ | ⟨hv, h'⟩
        · exact Or.inl ⟨v, key, hk, hv, h'⟩
        · exact Or.inr ⟨fun key' hk' => by (rw [hk] at hk'; cases hk'; exact hv), h'⟩
      · exact g3
      · exact g4
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e]
    · exact hframe _
    · intro h; cases h
    · intro e' h; cases h; decide
    · exact fun _ => rfl

/-- **A run from `DICT{I,U}GET` on a well-formed dictionary** (`runWith_dictGetInt` with what the map of the
dictionary says of the value found, or of none found). -/
theorem runWith_dictGetInt_value {st : VmState} {code rest : Slice} {s : Stack} {idx : Int} {root : Cell} {n : Int}
    {unsigned : Bool} (hwf : Dict.WF (some root) n.toNat)
    (hcc : st.cc = .plain code) (hcp : st.cp = 0) (hbits : code.bitsRemaining ≠ 0)
    (hver : cp0RequiredVersion code.opcode24 ≤ st.globalVersion)
    (hdec : ∃ k, decodeCp0WithBits code = .ok (.dictGet true unsigned false, k, rest))
    (hchain : st.chainJumps < freeNestedContJump) (hc2 : st.regs.c2 = .excQuit)
    (hcom : st.cstate.committed = false) (hr : st.librariesRefused = #[]) (hm : st.librariesMissed = #[])
    (hs : st.stack = ((s.push (.int (.num idx))).push (.cell root)).push (.int (.num n)))
    (P : StepResult → Prop) (hP : ∀ r : StepResult, r.state.cstate.committed = false → P r) (fuel : Nat)
    (hfound : ∀ (v : Slice) (key : BitString), dictKeyBits? idx n.toNat unsigned = some key →
      Dict.value (some root) key = some v.toCellRemaining → ∀ g lc ll k, k < fuel →
      P (VmState.runWith execInstr k (after st rest ((s.push (.slice v)).push (.int (.num (-1)))) g lc ll)))
    (hnone : (∀ key, dictKeyBits? idx n.toNat unsigned = some key → Dict.value (some root) key = none) →
      ∀ g lc ll k, k < fuel →
      P (VmState.runWith execInstr k (after st rest (s.push (.int (.num 0))) g lc ll))) :
    P (VmState.runWith execInstr fuel st) :=
  runWith_framed (Ok := DictOkValue root idx n.toNat unsigned s)
    ⟨hcc, hcp, hbits, hver, hdec, hchain, hc2, hcom,
      fun st0 h1 _ => dictGetInt_framed_value st0 s idx root n unsigned hwf (h1.trans hs)⟩ hr hm P hP fuel
    (fun s' g lc ll k hk h => by
      rcases h with ⟨v, key, h1, h2, rfl⟩ | ⟨h1, rfl⟩
      · exact hfound v key h1 h2 g lc ll k hk
      · exact hnone h1 g lc ll k hk)

end TvmLean.Framed
