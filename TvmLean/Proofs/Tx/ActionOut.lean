import TvmLean.Proofs.Tx.OutMsgs

/-!
# The action phase and its messages

`actionPhaseRun_out`: what the action phase leaves (`ActionOut`, TvmLean/Proofs/Tx/OutMsgs.lean), by the loops
of the phase as in `actionPhaseRun_spec` (TvmLean/Proofs/Tx/ActionPhase.lean), whose invariants it uses again;
that of the loop that runs the actions also follows the messages (`APInv3M`).
-/

namespace TvmLean.Tx

open TvmLean.Proofs.TxTac

/-- The messages sent so far come from the actions `acts` (at most `m`). -/
def FromActs (acts : Array (Option OutAction)) (m : Nat) (o : Array Cell) : Prop :=
  ∀ x ∈ o, ∃ i < m, ∃ mode msg, acts[i]! = some (.sendMsg mode msg) ∧ SentAs msg x

theorem FromActs.empty (acts : Array (Option OutAction)) (m : Nat) : FromActs acts m #[] :=
  fun x hx => absurd hx (Array.not_mem_empty x)

theorem FromActs.adds {acts : Array (Option OutAction)} {m i mode : Nat} {msg : Cell} {o o' : Array Cell}
    (h : FromActs acts m o) (hi : i < m) (ha : acts[i]! = some (.sendMsg mode msg)) (hn : Adds o (SentAs msg) o') :
    FromActs acts m o' := by
  intro x hx
  rcases hn x hx with h' | h'
  · exact h x h'
  · exact ⟨i, hi, mode, msg, ha, h'⟩

/-- `try_action_set_code` sends nothing. -/
theorem actionSetCode_out (t : Tx) (ap : ActionPhase) (code : Cell) :
    OKp (fun r : Int × ActionPhase => r.2.outMsgs = ap.outMsgs) (t.actionSetCode ap code) := rfl

/-- The invariant of the loop that runs the actions (`APInv3`) with the messages. -/
def APInv3M (t₀ : Tx) (acts : Array (Option OutAction)) (m k : Nat) (b : APState3) : Prop :=
  APInv3 t₀ acts m k b ∧ b.2.2.outMsgs = t₀.outMsgs ∧ FromActs acts m b.2.1.outMsgs

theorem AO_fail {t₀ u : Tx} (hc : u.newCode = t₀.newCode) (hd : u.newData = t₀.newData)
    (ho : u.outMsgs = t₀.outMsgs) : ActionOut t₀ u := Or.inl ⟨hc, hd, ho⟩

theorem AO_success {t₀ T u : Tx} {c5 : Cell} (hT : ActKeep t₀ T) (h5 : t₀.computePhase.actions = some c5)
    (hd : u.newData = T.computePhase.newData) (hnc : NewCode c5 t₀.newCode u.newCode)
    (ho : ∀ m ∈ u.outMsgs, SentBy c5 m) : ActionOut t₀ u :=
  Or.inr ⟨c5, h5, by rw [hd, hT.2.2.2.2.2.2.2.1], hnc, ho⟩

set_option maxHeartbeats 4000000 in
/-- **The action phase with its messages**: see `ActionOut`. -/
theorem actionPhaseRun_out (t₀ : Tx) (sl : SizeLimits) :
    OKe (OKo (ActionOut t₀)) (t₀.actionPhaseRun sl) := by
  unfold Tx.actionPhaseRun
  tx_vcg
  rename_i lib c5 hc5
  refine OKe_forIn_range 257 _ _ _ _ (APInv1 c5) (fun b => ∃ r, b.1 = some r ∧ OKo (ActionOut t₀) r) ?_ ?_ ?_
  · tx_clear_values; tx_unfold [APInv1, Terminal]; (try dsimp only at *); grind [NodesOK_zero, actionNode_zero]
  · tx_compact
    intro i b hi hI
    tx_vcg
    all_goals first
      | exact ⟨_, rfl, AO_fail rfl rfl rfl⟩
      | tx_solve
      | (tx_clear_values; tx_unfold [APInv1, Terminal]; (try dsimp only at *); grind [NodesOK_push, actionNode_succ])
  intro b hb
  tx_vcg
  rotate_left
  · tx_clear_values; tx_unfold [APInv1]; grind
  rename_i _ dn ls m nds hsnd _ hfst
  have hL : NodesOK c5 nds (m + 1) ∧ (∀ j < m, ¬Terminal (actionNode c5 j)) ∧ Terminal (actionNode c5 m) := by
    tx_clear_values; tx_unfold [APInv1]; grind
  clear hb
  refine OKe_forIn_range m _ _ _ _ (fun k b => APInv2 nds m k b ∧ b.2.2.outMsgs = #[])
    (fun b => ∃ r, b.1 = some r ∧ OKo (ActionOut t₀) r) ?_ ?_ ?_
  · tx_prep [ActionPhase.newCode, ActionPhase.outMsgs] [APInv2]; (try dsimp only at *); grind [getElem!_replicate_none]
  · tx_compact
    intro k b hk hI
    tx_vcg
    all_goals first
      | exact ⟨_, rfl, AO_fail rfl rfl rfl⟩
      | tx_solve
      | (tx_prep [ActionPhase.newCode, ActionPhase.outMsgs] [APInv2]; (try dsimp only at *); grind [getElem!_set!_self, getElem!_set!_ne, size_set!])
  intro b hb
  tx_vcg
  rotate_left
  · tx_clear_values; tx_unfold [APInv2]; grind
  rename_i _ hfst
  have hA : p.1.size = m ∧ (∀ i < m, p.1[i]! = parseOutAction nds[i]!) ∧ p.2.newCode = none ∧ p.2.outMsgs = #[] := by
    tx_clear_values; tx_unfold [APInv2]; grind
  clear hb
  refine OKe_forIn_range m _ _ _ _ (APInv3M t₀ p.1 m) (fun b => ∃ r, b.1 = some r ∧ OKo (ActionOut t₀) r)
    ?_ ?_ ?_
  · obtain ⟨_, _, hc, ho⟩ := hA
    refine ⟨?_, rfl, by rw [ho]; exact FromActs.empty _ _⟩
    tx_prep [ActionPhase.newCode] [APInv3, ActKeep, Tx.Fixed, Tx.AddrKeep]; (try dsimp only at *); grind
  · tx_compact
    intro k b hk hI
    obtain ⟨hI, hO, hF⟩ := hI
    tx_vcg
    all_goals try tx_specs [actionSetCode_spec, actionChangeLibrary_spec, actionReserve_spec, actionSendMsg_spec,
      actionSetCode_out, actionChangeLibrary_out, actionReserve_out, actionSendMsg_out]
    all_goals
      tx_prep [ActionPhase.newCode, ActionPhase.outMsgs, Tx.account, Tx.kind, Tx.cfg, Tx.gv, Tx.globalLibs,
        Tx.inMsgState, Tx.accStatus, Tx.newCode, Tx.newData, Tx.useMsgState, Tx.wasActivated, Tx.computePhase,
        Tx.myAddr, Tx.myAddrExact, Tx.newFixedPrefixLength, Tx.outMsgs]
        [APInv3M, APInv3, ActKeep, Tx.Fixed, Tx.AddrKeep, ActionOut, NewCode, OKo]
      (try dsimp only at *)
      try grind [FromActs.adds]
  intro b hb
  rcases hbn : b.1 with _ | r
  · have h3 : APInv3M t₀ p.1 m m b := by
      rcases hb with h | ⟨r, hr, _⟩
      · exact h
      · rw [hbn] at hr; cases hr
    obtain ⟨⟨_, hK, hN, hS⟩, hO, hF⟩ := h3
    obtain ⟨hNodes, hT, hTm⟩ := hL
    obtain ⟨_, hpa, _, _⟩ := hA
    have hN' : b.2.1.newCode = none → ∀ c, ¬ActionIn c5 (.setCode c) := by
      intro hn c hin
      rw [actionIn_iff hT hTm] at hin
      obtain ⟨i, hi, hp⟩ := hin
      exact hN hn i hi (by omega) c (by rw [hpa i hi, nodes_get hNodes (by omega)]; exact hp)
    have hS' : ∀ c, b.2.1.newCode = some c → ActionIn c5 (.setCode c) := by
      intro c hc
      obtain ⟨i, hi, hai⟩ := hS c hc
      rw [actionIn_iff hT hTm]
      exact ⟨i, hi, by rw [← nodes_get hNodes (by omega), ← hpa i hi]; exact hai⟩
    have hF' : ∀ x ∈ b.2.1.outMsgs, SentBy c5 x := by
      intro x hx
      obtain ⟨i, hi, mode, msg, ha, hs⟩ := hF x hx
      refine ⟨mode, msg, ?_, hs⟩
      rw [actionIn_iff hT hTm]
      exact ⟨i, hi, by rw [← nodes_get hNodes (by omega), ← hpa i hi]; exact ha⟩
    clear hb hN hS hF hpa hNodes hT hTm
    tx_vcg
    all_goals first
      | exact AO_fail rfl rfl hO
      | exact AO_success hK hc5 rfl (NewCode_some (hS' _ ‹_›)) hF'
      | exact AO_success hK hc5 rfl (NewCode_none hK.2.2.2.2.2.1 (hN' ‹_›)) hF'
      | exact AO_success hK hc5 rfl (NewCode_none hK.2.2.2.2.2.1 (hN' (none_of_forall ‹_›))) hF'
  · rcases hb with h | ⟨r', hr', hok⟩
    · exact absurd (hbn.symm.trans h.1.1) (by simp)
    · rw [hbn] at hr'
      cases hr'
      simp only
      exact hok

end TvmLean.Tx
