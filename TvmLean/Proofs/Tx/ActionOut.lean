import TvmLean.Proofs.Tx.OutMsgs

/-!
# The action phase and its messages

`actionPhaseRun_out`: what the action phase leaves (`ActionOut`, TvmLean/Proofs/Tx/OutMsgs.lean), by the loops
of the phase as in `actionPhaseRun_spec` (TvmLean/Proofs/Tx/ActionPhase.lean), whose invariants it uses again;
that of the loop that runs the actions also follows the messages (`APInv3M`).
-/

namespace TvmLean.Tx

open TvmLean.Proofs.TxTac

open Lean Meta Elab Tactic in
/-- `tx_keeps h`: every hypothesis `∀ e acts m i, APKeeps e acts m (i + 1) t ap → ...` of the context (what an action keeps, `*_keeps`)
applied to `h _ : APKeeps ...`. -/
elab "tx_keeps " h:ident : tactic => do
  let mut again := true
  while again do
    again := false
    let g ← getMainGoal
    let d? ← g.withContext do
      for d in ← getLCtx do
        if d.isImplementationDetail || d.userName == h.getId then continue
        if let .forallE _ (.const ``Env _) (.forallE _ _ (.forallE _ _ (.forallE _ _ (.forallE _ k _ _) _) _) _) _ := (← instantiateMVars d.type) then
          if k.isAppOf ``APKeeps then return some d
      return none
    let some d := d? | break
    let hk ← g.withContext do
      let v ← elabTerm (← `($(← Term.exprToSyntax d.toExpr) _ _ _ _ ($h _))) none
      return (v, ← instantiateMVars (← inferType v))
    let (_, g') ← (← g.assert `hkeep hk.2 hk.1).intro1P
    replaceMainGoal [← g'.clear d.fvarId]
    again := true

/-- `m` is a message the action list `c5` sends in the environment `e` (`Sent`). -/
def SentBy (e : Env) (c5 m : Cell) : Prop := ∃ o : OutMsg, m = o.cell ∧ Sent e c5 o

/-- What the action phase leaves, with its messages: it failed, and the code, the data and the messages are
those before it; or the data is the committed `c4`, the code given by the `SETCODE`s of the action list
`c5`, and every message is one that a `SENDRAWMSG` action of `c5` sends. -/
def ActionOut (e : Env) (t₀ u : Tx) : Prop :=
  (u.newCode = t₀.newCode ∧ u.newData = t₀.newData ∧ u.outMsgs = t₀.outMsgs) ∨
    ∃ c5, t₀.computePhase.actions = some c5 ∧ u.newData = t₀.computePhase.newData ∧
      NewCode c5 t₀.newCode u.newCode ∧ ∀ m ∈ u.outMsgs, SentBy e c5 m

/-- The invariant of the loop that runs the actions (`APInv3`) with the messages. -/
def APInv3M (e : Env) (t₀ : Tx) (acts : Array (Option OutAction)) (m k : Nat) (b : APState3) : Prop :=
  APInv3 t₀ acts m k b ∧ APKeeps e acts m (m - k) b.2.2 b.2.1

theorem AO_fail {e : Env} {t₀ u : Tx} (hc : u.newCode = t₀.newCode) (hd : u.newData = t₀.newData)
    (ho : u.outMsgs = t₀.outMsgs) : ActionOut e t₀ u := Or.inl ⟨hc, hd, ho⟩

theorem AO_success {e : Env} {t₀ T u : Tx} {c5 : Cell} (hT : ActKeep t₀ T) (h5 : t₀.computePhase.actions = some c5)
    (hd : u.newData = T.computePhase.newData) (hnc : NewCode c5 t₀.newCode u.newCode)
    (ho : ∀ m ∈ u.outMsgs, SentBy e c5 m) : ActionOut e t₀ u :=
  Or.inr ⟨c5, h5, by rw [hd, hT.2.2.2.2.2.2.2.1], hnc, ho⟩

set_option maxHeartbeats 4000000 in
/-- **The action phase with its messages**: see `ActionOut`; `e` the environment the contract ran in. -/
theorem actionPhaseRun_out (e : Env) (t₀ : Tx) (sl : SizeLimits) (he : ActEnv e t₀) (hout : t₀.outMsgs = #[])
    (hv : t₀.msgBalanceRemaining ≤ e.value) (hb : t₀.balance ≤ e.balance) :
    OKe (OKo (ActionOut e t₀)) (t₀.actionPhaseRun sl) := by
  unfold Tx.actionPhaseRun
  tx_vcg
  rename_i lib c5 hc5
  refine OKe_forIn_range 257 _ _ _ _ (APInv1 c5) (fun b => ∃ r, b.1 = some r ∧ OKo (ActionOut e t₀) r) ?_ ?_ ?_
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
  refine OKe_forIn_range m _ _ _ _ (fun k b => APInv2 nds m k b ∧ b.2.2.outMsgs = #[] ∧
      b.2.2.remainingBalance = t₀.balance)
    (fun b => ∃ r, b.1 = some r ∧ OKo (ActionOut e t₀) r) ?_ ?_ ?_
  · tx_prep [ActionPhase.newCode, ActionPhase.outMsgs, ActionPhase.remainingBalance] [APInv2]; (try dsimp only at *); grind [getElem!_replicate_none]
  · tx_compact
    intro k b hk hI
    tx_vcg
    all_goals first
      | exact ⟨_, rfl, AO_fail rfl rfl rfl⟩
      | tx_solve
      | (tx_prep [ActionPhase.newCode, ActionPhase.outMsgs, ActionPhase.remainingBalance] [APInv2]; (try dsimp only at *)
         grind (splits := 30) [getElem!_set!_self, getElem!_set!_ne, size_set!])
  intro b hb
  tx_vcg
  rotate_left
  · tx_clear_values; tx_unfold [APInv2]; grind
  rename_i _ hfst
  have hA : p.1.size = m ∧ (∀ i < m, p.1[i]! = parseOutAction nds[i]!) ∧ p.2.newCode = none ∧ p.2.outMsgs = #[] ∧
      p.2.remainingBalance = t₀.balance := by
    tx_clear_values; tx_unfold [APInv2]; grind
  clear hb
  refine OKe_forIn_range m _ _ _ _ (APInv3M e t₀ p.1 m) (fun b => ∃ r, b.1 = some r ∧ OKo (ActionOut e t₀) r)
    ?_ ?_ ?_
  · obtain ⟨_, _, hc, ho, hr⟩ := hA
    refine ⟨?_, he, hout, hv, by rw [hr]; exact hb, fun j h1 h2 => absurd h2 (by omega), by rw [ho]; exact FromActs.empty _ _ _⟩
    tx_prep [ActionPhase.newCode] [APInv3, ActKeep, Tx.Fixed, Tx.AddrKeep]; (try dsimp only at *); grind [CodeSoFar.start]
  · tx_compact
    intro k b hk hI
    obtain ⟨hI, hM⟩ := hI
    have hM0 := hM
    -- the phase as each action finds it
    replace hM : ∀ r, APKeeps e p.1 m (m - 1 - k + 1) b.2.2 { b.2.1 with resultArg := r, needBounceOnFail := false } :=
      fun r => by
        have := hM.congr (ap' := { b.2.1 with resultArg := r, needBounceOnFail := false }) rfl rfl
        rwa [show m - k = m - 1 - k + 1 by omega] at this
    have hNone : p.1[m - 1 - k]! = none → APKeeps e p.1 m (m - (k + 1)) b.2.2 b.2.1 := fun h =>
      (show m - (k + 1) = m - 1 - k by omega) ▸ (hM 0).skip rfl rfl (fun _ _ h' => by rw [h] at h'; cases h')
    have hidx : m - (k + 1) = m - 1 - k := by omega
    have hout' : b.2.2.outMsgs = t₀.outMsgs := (hM 0).out.trans hout.symm
    tx_vcg
    all_goals try tx_specs [actionSetCode_spec, actionChangeLibrary_spec, actionReserve_spec, actionSendMsg_spec,
      actionSetCode_keeps, actionChangeLibrary_keeps, actionReserve_keeps, actionSendMsg_keeps]
    all_goals tx_keeps hM
    all_goals
      tx_prep [ActionPhase.newCode, ActionPhase.outMsgs, Tx.account, Tx.kind, Tx.cfg, Tx.gv, Tx.globalLibs,
        Tx.inMsgState, Tx.accStatus, Tx.newCode, Tx.newData, Tx.useMsgState, Tx.wasActivated, Tx.computePhase,
        Tx.myAddr, Tx.myAddrExact, Tx.newFixedPrefixLength, Tx.outMsgs]
        [APInv3M, APInv3, ActKeep, Tx.Fixed, Tx.AddrKeep, ActionOut, NewCode, OKo]
      (try dsimp only at *)
      grind [APKeeps.out, CodeSoFar.set, CodeSoFar.none', CodeSoFar.send, CodeSoFar.reserve, CodeSoFar.library]
  intro b hb
  rcases hbn : b.1 with _ | r
  · have h3 : APInv3M e t₀ p.1 m m b := by
      rcases hb with h | ⟨r, hr, _⟩
      · exact h
      · rw [hbn] at hr; cases hr
    obtain ⟨⟨_, hK, hN, hS⟩, hM⟩ := h3
    have hO : b.2.2.outMsgs = t₀.outMsgs := hM.out.trans hout.symm
    have hF := hM.sent
    obtain ⟨hNodes, hT, hTm⟩ := hL
    obtain ⟨_, hpa, _, _, _⟩ := hA
    have hN' : b.2.1.newCode = none → ∀ c, ¬ActionIn c5 (.setCode c) := by
      intro hn c hin
      rw [actionIn_iff hT hTm] at hin
      obtain ⟨i, hi, hp⟩ := hin
      exact hN hn i hi (by omega) c (by rw [hpa i hi, nodes_get hNodes (by omega)]; exact hp)
    have hS' : ∀ c, b.2.1.newCode = some c → Installs c5 c := by
      intro c hc
      obtain ⟨i, hi, hai, hlast⟩ := hS c hc
      have at' : ∀ j < m, parseOutAction (actionNode c5 j) = p.1[j]! := fun j hj => by
        rw [← nodes_get hNodes (by omega), ← hpa j hj]
      exact ⟨i, fun j hj => hT j (by omega), (at' i hi).trans hai, fun j hj c' => by
        rw [at' j (by omega)]; exact hlast j hj (by omega) c'⟩
    have hF' : ∀ x ∈ b.2.1.outMsgs, SentBy e c5 x := by
      intro x hx
      obtain ⟨i, hi, mode, msg, ha, o, hx', hs, hl⟩ := hF x hx
      refine ⟨o, hx', mode, msg, _, ⟨i, fun j hj => hT j (by omega), ?_, rfl⟩, hs, ?_⟩
      · rw [← nodes_get hNodes (by omega), ← hpa i hi]; exact ha
      · rintro mode' y ⟨j, hj, hp⟩ hm
        have at' : ∀ j, actionNode (actionNode c5 i).refs[0]! j = actionNode c5 (i + 1 + j) := by
          intro j
          induction j with
          | zero => rfl
          | succ j ih => show (actionNode _ j).refs[0]! = _; rw [ih]; rfl
        by_cases hlt : i + 1 + j < m
        · refine hl (i + 1 + j) (by omega) hlt mode' y ?_ hm
          rw [hpa _ hlt, nodes_get hNodes (by omega), ← at' j]; exact hp
        · exact absurd (by rw [at', show i + 1 + (m - (i + 1)) = m by omega]; exact hTm) (hj (m - (i + 1)) (by omega))
    clear hb hN hS hF hpa hNodes hT hTm hM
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
