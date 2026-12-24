import TvmLean.Proofs.Tx.Rules

/-!
# Rules on the transactions of one kind

`KeepsRule` (TvmLean/Proofs/Tx/Rules.lean) is about every committed run of a code; to say it of all reachable states every kind of
transaction has to be followed. `KeepsRuleFor k` is about the runs of the kinds `k` only (external messages, internal ones),
and gives what it can: `Good.emulate_obeys_for`, one transaction with a message of such a kind, from any state in which the
account has the code and data satisfying the invariant, obeys the rule. With an invariant that any data satisfies this is
every such state; nothing is said of the states other kinds of transaction lead to.
-/

namespace TvmLean.Tx

open TvmLean.Proofs.TxTac

/-- The obligation of an invariant and a rule (`KeepsRuleWith`) for the runs of the kinds `k`. -/
def KeepsRuleForWith (Lib : LibCond) (k : MsgKind → Prop) (C : Cell) (P : Option Cell → Prop) (K : Env → Cell → Prop)
    (R : Env → Cell → Cell → Cell → Prop) : Prop :=
  ∀ e data c4 c5, k e.kind → e.WF → P data → RanInWith Lib e C data c4 c5 →
    P (some c4) ∧ (∀ c, ActionIn c5 (.setCode c) → K e c) ∧ R e (data.getD Cell.empty) c4 c5

/-- `KeepsRuleForWith` with any libraries. -/
abbrev KeepsRuleFor : (MsgKind → Prop) → Cell → (Option Cell → Prop) → (Env → Cell → Prop) → (Env → Cell → Cell → Cell → Prop) →
    Prop := KeepsRuleForWith .any

theorem KeepsRuleForWith.all {Lib : LibCond} {C : Cell} {P : Option Cell → Prop} {K : Env → Cell → Prop} {R : Env → Cell → Cell → Cell → Prop}
    (h : KeepsRuleForWith Lib (fun _ => True) C P K R) : KeepsRuleWith Lib C P K R :=
  fun e data c4 c5 hwf hp hran => h e data c4 c5 trivial hwf hp hran

/-- One transaction whose runs, in its environment `e`, keep the invariant and satisfy the rule obeys it (`obeys_of_txEffect`). -/
theorem obeys_of_run {Lib : LibCond} {C : Cell} {P : Option Cell → Prop} {K : Env → Cell → Prop} {R : Env → Cell → Cell → Cell → Prop}
    {Init : Cell → Prop} {t₀ tf : Tx} {e : Env}
    (hrun : ∀ data c4 c5, e.WF → P data → RanInWith Lib e C data c4 c5 →
      P (some c4) ∧ (∀ c, ActionIn c5 (.setCode c) → K e c) ∧ R e (data.getD Cell.empty) c4 c5)
    (h0 : t₀.accStatus = .active → t₀.newCode = some C ∧ P t₀.newData) (hdep : DeployOK Init tf)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data)
    (h : Untouched t₀ tf ∨ ∃ code data c4 c5, TookEffect Lib e code data c4 c5 t₀ tf) : Obeys C P K R e t₀ tf := by
  rcases h with h | ⟨code, data, c4, c5, hwf, hsrc, hran, hd, hnc, hsend⟩
  · exact Or.inl h
  · obtain ⟨hcode, hp⟩ := hsrc.inv (Inv := fun code data => code = some C ∧ P data) h0 hdep hdeploy
    cases hcode
    obtain ⟨h4, hk, hr⟩ := hrun data c4 c5 hwf hp hran
    refine Or.inr ⟨data, c4, c5, hp, hsrc, hran.ranIn, ?_, hd, h4, hsend, hr⟩
    rcases hnc with ⟨h, _⟩ | ⟨c, h, hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨c, h, hk c hc⟩

/-- **One transaction of the kinds `k`** from a shard account whose active accounts have the code `C` and data satisfying `P`:
every ordinary transaction the model runs with a message of such a kind obeys the rule in the environment `e` of its inputs
(`Good.emulate_obeys` for some kinds only). -/
theorem Good.emulate_obeys_for {Lib : LibCond} {configRoot : Cell} {Init : Cell → Prop} {C : Cell} {P : Option Cell → Prop}
    {K : Env → Cell → Prop} {R : Env → Cell → Cell → Cell → Prop} {k : MsgKind → Prop} (hrun : KeepsRuleForWith Lib k C P K R)
    (hdeploy : ∀ c si, Init c → Reader.runExact Account.Reader.stateInit c = some si → si.code = some C ∧ P si.data)
    {sa : Cell} (hg : Good (CodeData C P) sa)
    {inMsg : Cell} {now lt : Nat} {seed : BitString} {libs : Option Cell} {prevBlocks : Value} {tx acc : Cell}
    (he : emulate configRoot sa inMsg now lt seed libs prevBlocks = .ok tx acc)
    (hdep : ∀ tf sl, EmulateFinal configRoot sa inMsg now lt seed libs tf sl → DeployOK Init tf)
    (hlib : ∀ tf sl, EmulateFinal configRoot sa inMsg now lt seed libs tf sl → LibsOf Lib configRoot sa libs tf) :
    ∃ e cfg wc addr t₀ tf sl t', msgEnv configRoot sa inMsg now lt prevBlocks = some e ∧
      configOf configRoot prevBlocks = some cfg ∧ StartsFrom sa cfg wc addr .ord t₀ ∧
      EmulateRun cfg sa inMsg now lt seed libs tf sl ∧ tf.computeState sl = some (t', acc) ∧
      (k e.kind → Obeys C P K R e t₀ tf) := by
  have h1 := emulate_run configRoot sa inMsg now lt seed libs prevBlocks
  unfold OKp at h1
  rw [he] at h1
  obtain ⟨cfg, tf, sl, t', hcfg, hcs, hf⟩ := h1
  obtain ⟨e, wc, addr, t₀, h2, h3, h4⟩ := hf.txEffect hcfg (hlib tf sl (hf.final hcfg))
  exact ⟨e, cfg, wc, addr, t₀, tf, sl, t', h2, hcfg, h3, hf, hcs, fun hk =>
    obeys_of_run (fun data c4 c5 => hrun e data c4 c5 hk) (h3.good hg) (hdep tf sl (hf.final hcfg)) hdeploy h4⟩

end TvmLean.Tx
