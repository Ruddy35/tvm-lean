import TvmLean.Proofs.Check.MapsTo
import TvmLean.Proofs.Check.Tactic
import TvmLean.Proofs.Check.InMsg
import TvmLean.Proofs.Tx.Rules

/-!
# The map of a contract over the transactions

`tools/contract-map` maps the runs of a contract by kind (an external message, an internal message,
tick-tock; global version from 4 and below). A map is stated over the environment of the run (`Env`,
TvmLean/Proofs/Tx/Env.lean): what the transaction gives the contract, so that "the sender" and "the value" in it are
`e.sender` and `e.value` of the message, and its `c7` the parameters of that environment (`Env.Params`).

* `RunsMap C P K G Q`: every run of `C` in an environment of a kind in `K` and a global version in `G`, from data
  satisfying `P`, that commits is one of `Q`: the statement of each of the six maps;
* `OnMap`: the six maps as one, by the kind and the global version of the environment;
* `ran_on_map`: every committed run of the compute phase in an environment (`Tx.RanIn`) is on it;
* `EmulateRun.on_map`, `TickTockRun.on_map`: so is what took effect in a transaction, in the environment
  computed from its inputs (`msgEnv`, `tickTockEnv`): a transaction of an account with the code `C` and data satisfying `P`
  leaves the account and sends nothing but a bounce (`Untouched`), or its new data, code and messages are those of a path.
-/

namespace TvmLean.Check

open TvmLean.Tx

/-- A map: the runs of a contract as a predicate of the environment, the data before, the parameters `c7[0]`, the exit
code, the data and the action list committed. -/
abbrev MapOf := Env → Option Cell → Array Value → Int → Cell → Cell → Prop

/-- Every run of `code` in an environment of a kind in `K` and a global version in `G`, from data satisfying `P`, for any
gas limits, libraries, limits, loaded cells and number of steps, that commits is one of `Q`. -/
def RunsMap (code : Cell) (P : Option Cell → Prop) (K : MsgKind → Prop) (G : Nat → Prop) (Q : MapOf) : Prop :=
  ∀ e : Env, K e.kind → e.WF → G e.gv → ∀ data : Option Cell, P data →
    ∀ params : Array Value, e.Params code params →
    ∀ (gl gm gc : Int) (libs : Array Cell) (mdd : Nat) (mll : Option Nat) (lc : Array (Array UInt8)) (fuel : Nat),
      MapsTo Kept.nil (Q e data params) (VmState.runWith execInstr fuel
        (start code (data.getD Cell.empty) e.stack (.tuple params) gl gm gc e.gv libs mdd mll lc))

/-- Tick-tock (`RunsMap`). -/
def IsTickTock (k : MsgKind) : Prop := k = .tick ∨ k = .tock

/-- The parameters of a tock transaction are those of a tick transaction (the two differ in the stack). -/
theorem _root_.TvmLean.Tx.Env.Params.tick {e : Env} {code : Cell} {params : Array Value} (h : e.Params code params)
    (he : e.kind = .tock) : ({ e with kind := .tick } : Env).Params code params := by
  have hv : e.inMsgParams = ({ e with kind := .tick } : Env).inMsgParams := by unfold Env.inMsgParams; rw [he]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun h => hv ▸ h12 h, h13⟩

/-- The six maps of a contract as one: by the kind of the transaction and the global version (from 4, below 4). -/
def OnMap (ext extOld int intOld tt ttOld : MapOf) : MapOf := fun e =>
  match e.kind with
  | .external => if 4 ≤ e.gv then ext e else extOld e
  | .internal => if 4 ≤ e.gv then int e else intOld e
  | .tick | .tock => if 4 ≤ e.gv then tt e else ttOld e

/-- **Completeness of the map of a contract.** Every committed run of the compute phase in an environment, from data
satisfying `P`, is on a path of the map of its kind. -/
theorem ran_on_map {C : Cell} {P : Option Cell → Prop} {ext extOld int intOld tt ttOld : MapOf} (hC : C.special = false)
    (hext : RunsMap C P (· = .external) (4 ≤ ·) ext) (hextOld : RunsMap C P (· = .external) (· < 4) extOld)
    (hint : RunsMap C P (· = .internal) (4 ≤ ·) int) (hintOld : RunsMap C P (· = .internal) (· < 4) intOld)
    (htt : RunsMap C P IsTickTock (4 ≤ ·) tt) (httOld : RunsMap C P IsTickTock (· < 4) ttOld) :
    ∀ e data c4 c5, e.WF → P data → RanIn e C data c4 c5 →
      ∃ params exit, e.Params C params ∧ OnMap ext extOld int intOld tt ttOld e data params exit c4 c5 := by
  intro e data c4 c5 hwf hP hr
  obtain ⟨st, ⟨gv, libs, stack, c7, gl, gm, gc, mdd, mll, -, rfl⟩, ⟨hs, ⟨params, hc7, hpar⟩, hgv⟩, hcomm, -,
    rfl, rfl, -⟩ := hr
  replace hs : stack = e.stack := hs
  replace hgv : gv = e.gv := hgv
  replace hc7 : c7 = .tuple params := by
    have h : (#[c7] : Array Value) = #[.tuple params] := hc7
    exact (List.cons.inj (congrArg Array.toList h)).1
  subst hs hgv hc7
  rw [convertCodeCell_ordinary C e.gv libs hC] at hcomm ⊢
  have hst : ({ computePhaseInit C (data.getD Cell.empty) e.stack #[.tuple params] gl gm gc e.gv with
      libraries := libs, maxDataDepth := mdd, maxLibraryLoads := mll } : VmState) =
      start C (data.getD Cell.empty) e.stack (.tuple params) gl gm gc e.gv libs mdd mll #[] := rfl
  rw [hst, vmFinal_eq] at hcomm ⊢
  have hk : ∀ fuel, MapsTo Kept.nil (OnMap ext extOld int intOld tt ttOld e data params) (VmState.runWith execInstr fuel
      (start C (data.getD Cell.empty) e.stack (.tuple params) gl gm gc e.gv libs mdd mll #[])) := by
    intro fuel
    unfold OnMap
    by_cases hv : 4 ≤ e.gv
    · cases hk : e.kind <;> simp only [hv, if_true]
      · exact hext e hk hwf hv data hP params hpar gl gm gc libs mdd mll #[] fuel
      · exact hint e hk hwf hv data hP params hpar gl gm gc libs mdd mll #[] fuel
      · exact htt e (Or.inl hk) hwf hv data hP params hpar gl gm gc libs mdd mll #[] fuel
      · exact htt e (Or.inr hk) hwf hv data hP params hpar gl gm gc libs mdd mll #[] fuel
    · have hv' : e.gv < 4 := by omega
      cases hk : e.kind <;> simp only [hv, if_false]
      · exact hextOld e hk hwf hv' data hP params hpar gl gm gc libs mdd mll #[] fuel
      · exact hintOld e hk hwf hv' data hP params hpar gl gm gc libs mdd mll #[] fuel
      · exact httOld e (Or.inl hk) hwf hv' data hP params hpar gl gm gc libs mdd mll #[] fuel
      · exact httOld e (Or.inr hk) hwf hv' data hP params hpar gl gm gc libs mdd mll #[] fuel
  exact ⟨params, _, hpar, hk _ hcomm⟩

/-- The statement of `ran_on_map`: `M` has every committed run of `C` from data satisfying `P`. -/
def Complete (C : Cell) (P : Option Cell → Prop) (M : MapOf) : Prop :=
  ∀ e data c4 c5, e.WF → P data → RanIn e C data c4 c5 →
    ∃ params exit, e.Params C params ∧ M e data params exit c4 c5

/-- What took effect in a transaction from `t₀` to `tf` in the environment `e` is on the map `M` of the code `C`: no
committed run did (`Untouched`: the account as it was, nothing sent but a bounce), or one of the account's code did, and if
that code is `C` and the data satisfied `P`, the new data `c4` and the action list `c5`, which gave the messages sent and
the new code, are those of a path of `M`. -/
def TxOnMap (C : Cell) (P : Option Cell → Prop) (M : MapOf) (e : Env) (t₀ tf : Tx) : Prop :=
  Untouched t₀ tf ∨ ∃ code data c4 c5, TookEffect .any e code data c4 c5 t₀ tf ∧
    (code = C → P data → ∃ params exit, e.Params C params ∧ M e data params exit c4 c5)

theorem Complete.tx {C : Cell} {P : Option Cell → Prop} {M : MapOf} (h : Complete C P M) {e : Env} {t₀ tf : Tx}
    (ht : Untouched t₀ tf ∨ ∃ code data c4 c5, TookEffect .any e code data c4 c5 t₀ tf) : TxOnMap C P M e t₀ tf := by
  refine ht.imp id fun ⟨code, data, c4, c5, ht⟩ => ⟨code, data, c4, c5, ht, ?_⟩
  rintro rfl hP
  exact h e data c4 c5 ht.1 hP ht.2.2.1

variable {C : Cell} {P : Option Cell → Prop} {M : MapOf} {configRoot sa : Cell} {now lt : Nat} {seed : BitString}
  {libs : Option Cell} {tf : Tx} {sl : SizeLimits} {prevBlocks : Value} {cfg : Config}

/-- **An ordinary transaction is on the map** of the account's code, in the environment of its inputs. -/
theorem Complete.emulate {inMsg : Cell} (h : Complete C P M) (hcfg : configOf configRoot prevBlocks = some cfg)
    (hrun : EmulateRun cfg sa inMsg now lt seed libs tf sl) :
    ∃ e wc addr t₀, msgEnv configRoot sa inMsg now lt prevBlocks = some e ∧ StartsFrom sa cfg wc addr .ord t₀ ∧
      TxOnMap C P M e t₀ tf := by
  obtain ⟨e, wc, addr, t₀, he, hst, ht⟩ := hrun.txEffect hcfg (LibsOf.trivial _ _ _ _)
  exact ⟨e, wc, addr, t₀, he, hst, h.tx ht⟩

/-- **A tick or tock transaction is on the map** (`Complete.emulate`). -/
theorem Complete.tickTock {isTock : Bool} (h : Complete C P M) (hcfg : configOf configRoot prevBlocks = some cfg)
    (hrun : TickTockRun cfg sa isTock now lt seed libs tf sl) :
    ∃ e wc addr t₀, tickTockEnv configRoot sa isTock now lt prevBlocks = some e ∧
      StartsFrom sa cfg wc addr (if isTock then .tock else .tick) t₀ ∧ TxOnMap C P M e t₀ tf := by
  obtain ⟨e, wc, addr, t₀, he, hst, ht⟩ := hrun.txEffect hcfg (LibsOf.trivial _ _ _ _)
  exact ⟨e, wc, addr, t₀, he, hst, h.tx ht⟩

end TvmLean.Check
