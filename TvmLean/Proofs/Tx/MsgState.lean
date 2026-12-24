import TvmLean.Proofs.Tx.InputsProof
import TvmLean.Proofs.Tx.Induction

/-!
# The `StateInit` of the message of a transaction

A step of the inductions over transactions (`StepWith`, TvmLean/Proofs/Tx/Induction.lean) has two conditions on the state
`tf` the transaction ends in: what a deployment installs (`DeployOK`) and what the library collections are (`LibsOf`). Both
speak of the `StateInit` of the message as `tf` has it. `EmulateFinal.inMsgState`: it is the one of the message cell
(`readInMsg`), so for a given message the two are conditions on its cell: `EmulateFinal.deployOK`, `EmulateFinal.libsOf`.
-/

namespace TvmLean.Tx

open TvmLean.Proofs.TxTac

variable {configRoot sa inMsg : Cell} {now lt : Nat} {seed : BitString} {libs : Option Cell} {tf : Tx} {sl : SizeLimits}

/-- The `StateInit` a transaction ends with is that of its message. -/
theorem EmulateFinal.inMsgState (h : EmulateFinal configRoot sa inMsg now lt seed libs tf sl) :
    ∃ m, readInMsg inMsg = some m ∧ tf.inMsgState = m.init := by
  obtain ⟨cfg, wc, addr, addrBits, t0, pr, gas, fwd, t1, t2, t3, t4, _, _, hnew, hin, ⟨nc, hsc⟩, hc, ha, hb⟩ := h
  have hstart := OKe_of (newTx_spec cfg sa inMsg .ord wc addr addrBits lt now libs) hnew
  obtain ⟨_, _, _, _, _, _, hu0, hw0, _, hs0, _, _, _⟩ := hstart
  obtain ⟨a, ha', hpr, hfwd, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20,
    n21, n22, n23, n24⟩ := OKe_of (newTx_funds cfg sa inMsg .ord wc addr addrBits lt now libs) hnew
  dsimp only at hpr hfwd n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24
  have hwc := OKo_of (unpack_wc sa wc addr _) ha'
  obtain ⟨m, hm, _, l1, l2, l3, l4, l5, l6, l7, l8, _⟩ :=
    OKe_of (OKo_of (unpackInputMsg_funds t0 sl fwd n19 n20 n12 n13 (by rw [n2, n1])
      (by rw [n1, n6]; exact hwc ▸ hfwd)) hin) rfl
  rw [n5] at hm
  have ⟨_, ⟨_, _, _, _, u1, w1, _⟩, cp1, _⟩ := OKe_of (OKo_of (unpackInputMsg_spec t0 sl fwd) hin) rfl
  have ⟨⟨_, i2, cp2, _⟩, _, _, u2, w2, _⟩ := StorageCredit.spec hsc
  have h3 := (OKo_of (OKe_of (computePhaseRun_spec t2 gas sl seed (by rw [u2, u1, hu0]) (by rw [w2, w1, hw0])
    (by rw [cp2, cp1, hs0])) hc) rfl).2.1
  have h4 : t4.inMsgState = t3.inMsgState := by
    rcases ha with ⟨_, hap⟩ | ⟨_, rfl⟩
    · exact (OKo_of (OKe_of (actionPhaseRun_spec t3 sl) hap) rfl).2.2.1
    · rfl
  have h5 : tf.inMsgState = t4.inMsgState := by
    rcases hb with rfl | hb
    · rfl
    · exact (OKo_of (OKe_of (bouncePhaseRun_spec t4) hb) rfl).1.2.1
  exact ⟨m, hm, by rw [h5, h4, h3, i2, l8]⟩

/-- A transaction deploys only what `Init` allows if the `StateInit` of its message is. -/
theorem EmulateFinal.deployOK (h : EmulateFinal configRoot sa inMsg now lt seed libs tf sl) {Init : Cell → Prop}
    (hm : ∀ m c, readInMsg inMsg = some m → m.init = some c → Init c) : DeployOK Init tf := by
  obtain ⟨m, h1, h2⟩ := h.inMsgState
  exact fun c hc _ => hm m c h1 (h2.symm.trans hc)

/-- A transaction satisfies `Lib` if the global version, the public libraries, the account's own and those of the `StateInit`
of its message do. -/
theorem EmulateFinal.libsOf (h : EmulateFinal configRoot sa inMsg now lt seed libs tf sl) {Lib : LibCond}
    (hver : ∀ cfg, Config.decode configRoot = some cfg → Lib.ver cfg.globalVersion) (hpub : ∀ l, libs = some l → Lib.lib l)
    (hown : ∀ wc addr sp a l, Account.unpack sa wc addr sp = some a → a.library = some l → Lib.lib l)
    (hmsg : ∀ m c si l, readInMsg inMsg = some m → m.init = some c → Reader.runExact Account.Reader.stateInit c = some si →
      si.library = some l → Lib.lib l) : LibsOf Lib configRoot sa libs tf := by
  obtain ⟨m, h1, h2⟩ := h.inMsgState
  refine ⟨hver, hpub, hown, fun si l hsi hl => ?_⟩
  unfold msgStateInit? at hsi
  cases hc : tf.inMsgState with
  | none => rw [hc] at hsi; cases hsi
  | some c => rw [hc] at hsi; exact hmsg m c si l h1 (h2.symm.trans hc) hsi hl

end TvmLean.Tx
