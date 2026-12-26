import TvmLean.Proofs.Engine.RulesMsg
import TvmLean.Proofs.Exec.Spec.SendMsg
import TvmLean.Proofs.Exec.FramedFees
import TvmLean.Proofs.Exec.FramedDictMinMax

/-!
# The engine: `SENDMSG`

The run of the handler is `Spec.sendMsg`: the fee, a number that is not computed, pushed and the message added to the actions. An exception it raises is a real one
(2 or more), so that it ends the run or goes to the handler: `Above`, a step of the handler after another as `sendMsg_end` (Exec/Spec/SendMsg.lean) goes.
-/

namespace TvmLean.Engine

open TvmLean Framed

/-- `m` raises only exceptions from 2 on. -/
def Above {α : Type} (m : VM α) : Prop := ∀ st e, (ExceptT.run m st).1 = .error e → 2 ≤ e.toInt

theorem Above.bind {α β : Type} {x : VM α} {f : α → VM β} (hx : Above x) (hf : ∀ a, Above (f a)) : Above (x >>= f) := by
  intro st e h
  rw [VM.run_bind] at h
  rcases hr : ExceptT.run x st with ⟨r, st1⟩
  rw [hr] at h
  cases r with
  | ok a => exact hf a st1 e (by simpa only [VM.bindRes_ok] using h)
  | error e' =>
    simp only [VM.bindRes_error] at h
    cases h
    exact hx st e (by rw [hr])

theorem above_pure {α : Type} (a : α) : Above (pure a : VM α) := fun _ _ h => by rw [VM.run_pure] at h; cases h
theorem above_throw {α : Type} (e : Excno) (h : 2 ≤ e.toInt) : Above (throw e : VM α) := fun _ _ h' => by rw [VM.run_throw] at h'; cases h'; exact h
theorem above_get : Above (get : VM VmState) := fun _ _ h => by rw [VM.run_get] at h; cases h
theorem Above.pure_bind {α β : Type} (a : α) {f : α → VM β} (hf : Above (f a)) : Above (pure a >>= f) := by
  intro st e h
  rw [VM.run_bind, VM.run_pure, VM.bindRes_ok] at h
  exact hf st e h
theorem Above.ite {α : Type} {c : Prop} [Decidable c] {a b : VM α} (ha : Above a) (hb : Above b) : Above (if c then a else b) := by
  split
  · exact ha
  · exact hb
theorem above_modify (f : VmState → VmState) : Above (modify f : VM Unit) := fun _ _ h => by rw [VM.run_modify] at h; cases h
theorem above_set (s : VmState) : Above (set s : VM Unit) := fun _ _ h => by rw [VM.run_set] at h; cases h

theorem Above.forIn_list {α β : Type} (l : List α) (init : β) {f : α → β → VM (ForInStep β)} (hf : ∀ a b, Above (f a b)) : Above (forIn l init f) := by
  induction l generalizing init with
  | nil => exact above_pure _
  | cons a l ih =>
    rw [List.forIn_cons]
    refine Above.bind (hf a init) fun r => ?_
    cases r with
    | done b => exact above_pure _
    | yield b => exact ih b
theorem Above.forIn_array {α β : Type} (a : Array α) (init : β) {f : α → β → VM (ForInStep β)} (hf : ∀ a b, Above (f a b)) : Above (forIn a init f) := by
  rw [← Array.forIn_toList]
  exact Above.forIn_list _ _ hf

/-- By the binds, `if`s and `match`es down to what raises nothing, or a real exception. -/
macro "above_auto" : tactic => `(tactic| repeat' (first
  | exact above_pure _
  | exact above_throw _ (by decide)
  | exact above_get
  | exact above_set _
  | exact above_modify _
  | apply_assumption
  | (refine Above.ite ?_ ?_)
  | (refine Above.bind ?_ fun _ => ?_)
  | split
  | dsimp only))

theorem above_registerCellLoad (c : Cell) : Above (VM.registerCellLoad c) := by unfold VM.registerCellLoad; above_auto
theorem above_registerCellLoadSpecial (c : Cell) : Above (VM.registerCellLoadSpecial c) := by unfold VM.registerCellLoadSpecial; above_auto
theorem above_loadCellSlice (c : Cell) : Above (VM.loadCellSlice c) := fun st => (loadCellSlice_frame c st).2.1
/-- The rest with a resolver that raises what a resolver raises. -/
theorem Above.resolver {β : Type} {f : (Cell → Except Excno Cell) → VM β} (hf : ∀ r, ResolverCellUnd r → Above (f r)) : Above (VM.cellResolver >>= f) := by
  intro st e h
  unfold VM.cellResolver at h
  simp only [VM.run_bind, VM.run_get, VM.bindRes_ok, VM.run_pure] at h
  exact hf _ (resolverCellUnd_library _ _ _) st e h
theorem above_config : Above VM.getUnpackedConfigTuple := by unfold VM.getUnpackedConfigTuple; above_auto
theorem above_countMsgCells (maxCells : Nat) (todo : Array Cell) (seen : Array (Array UInt8)) (cells bits : Nat) :
    Above (VM.countMsgCells maxCells todo seen cells bits) := by
  induction todo, seen, cells, bits using VM.countMsgCells.induct maxCells with
  | case1 todo seen cells bits h c todo' hsh hnew ih =>
    rw [VM.countMsgCells, dif_pos h]
    dsimp only at hnew ih ⊢
    rw [if_pos hnew]
    exact Above.bind (above_registerCellLoadSpecial _) fun _ => ih
  | case2 todo seen cells bits h c todo' hsh hnew ih =>
    rw [VM.countMsgCells, dif_pos h]
    dsimp only at hnew ih ⊢
    rw [if_neg hnew]
    exact ih
  | case3 todo seen cells bits h =>
    rw [VM.countMsgCells, dif_neg h]
    exact above_pure _

theorem above_checkUnderflow (n : Nat) : Above (VM.checkUnderflow n) := fun st e h => by
  rw [VM.run_checkUnderflow] at h; split at h <;> cases h; decide
theorem above_popInt : Above VM.popInt := fun st e h => by rw [VM.run_popInt] at h; split at h <;> (try split at h) <;> cases h <;> decide
theorem above_popCell : Above VM.popCell := fun st e h => by rw [VM.run_popCell] at h; split at h <;> (try split at h) <;> cases h <;> decide
theorem above_popNat (n : Nat) : Above (VM.popNatUpTo n) := by unfold VM.popNatUpTo; refine Above.bind above_popInt fun _ => ?_; above_auto
theorem above_newCell (r : Array Cell) : Above (VM.checkNewCellDepth r) := by unfold VM.checkNewCellDepth; above_auto
theorem above_pushInt (i : IntVal) : Above (VM.pushIntQuiet i false) := fun st e h => by
  rw [VM.run_pushIntQuiet] at h; split at h <;> (try split at h) <;> cases h; decide

/-- A jump to a join point (`h`), or a real exception. -/
macro "above_leaf " h:term : tactic => `(tactic|
  first
    | exact above_throw _ (by decide)
    | exact Above.bind (above_throw _ (by decide)) fun a => $h a
    | exact Above.pure_bind _ ($h _)
    | exact $h _)

set_option maxHeartbeats 4000000 in
theorem above_sendMsg (next : VM Unit) : Above (execInstrMsgSendMsg (.tonEnvOp .sendMsg) next) := by
  simp (config := { zeta := false }) only [execInstrMsgSendMsg]
  refine Above.bind (above_checkUnderflow _) fun _ => ?_
  refine Above.bind (above_popNat _) fun m => ?_
  dsimp (config := { zeta := false }) only
  extract_lets -underBinder +onlyGivenNames send mode jpA
  have hjpA : ∀ y, Above (jpA y) := ?jpA
  · clear_value jpA
    split <;> above_leaf hjpA
  -- the message and its parse
  intro y
  unfold jpA
  refine Above.bind above_popCell fun msg => ?_
  dsimp (config := { zeta := false }) only
  refine Above.bind (above_loadCellSlice _) fun _ => ?_
  extract_lets -underBinder +onlyGivenNames msgRoot getParam parseAddrWorkchain jpB
  have hgp : ∀ idx, Above (getParam idx) := by
    intro idx
    unfold getParam
    above_auto
  have hpaw : ∀ cs, Above (parseAddrWorkchain cs) := by
    intro cs
    unfold parseAddrWorkchain
    above_auto
  have hjpB : ∀ p, Above (jpB p) := ?jpB
  · clear_value jpB
    split <;> above_leaf hjpB
  -- its addresses
  intro parsedMsg
  unfold jpB
  refine Above.bind (hgp 8) fun _ => ?_
  extract_lets -underBinder +onlyGivenNames jpC
  have hjpC : ∀ myAddr, Above (jpC myAddr) := ?jpC
  · clear_value jpC
    split <;> above_leaf hjpC
  intro myAddr
  unfold jpC
  extract_lets -underBinder +onlyGivenNames jpV
  have hjpV : ∀ v, Above (jpV v) := ?jpV
  · clear_value jpV
    split <;> above_leaf hjpV
  intro msgValue
  unfold jpV
  refine Above.bind (hpaw myAddr) fun _ => ?_
  extract_lets -underBinder +onlyGivenNames jpD
  have hjpD : ∀ destWc, Above (jpD destWc) := ?jpD
  · clear_value jpD
    split
    · above_leaf hjpD
    · exact Above.bind (hpaw _) fun a => hjpD a
  -- the prices
  intro destWc
  unfold jpD
  extract_lets -underBinder +onlyGivenNames isMasterchain
  refine Above.bind above_get fun _ => ?_
  extract_lets -underBinder +onlyGivenNames gv jpE
  have hjpE : ∀ pricesCs, Above (jpE pricesCs) := ?jpE
  · clear_value jpE
    split
    · refine Above.bind above_config fun _ => ?_
      extract_lets -underBinder +onlyGivenNames pricesIdx
      split <;> above_leaf hjpE
    · refine Above.bind (hgp 9) fun _ => ?_
      extract_lets -underBinder +onlyGivenNames configRoot keyBits
      refine Above.resolver fun _ hres => ?_
      extract_lets -underBinder +onlyGivenNames jpE'
      have hjpE' : ∀ p, Above (jpE' p) := ?jpE'
      · clear_value jpE'
        have hloads : ∀ cells : Array Cell, Above (forIn cells PUnit.unit fun c _ => do
            VM.registerCellLoad c
            pure (ForInStep.yield PUnit.unit)) := by
          intro cells
          exact Above.forIn_array _ _ fun c _ =>
            Above.bind (above_registerCellLoad c) fun _ => (above_pure _)
        split
        · rename_i e he
          refine Above.resolver fun _ _ => ?_
          refine Above.bind (hloads _) fun _ => ?_
          exact Above.bind (above_throw _ ((dictLookupWithCells_err _ _ _ hres).real _ he)) fun a => hjpE' a
        · refine Above.bind (hloads _) fun _ => ?_
          above_leaf hjpE'
        · refine Above.bind (hloads _) fun _ => ?_
          split <;> above_leaf hjpE'
      intro p
      unfold jpE'
      split
      · exact Above.bind (above_loadCellSlice _) fun a => hjpE a
      · above_leaf hjpE
  intro pricesCs
  unfold jpE
  extract_lets -underBinder +onlyGivenNames jpF
  have hjpF : ∀ p, Above (jpF p) := ?jpF
  · clear_value jpF
    split
    · above_leaf hjpF
    · rename_i e he
      exact Above.bind (above_throw _ (parseMsgPrices_real _ _ he)) fun a => hjpF a
  -- the size limits and the cells of the message
  intro p
  unfold jpF
  extract_lets -underBinder +onlyGivenNames jpG
  have hjpG : ∀ maxCells, Above (jpG maxCells) := ?jpG
  · clear_value jpG
    split
    · refine Above.bind above_config fun _ => ?_
      split
      · above_leaf hjpG
      · split <;> above_leaf hjpG
      · above_leaf hjpG
    · above_leaf hjpG
  intro maxCells
  unfold jpG
  refine Above.bind (above_loadCellSlice _) fun _ => ?_
  extract_lets -underBinder +onlyGivenNames msgRoot' refStart todo0
  refine Above.bind (above_countMsgCells _ _ _ _ _) fun _ => ?_
  extract_lets -underBinder +onlyGivenNames extraOf jpH
  have hextraOf : ∀ t, Above (extraOf t) := by
    intro t
    unfold extraOf
    above_auto
  have hjpH : ∀ ve, Above (jpH ve) := ?jpH
  · clear_value jpH
    split
    · above_leaf hjpH
    · split
      · refine Above.bind (hgp 7) fun _ => ?_
        split
        · split
          · exact Above.bind (hextraOf _) fun _ =>
              Above.pure_bind _ (hjpH _)
          · above_leaf hjpH
          · above_leaf hjpH
        · above_leaf hjpH
      · split
        · refine Above.bind (hgp 11) fun _ => ?_
          split
          · split
            · exact Above.bind (hextraOf _) fun _ =>
                Above.pure_bind _ (hjpH _)
            · above_leaf hjpH
            · above_leaf hjpH
          · above_leaf hjpH
        · above_leaf hjpH
  -- the fees and the root of the message
  intro ve
  unfold jpH
  extract_lets -underBinder +onlyGivenNames ihrDisabled computeFees cellsI bitsI
  extract_lets -underBinder +onlyGivenNames fwdFee ihrFee msgRootBits msgRootRefs initRef bodyRef jpI
  have hjpI : ∀ a b c d e f y, Above (jpI a b c d e f y) := ?jpI
  · clear_value jpI
    split
    · extract_lets -underBinder +onlyGivenNames rb rr
      split
      · extract_lets -underBinder +onlyGivenNames initRef' cellsI' bitsI'
        extract_lets -underBinder +onlyGivenNames fwdFee' ihrFee'
        above_leaf (hjpI _ _ _ _ _ _)
      · above_leaf (hjpI _ _ _ _ _ _)
    · above_leaf (hjpI _ _ _ _ _ _)
  intro a b c d e f y
  unfold jpI
  extract_lets -underBinder +onlyGivenNames jpJ
  have hjpJ : ∀ a b c d e y, Above (jpJ a b c d e y) := ?jpJ
  · clear_value jpJ
    split
    · extract_lets -underBinder +onlyGivenNames rb rr
      split
      · extract_lets -underBinder +onlyGivenNames bodyRef' cellsI' bitsI'
        extract_lets -underBinder +onlyGivenNames fwdFee' ihrFee'
        above_leaf (hjpJ _ _ _ _ _)
      · above_leaf (hjpJ _ _ _ _ _)
    · above_leaf (hjpJ _ _ _ _ _)
  -- the fee pushed and the action installed
  intro a b c d e y
  unfold jpJ
  refine Above.bind (above_pushInt _) fun _ => ?_
  above_auto
  all_goals first | exact above_newCell _ | exact above_modify _

/-- `SENDMSG`: with the flag 1024 of the mode the fee only; the mode written out. -/
def wSendMsg : Wp := fun _ K _ s => match s.stack with
  | v :: l => match v, l with
    | .int m, w :: l => match w with
      | .cell msg => 0 ≤ m → m ≤ 2047 → ∀ fee : Int, match Nat.beq (m.toNat &&& 1024) 0 with
        | true => K (((s.setStack l).setC5 (OutAction.sendMsg (m.toNat &&& 1023) s.c5 msg)).setStack (.int fee :: l))
        | false => K (s.setStack (.int fee :: l))
      | _ => False
    | _, _ => False
  | _ => False

theorem sendMsg_rule : Rule (.tonEnvOp .sendMsg) wSendMsg := by
  intro Γ n K K' hΓ hK hK' s x₀ R x h hc hH hw
  unfold wSendMsg at hw
  split at hw
  case h_2 => exact hw.elim
  rename_i v l hl
  split at hw
  case h_2 => exact hw.elim
  rename_i m w l
  split at hw
  case h_2 => exact hw.elim
  rename_i msg
  have hs : x.stack = ((denStack l).push (.cell msg)).push (.int (.num m)) := by rw [h.den.stack, hl]; rfl
  by_cases hm : 0 ≤ m ∧ m ≤ 2047
  · have hw := hw hm.1 hm.2
    rw [Spec.sendMsg x (denStack l) msg m hm hs]
    -- what the run leaves, whatever was noted of the libraries
    have main : ∀ missed : Array BitString, (Γ.mll = none → missed = #[]) →
        Out x₀ R (sendMsgResult x (denStack l) msg m missed) (fun _ y => Next Γ x₀ R n y) := by
      intro missed hmiss
      have hh : Here Γ x₀ R s { x with
          gas := (sendMsgRun x).2.gas
          loadedCells := (sendMsgRun x).2.loadedCells
          loadedLibraries := (sendMsgRun x).2.loadedLibraries
          librariesMissed := missed } := by
        obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10, h11, h12, h13, h14⟩ := h
        exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10, h11, h12, h13, hmiss⟩
      unfold sendMsgResult
      split
      · rename_i u hr
        have hw := hw (sendMsgFee x)
        have h5 : x.regs.c5 = s.c5 := by rw [h.den.regs]; rfl
        split at hw
        · rename_i hb
          rw [if_pos (Nat.eq_of_beq_eq_true hb), h5]
          exact Here.next (((hh.setStack l).setC5 _).setStack (.int (sendMsgFee x) :: l)) (hK _ hw)
        · rename_i hb
          rw [if_neg (Nat.ne_of_beq_eq_false hb)]
          exact Here.next (hh.setStack (.int (sendMsgFee x) :: l)) (hK _ hw)
      · rename_i e hr
        refine hh.err (above_sendMsg (pure ()) x e ?_) _
        rw [← hr]; unfold sendMsgRun; rfl
    refine Out.iteRes (fun hn => main _ fun _ => ?_) (fun hn => main _ fun hg => ?_)
    · exact h.missed (by rw [← h.den.mll]; exact Option.isNone_iff_eq_none.mp hn)
    · exact absurd (by rw [h.den.mll, hg]; rfl) hn
  · -- a mode out of range
    rw [execInstr_sendMsg]
    unfold sendMsgRun
    simp (config := { zeta := false }) only [execInstrMsgSendMsg]
    refine Out.bind (Out.checkUnderflow h ?_)
    refine Out.bind (Out.popNat' (F := fun _ _ => False) h rfl ?_ fun _ _ _ _ h _ => h.elim)
    rw [hl]
    show natK (.num m) 2047 fun _ => False
    unfold natK
    cases m with
    | ofNat m => exact fun hm' => hm ⟨Int.ofNat_nonneg m, by simp only [Int.ofNat_eq_coe]; omega⟩
    | negSucc m => trivial

end TvmLean.Engine
