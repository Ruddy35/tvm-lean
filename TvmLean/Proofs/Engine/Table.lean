import TvmLean.Proofs.Engine.Run
import TvmLean.Proofs.Engine.RulesLast
import TvmLean.Proofs.Engine.RulesFee

/-!
# The engine: the table of the rules
-/

namespace TvmLean.Engine

open TvmLean Framed

/-- A rule with its proof. -/
structure RuleOf (i : Instr) where
  w : Wp
  ok : Rule i w

def none' (i : Instr) : RuleOf i := ⟨_, unknown_rule i⟩

def rLdMsgAddr (q : Bool) : RuleOf (.tonEnvOp (.ldMsgAddr q)) := match q with | false => ⟨_, ldMsgAddr_rule⟩ | true => none' _
def rRewriteStd (q : Bool) : RuleOf (.tonEnvOp (.rewriteStdAddr q)) := match q with | false => ⟨_, rewriteStdAddr_rule⟩ | true => none' _

def rMulShr (d : Nat) (r : Int) (z : Nat) : RuleOf (.mulShrModConst d r z) :=
  match d, h : r == 2 with
  | 1, false => ⟨_, mulShrConst_rule r h z⟩
  | 2, false => ⟨_, mulModPow2Const_rule r h z⟩
  | d, _ => none' _

def rTonEnv (o : TonEnvInstr) : RuleOf (.tonEnvOp o) :=
  match o with
  | .now => ⟨_, now_rule⟩
  | .getParam i => ⟨_, getParam_rule i⟩
  | .accept => ⟨_, accept_rule⟩
  | .balance => ⟨_, balance_rule⟩
  | .myAddr => ⟨_, myAddr_rule⟩
  | .getGasFee => ⟨_, getGasFee_rule⟩
  | .getGasFeeSimple => ⟨_, getGasFeeSimple_rule⟩
  | .getStorageFee => ⟨_, getStorageFee_rule⟩
  | .getForwardFee => ⟨_, getForwardFee_rule⟩
  | .getForwardFeeSimple => ⟨_, getForwardFeeSimple_rule⟩
  | .getOriginalFwdFee => ⟨_, getOriginalFwdFee_rule⟩
  | .duePayment => ⟨_, duePayment_rule⟩
  | .getPrecompiledGas => ⟨_, getPrecompiledGas_rule⟩
  | .rawReserve => ⟨_, rawReserve_rule⟩
  | .inMsgParam i => ⟨_, inMsgParam_rule i⟩
  | .myCode => ⟨_, myCode_rule⟩
  | .incomingValue => ⟨_, incomingValue_rule⟩
  | .storageFees => ⟨_, storageFees_rule⟩
  | .blockLt => ⟨_, blockLt_rule⟩
  | .lTime => ⟨_, lTime_rule⟩
  | .randSeed => ⟨_, randSeed_rule⟩
  | .ldMsgAddr q => rLdMsgAddr q
  | .rewriteStdAddr q => rRewriteStd q
  | .ldGrams => ⟨_, ldGrams_rule⟩
  | .stGrams => ⟨_, stGrams_rule⟩
  | .setCode => ⟨_, setCode_rule⟩
  | .sendRawMsg => ⟨_, sendRawMsg_rule⟩
  | _ => none' _

def rCrypto (o : CryptoInstr) : RuleOf (.cryptoOp o) :=
  match o with
  | .hashSU => ⟨_, hashSU_rule⟩
  | .chkSignU => ⟨_, chkSignU_rule⟩
  | .hashCU => ⟨_, hashCU_rule⟩
  | _ => none' _

def rSetcp (k : Int) : RuleOf (.setcp k) :=
  if h : k = 0 then ⟨_, h ▸ setcp0_rule⟩ else none' _

def rLoadSliceX (p q : Bool) : RuleOf (.loadSliceX p q) :=
  match q with
  | false => ⟨_, loadSliceX_rule p⟩
  | true => none' _

def rAgain (a : Bool) : RuleOf (.contExt (.again a)) := match a with | false => ⟨_, again_rule⟩ | true => none' _
def rAgainEnd (a : Bool) : RuleOf (.contExt (.againEnd a)) := match a with | false => ⟨_, againEnd_rule⟩ | true => none' _
def rLoadSliceFixed (p q : Bool) (k : Nat) : RuleOf (.loadSliceFixed p q k) := match q with | false => ⟨_, loadSliceFixed_rule p k⟩ | true => none' _
def rDictExt (o : DictExtInstr) : RuleOf (.dictExt o) := match o with
  | .del i u => ⟨_, dictDel_rule i u⟩
  | _ => none' _


def rTuple (o : TupleInstr) : RuleOf (.tupleOp o) := match o with
  | .mktuple n => ⟨_, mktuple_rule n⟩
  | .untuple n => ⟨_, untuple_rule n⟩
  | _ => none' _

def rThrowAny (p c t : Bool) : RuleOf (.throwAny p c t) := match p with
  | true => none' _
  | false => match c, t with
    | false, false => ⟨_, throwAny_rule false false (fun _ => rfl)⟩
    | false, true => none' _
    | true, t => ⟨_, throwAny_rule true t (fun h => by cases h)⟩

def rContExt (o : ContExtInstr) : RuleOf (.contExt o) :=
  match o with
  | .condSel => ⟨_, condSel_rule⟩
  | .again a => rAgain a
  | .jmpDict k => ⟨_, jmpDict_rule k⟩
  | .againEnd a => rAgainEnd a
  | _ => none' _

def rLoadInt (u p q : Bool) (k : Nat) : RuleOf (.loadInt u p q k) :=
  match q with
  | false => ⟨_, loadInt_rule u p k⟩
  | true => none' _

def rLddict (p q : Bool) : RuleOf (.lddict p q) :=
  match q with
  | false => ⟨_, lddict_rule p⟩
  | true => none' _
def rStSlice (r q : Bool) : RuleOf (.stSlice r q) :=
  match q with
  | false => ⟨_, stSlice_rule r⟩
  | true => none' _
def rShift (_ : Bool) (q : Bool) (k : Nat) : RuleOf (.lshiftConst q k) :=
  match q with
  | false => ⟨_, lshiftConst_rule k⟩
  | true => none' _
def rShift' (q : Bool) (k : Nat) : RuleOf (.rshiftConst q k) :=
  match q with
  | false => ⟨_, rshiftConst_rule k⟩
  | true => none' _

/-- The rules. -/
noncomputable def rules (i : Instr) : RuleOf i :=
  match i with
  | .nop => ⟨_, nop_rule⟩
  | .push k => ⟨_, push_rule k⟩
  | .pop k => ⟨_, pop_rule k⟩
  | .xchg0 k => ⟨_, xchg0_rule k⟩
  | .xchg1 k => ⟨_, xchg1_rule k⟩
  | .xchg2 x y => ⟨_, xchg2_rule x y⟩
  | .xchg3 x y z => ⟨_, xchg3_rule x y z⟩
  | .xcpu x y => ⟨_, xcpu_rule x y⟩
  | .xc2pu x y z => ⟨_, xc2pu_rule x y z⟩
  | .xcpuxc x y z => ⟨_, xcpuxc_rule x y z⟩
  | .xcpu2 x y z => ⟨_, xcpu2_rule x y z⟩
  | .puxc2 x y z => ⟨_, puxc2_rule x y z⟩
  | .puxc x y => ⟨_, puxc_rule x y⟩
  | .puxcpu x y z => ⟨_, puxcpu_rule x y z⟩
  | .pu2xc x y z => ⟨_, pu2xc_rule x y z⟩
  | .push2 x y => ⟨_, push2_rule x y⟩
  | .push3 x y z => ⟨_, push3_rule x y z⟩
  | .rot => ⟨_, rot_rule⟩
  | .rotRev => ⟨_, rotRev_rule⟩
  | .twoSwap => ⟨_, twoSwap_rule⟩
  | .twoDup => ⟨_, twoDup_rule⟩
  | .twoOver => ⟨_, twoOver_rule⟩
  | .tuck => ⟨_, tuck_rule⟩
  | .pushInt n => ⟨_, pushInt_rule n⟩
  | .pushPow2 e => ⟨_, pushPow2_rule e⟩
  | .not_ => ⟨_, not_rule⟩
  | .saveCtr k => ⟨_, saveCtr_rule k⟩
  | .callDict k => ⟨_, callDict_rule k⟩
  | .xctos => ⟨_, xctos_rule⟩
  | .dictGetMinMax a => ⟨_, minMax_rule a⟩
  | .dictGetNear a => ⟨_, near_rule a⟩
  | .nullSwapIf2 => ⟨_, nullSwapIf2_rule⟩
  | .nullSwapIfNot2 => ⟨_, nullSwapIfNot2_rule⟩
  | .throwAny p c t => rThrowAny p c t
  | .tupleOp o => rTuple o
  | .drop2 => ⟨_, drop2_rule⟩
  | .loadSliceFixed p q k => rLoadSliceFixed p q k
  | .sdskiplast => ⟨_, sdskiplast_rule⟩
  | .sdCntTrail0 => ⟨_, sdCntTrail0_rule⟩
  | .sdBeginsConst q t => ⟨_, sdBegins_rule q t⟩
  | .skipdict => ⟨_, skipdict_rule⟩
  | .nullSwapIf => ⟨_, nullSwapIf_rule⟩
  | .nullSwapIfNot => ⟨_, nullSwapIfNot_rule⟩
  | .ifelse => ⟨_, ifelse_rule⟩
  | .retAlt => ⟨_, retAlt_rule⟩
  | .until => ⟨_, until_rule⟩
  | .sameAltSave => ⟨_, sameAltSave_rule⟩
  | .dictGet i u r => ⟨_, dictGet_rule i u r⟩
  | .dictSet i u r m => ⟨_, dictSet_rule i u r m⟩
  | .dictSetB i u m => ⟨_, dictSetB_rule i u m⟩
  | .dictReplaceB i u => ⟨_, dictReplaceB_rule i u⟩
  | .dictExt o => rDictExt o
  | .pushPow2Dec e => ⟨_, pushPow2Dec_rule e⟩
  | .blkdrop k => ⟨_, blkdrop_rule k⟩
  | .blkdrop2 k n => ⟨_, blkdrop2_rule k n⟩
  | .blkSwap k n => ⟨_, blkSwap_rule k n⟩
  | .xchg x y => ⟨_, xchg_rule x y⟩
  | .pushNull => ⟨_, pushNull_rule⟩
  | .isNull => ⟨_, isNull_rule⟩
  | .sbits => ⟨_, sbits_rule⟩
  | .sbitrefs => ⟨_, sbitrefs_rule⟩
  | .sempty => ⟨_, sempty_rule⟩
  | .sdskipfirst => ⟨_, sdskipfirst_rule⟩
  | .sdcutfirst => ⟨_, sdcutfirst_rule⟩
  | .sdcutlast => ⟨_, sdcutlast_rule⟩
  | .pldRefIdx k => ⟨_, pldRefIdx_rule k⟩
  | .sdEq => ⟨_, sdEq_rule⟩
  | .lddict p q => rLddict p q
  | .pushSliceConst t => ⟨_, pushSliceConst_rule t⟩
  | .pushRef c => ⟨_, pushRef_rule c⟩
  | .pushRefSlice c => ⟨_, pushRefSlice_rule c⟩
  | .sti k => ⟨_, sti_rule k⟩
  | .stref => ⟨_, stref_rule⟩
  | .stSlice r q => rStSlice r q
  | .stSliceConst t => ⟨_, stSliceConst_rule t⟩
  | .stZeroes => ⟨_, stZeroes_rule⟩
  | .stdict => ⟨_, stdict_rule⟩
  | .subr => ⟨_, subr_rule⟩
  | .min => ⟨_, min_rule⟩
  | .max => ⟨_, max_rule⟩
  | .negate => ⟨_, negate_rule⟩
  | .lshiftConst q k => rShift true q k
  | .rshiftConst q k => rShift' q k
  | .addInt k => ⟨_, addInt_rule k⟩
  | .mulInt k => ⟨_, mulInt_rule k⟩
  | .add => ⟨_, add_rule⟩
  | .sub => ⟨_, sub_rule'⟩
  | .mul => ⟨_, mul_rule⟩
  | .inc => ⟨_, inc_rule⟩
  | .dec => ⟨_, dec_rule⟩
  | .leq => ⟨_, leq_rule⟩
  | .less => ⟨_, less_rule⟩
  | .greater => ⟨_, greater_rule⟩
  | .geq => ⟨_, geq_rule⟩
  | .equal => ⟨_, equal_rule⟩
  | .neq => ⟨_, neq_rule⟩
  | .lessInt k => ⟨_, lessInt_rule k⟩
  | .gtInt k => ⟨_, gtInt_rule k⟩
  | .eqInt k => ⟨_, eqInt_rule k⟩
  | .neqInt k => ⟨_, neqInt_rule k⟩
  | .ldu k => ⟨_, ldu_rule k⟩
  | .ldref => ⟨_, ldref_rule⟩
  | .ctos => ⟨_, ctos_rule⟩
  | .ends => ⟨_, ends_rule⟩
  | .srefs => ⟨_, srefs_rule⟩
  | .newc => ⟨_, newc_rule⟩
  | .endc => ⟨_, endc_rule⟩
  | .stu k => ⟨_, stu_rule k⟩
  | .setcp k => rSetcp k
  | .dictPushConst d k => ⟨_, dictPushConst_rule d k⟩
  | .pushCtr k => ⟨_, pushCtr_rule k⟩
  | .popCtr k => ⟨_, popCtr_rule k⟩
  | .throw e => ⟨_, throw_rule e⟩
  | .throwArg e => ⟨_, throwArg_rule e⟩
  | .throwIf e => ⟨_, throwIf_rule e⟩
  | .throwIfNot e => ⟨_, throwIfNot_rule e⟩
  | .loadSliceX p q => rLoadSliceX p q
  | .if_ => ⟨_, if_rule⟩
  | .ifnot => ⟨_, ifnot_rule⟩
  | .ifjmp => ⟨_, ifjmp_rule⟩
  | .ifnotjmp => ⟨_, ifnotjmp_rule⟩
  | .ifret => ⟨_, ifret_rule⟩
  | .ifnotret => ⟨_, ifnotret_rule⟩
  | .ret => ⟨_, ret_rule⟩
  | .execute => ⟨_, execute_rule⟩
  | .jmpx => ⟨_, jmpx_rule⟩
  | .while_ => ⟨_, while_rule⟩
  | .and_ => ⟨_, and_rule⟩
  | .or => ⟨_, or_rule⟩
  | .loadInt u p q k => rLoadInt u p q k
  | .contExt o => rContExt o
  | .mulShrModConst d r z => rMulShr d r z
  | .tonEnvOp o => rTonEnv o
  | .cryptoOp o => rCrypto o
  | i => none' i

noncomputable def table : Table := { w := fun i => (rules i).w, ok := fun i => (rules i).ok }

end TvmLean.Engine
