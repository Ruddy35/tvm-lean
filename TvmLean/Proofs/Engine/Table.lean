import TvmLean.Proofs.Engine.RulesBig
import TvmLean.Proofs.Engine.RulesClosure
import TvmLean.Proofs.Engine.Run
import TvmLean.Proofs.Engine.RulesLast
import TvmLean.Proofs.Engine.RulesFee
import TvmLean.Proofs.Engine.RulesReverse
import TvmLean.Proofs.Engine.RulesSize
import TvmLean.Proofs.Engine.RulesAny
import TvmLean.Proofs.Engine.RulesHash
import TvmLean.Proofs.Engine.RulesDex
import TvmLean.Proofs.Engine.RulesStd
import TvmLean.Proofs.Engine.RulesRare
import TvmLean.Proofs.Engine.Facts
import TvmLean.Proofs.Engine.SendMsg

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

def rStd (o : TonEnvInstr) : RuleOf (.tonEnvOp o) :=
  match o with
  | .ldStdAddr q => match q with | false => ⟨_, ldStdAddr_rule⟩ | true => none' _
  | .ldOptStdAddr q => match q with | false => ⟨_, ldOptStdAddr_rule⟩ | true => none' _
  | .stStdAddr q => match q with | false => ⟨_, stStdAddr_rule⟩ | true => none' _
  | .stOptStdAddr q => match q with | false => ⟨_, stOptStdAddr_rule⟩ | true => none' _
  | _ => none' _

def rCellExt (o : CellExtInstr) : RuleOf (.cellExt o) :=
  match o with
  | .hashbu => ⟨_, hashbu_rule⟩
  | .btos => ⟨_, btos_rule⟩
  | .cdataSize q => ⟨_, cdataSize_rule q⟩
  | .sdataSize q => ⟨_, sdataSize_rule q⟩
  | .ldVarInt g k => ⟨_, ldVarInt_rule g k⟩
  | .stVarInt g k => ⟨_, stVarInt_rule g k⟩
  | .xload q => match q with | false => ⟨_, xload_rule⟩ | true => none' _
  | _ => none' _

def rStur (u r q : Bool) (k : Nat) : RuleOf (.stIntFixed u r q k) :=
  match u, r, q with
  | true, true, false => ⟨_, stur_rule k⟩
  | u, true, false => ⟨_, stIntFixedLe_rule u k⟩
  | _, _, _ => none' _

def rCellOp (o : CellInstr) : RuleOf (.cellOp o) :=
  match o with
  | .sdepth => ⟨_, sdepth_rule⟩
  | .strefR q => match q with | false => ⟨_, strefR_rule⟩ | true => none' _
  | .sdSubstr => ⟨_, sdSubstr_rule⟩
  | .sdCntTrail1 => ⟨_, sdCntTrail1_rule⟩
  | .sskipfirst => ⟨_, sskipfirst_rule⟩
  | .scutlast => ⟨_, scutlast_rule⟩
  | .scutfirst => ⟨_, scutfirst_rule⟩
  | .split q => match q with | false => ⟨_, split_rule⟩ | true => none' _
  | .pldRefVar => ⟨_, pldRefVar_rule⟩
  | .chashIX => ⟨_, chashIX_rule⟩
  | .brefs => ⟨_, brefs_rule⟩
  | _ => none' _

def rDivMod (d : Nat) (r : Int) (a q : Bool) : RuleOf (.divMod d r a q) :=
  match a, q, h : divOk d r with
  | false, false, true => ⟨_, divMod_rule d r h⟩
  | _, _, _ => none' _

def rMulDivMod (d : Nat) (r : Int) (a q : Bool) : RuleOf (.mulDivMod d r a q) :=
  match a, q, h : divOk d r with
  | false, false, true => ⟨_, mulDivMod_rule d r h⟩
  | _, _, _ => none' _

def rTonEnv (o : TonEnvInstr) : RuleOf (.tonEnvOp o) :=
  match o with
  | .now => ⟨_, now_rule⟩
  | .gasConsumed => ⟨_, gasConsumed_rule⟩
  | .prevBlocksInfoTuple => ⟨_, prevBlocks_rule⟩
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
  | .configParam o => ⟨_, configParam_rule o⟩
  | .getGlob k => ⟨_, getGlob_rule k⟩
  | .setGlob k => ⟨_, setGlob_rule k⟩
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
  | .sendMsg => ⟨_, sendMsg_rule⟩
  | .randu256 => ⟨_, randu_rule⟩
  | .rand => ⟨_, rand_rule⟩
  | .setRand m => ⟨_, setRand_rule m⟩
  | .setGlobVar => ⟨_, setGlobVar_rule⟩
  | .getGlobVar => ⟨_, getGlobVar_rule⟩
  | .setGasLimit => ⟨_, setGasLimit_rule⟩
  | o => rStd o

def rDebug (o : DebugInstr) : RuleOf (.debugOp o) := match o with
  | .strDump => ⟨_, strDump_rule⟩
  | .dump k => ⟨_, dump_rule k⟩
  | _ => none' _

def rCrypto (o : CryptoInstr) : RuleOf (.cryptoOp o) :=
  match o with
  | .hashSU => ⟨_, hashSU_rule⟩
  | .chkSignU => ⟨_, chkSignU_rule⟩
  | .hashCU => ⟨_, hashCU_rule⟩
  | .chkSignS => ⟨_, chkSignS_rule⟩
  | .sha256U => ⟨_, sha256U_rule⟩
  | .hashExt h a r => match h, a with | 0, false => ⟨_, hashExt_rule r⟩ | _, _ => none' _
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
  | .getOptRef i u => ⟨_, getOptRef_rule i u⟩
  | .setGetOptRef i u => ⟨_, setGetOptRef_rule i u⟩
  | .del i u => ⟨_, dictDel_rule i u⟩
  | .mutGet i u r m => match m with | .del => ⟨_, delGet_rule i u r⟩ | _ => none' _
  | _ => none' _


def rTuple (o : TupleInstr) : RuleOf (.tupleOp o) := match o with
  | .mktuple n => ⟨_, mktuple_rule n⟩
  | .untuple n => ⟨_, untuple_rule n⟩
  | .index k => ⟨_, index_rule k⟩
  | .index2 i j => ⟨_, index2_rule i j⟩
  | .index3 i j k => ⟨_, index3_rule i j k⟩
  | .indexQ k => ⟨_, indexQ_rule k⟩
  | .indexVar => ⟨_, indexVar_rule⟩
  | .setIndex k => ⟨_, setIndex_any k⟩
  | .setIndexVar => ⟨_, setIndexVar_rule⟩
  | .tlen => ⟨_, tlen_rule⟩
  | .qtlen => ⟨_, qtlen_rule⟩
  | .last => ⟨_, last_rule⟩
  | .tpush => ⟨_, tpush_any⟩
  | .tpop => ⟨_, tpop_any⟩
  | .isTuple => ⟨_, isTuple_rule⟩
  | .mktupleVar => ⟨_, mktupleVar_rule⟩
  | .untupleVar => ⟨_, untupleVar_rule⟩
  | _ => none' _

def rThrowAny (p c t : Bool) : RuleOf (.throwAny p c t) := match p with
  | true => match c, t with
    | false, false => ⟨_, throwArgAny_rule⟩
    | _, _ => none' _
  | false => match c, t with
    | false, false => ⟨_, throwAny_rule false false (fun _ => rfl)⟩
    | false, true => none' _
    | true, t => ⟨_, throwAny_rule true t (fun h => by cases h)⟩

def rRepeat (a : Bool) : RuleOf (.contExt (.repeat a)) := match a with | false => ⟨_, repeat_rule⟩ | true => none' _

def rAbs (q : Bool) : RuleOf (.abs q) := match q with | false => ⟨_, abs_rule⟩ | true => none' _

/-- The roundings that there are. -/
def roundOk (r : Int) : Bool := r == -1 || r == 0 || r == 1
theorem roundOk_cases {r : Int} (h : roundOk r = true) : r = -1 ∨ r = 0 ∨ r = 1 := by simpa [roundOk, or_assoc] using h

def rCallxArgs (p : Nat) (r : Int) : RuleOf (.callxArgs p r) :=
  match h : Int.ble' (-1) r with
  | true => ⟨_, callxArgs_rule p r (by simpa using h)⟩
  | false => none' _

def rArithExt (o : ArithExtInstr) : RuleOf (.arithExt o) := match o with
  | .shrMod m a d r q z => match m, a, d, q, z, h : roundOk r with
    | false, false, 2, false, some z, true => ⟨_, modPow2Const_rule r (roundOk_cases h) z⟩
    | _, _, _, _, _, _ => none' _
  | .shlDivMod d r a q z => match d, a, q, z, h : roundOk r with
    | 1, false, false, some z, true => ⟨_, shlDivConst_rule r (roundOk_cases h) z⟩
    | _, _, _, _, _ => none' _
  | _ => none' _

def rContExt (o : ContExtInstr) : RuleOf (.contExt o) :=
  match o with
  | .condSel => ⟨_, condSel_rule⟩
  | .condSelChk => ⟨_, condSelChk_rule⟩
  | .setContCtrMany m => ⟨_, setContCtrMany_rule m⟩
  | .again a => rAgain a
  | .repeat a => rRepeat a
  | .jmpDict k => ⟨_, jmpDict_rule k⟩
  | .againEnd a => rAgainEnd a
  | .pow2 => ⟨_, pow2_rule⟩
  | _ => none' _

def rLoadInt (u p q : Bool) (k : Nat) : RuleOf (.loadInt u p q k) :=
  match q with
  | false => ⟨_, loadInt_rule u p k⟩
  | true => ⟨_, loadIntQ_rule u p k⟩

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
  | .reverse x y => ⟨_, reverse_rule x y⟩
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
  | .blkPush n y => ⟨_, blkPush_rule n y⟩
  | .depth => ⟨_, depth_rule⟩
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
  | .throwArgIf e => ⟨_, throwArgIf_rule e⟩
  | .throwArgIfNot e => ⟨_, throwArgIfNot_rule e⟩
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
  | .divMod d r a q => rDivMod d r a q
  | .mulDivMod d r a q => rMulDivMod d r a q
  | .pushNegPow2 e => ⟨_, pushNegPow2_rule e⟩
  | .xor => ⟨_, xor_rule⟩
  | .cdepth => ⟨_, cdepth_rule⟩
  | .ldrefRtos => ⟨_, ldrefRtos_rule⟩
  | .srempty => ⟨_, srempty_rule⟩
  | .cellOp o => rCellOp o
  | .cellExt o => rCellExt o
  | .arithExt o => rArithExt o
  | .abs q => rAbs q
  | .bless => ⟨_, bless_rule⟩
  | .try_ => ⟨_, try_rule⟩
  | .callxArgs p r => rCallxArgs p r
  | .callxVarArgs => ⟨_, callxVarArgs_rule⟩
  | .setContVarArgs => ⟨_, setContVarArgs_rule⟩
  | .setContCtr k => ⟨_, setContCtr_rule k⟩
  | .boolOr => ⟨_, boolOr_rule⟩
  | .stIntFixed u r q k => rStur u r q k
  | .sdBeginsX q => ⟨_, sdBeginsX_rule q⟩
  | .stb r q => match q with | false => ⟨_, stb_rule r⟩ | true => none' _
  | .tonEnvOp o => rTonEnv o
  | .cryptoOp o => rCrypto o
  | .debugOp o => rDebug o
  | .loadIntVar u p q => match q with | false => ⟨_, loadIntVar_rule u p⟩ | true => none' _
  | .stIntVar u r q => match q with | false => ⟨_, stIntVar_rule u r⟩ | true => none' _
  | .lshift => ⟨_, lshift_rule⟩
  | .rshift => ⟨_, rshift_rule⟩
  | .sgn => ⟨_, sgn_rule⟩
  | .bbits => ⟨_, bbits_rule⟩
  | .ubitsize q => match q with | false => ⟨_, ubitsize_rule⟩ | true => none' _
  | .stSame => ⟨_, stSame_rule⟩
  | .stOnes => ⟨_, stOnes_rule⟩
  | .sdCntLead0 => ⟨_, sdCntLead0_rule⟩
  | .sdempty => ⟨_, sdempty_rule⟩
  | .endcst => ⟨_, endcst_rule⟩
  | .prepareDict k => ⟨_, prepareDict_rule k⟩
  | .cmp => ⟨_, cmp3_rule⟩
  | i => none' i

noncomputable def table : Table := { w := fun i => (rules i).w, ok := fun i => (rules i).ok }

end TvmLean.Engine
