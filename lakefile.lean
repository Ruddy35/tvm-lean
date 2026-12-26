import Lake
open System Lake DSL

package "tvm-lean" where
  version := v!"0.1.0"

@[default_target]
lean_lib TvmLeanModel where
  roots := #[`TvmLean.Model, `TvmLean.Boc, `TvmLean.Spec]

@[default_target]
lean_lib TvmLeanSemantics where
  roots := #[`TvmLean.Semantics]

lean_lib TvmLean where
  roots := #[`TvmLean]

-- Whole transactions (crypto/block/transaction.cpp)
lean_lib TvmLeanTransaction where
  roots := #[`TvmLean.Transaction]

-- Machine-checked facts about the model itself: refactored definitions agree with the original
-- ones, decidable equality, the compute-phase wrapper; contract specifications (Proofs/Contracts),
-- running code on symbolic states (Proofs/Exec), well-formed VM states (Proofs/WF), kernel-fast
-- twins of the model's definitions (Proofs/Fast), induction over the transactions of an account
-- (Proofs/Tx).
lean_lib TvmLeanProofs where
  -- compiled for `checkNative` alone, where what `lean` interprets otherwise is the tactics' own code: at `-O3`
  -- some of these files take ten minutes each, at `-O0` seconds
  moreLeancArgs := #["-O0"]
  roots := #[`TvmLean.Proofs.ModelEquiv, `TvmLean.Proofs.DecEq, `TvmLean.Proofs.CellWF,
    `TvmLean.Semantics.Contract, `TvmLean.Proofs.Contracts.CellLiteral,
    `TvmLean.Proofs.Contracts.Wallet3Code, `TvmLean.Proofs.Contracts.Bits, `TvmLean.Proofs.Contracts.Spec,
    `TvmLean.Proofs.Contracts.Wallet3Spec, `TvmLean.Proofs.Contracts.Wallet3Msgs,
    `TvmLean.Proofs.Contracts.Wallet3Kernel, `TvmLean.Proofs.Exec.Step, `TvmLean.Proofs.Exec.Eval,
    `TvmLean.Proofs.Exec.Spec.Stack, `TvmLean.Proofs.Exec.Spec.Arith, `TvmLean.Proofs.Exec.Spec.Flow,
    `TvmLean.Proofs.Exec.Spec.Cell, `TvmLean.Proofs.Exec.Spec.TonEnv, `TvmLean.Proofs.Exec.StateExpr, `TvmLean.Proofs.Exec.Run,
    `TvmLean.Proofs.Exec.Tactic, `TvmLean.Proofs.Exec.Pilot.AddOne, `TvmLean.Proofs.Exec.Pilot.Wallet3,
    `TvmLean.Proofs.Exec.Spec.ArithExt, `TvmLean.Proofs.Exec.Pilot.ArithExt,
    `TvmLean.Proofs.Exec.Spec.StackExt, `TvmLean.Proofs.Exec.Pilot.StackExt,
    `TvmLean.Proofs.Exec.Spec.Tuple, `TvmLean.Proofs.Exec.Pilot.Tuple,
    `TvmLean.Proofs.Exec.Spec.CellExt, `TvmLean.Proofs.Exec.Pilot.CellExt,
    `TvmLean.Proofs.Exec.Spec.ArithRound, `TvmLean.Proofs.Exec.Spec.ArithShift,
    `TvmLean.Proofs.Exec.Spec.ArithShiftMod, `TvmLean.Proofs.Exec.Spec.ArithMulShift,
    `TvmLean.Proofs.Exec.Spec.ArithShlDiv, `TvmLean.Proofs.Exec.Pilot.ArithShift,
    `TvmLean.Proofs.Exec.Spec.TupleVar, `TvmLean.Proofs.Exec.Pilot.TupleVar,
    `TvmLean.Proofs.Exec.Spec.CellCheck, `TvmLean.Proofs.Exec.Spec.CellIntVar,
    `TvmLean.Proofs.Exec.Spec.CellSize, `TvmLean.Proofs.Exec.Pilot.CellVar,
    `TvmLean.Proofs.Exec.Spec.StackVar, `TvmLean.Proofs.Exec.Spec.LoopBrk,
    `TvmLean.Proofs.Exec.Pilot.StackLoopVar,
    `TvmLean.Proofs.WF.Defs, `TvmLean.Proofs.WF.Library, `TvmLean.Proofs.WF.Monad, `TvmLean.Proofs.WF.Decode,
    `TvmLean.Proofs.WF.Step, `TvmLean.Proofs.WF.Exec.Stack, `TvmLean.Proofs.WF.Exec.Arith,
    `TvmLean.Proofs.WF.Cells, `TvmLean.Proofs.WF.Exec.Cell, `TvmLean.Proofs.WF.Exec.CellOp,
    `TvmLean.Proofs.WF.Calls, `TvmLean.Proofs.WF.Exec.Cont, `TvmLean.Proofs.WF.JoinPoints,
    `TvmLean.Proofs.WF.Exec.Flow, `TvmLean.Proofs.WF.Exec.Msg, `TvmLean.Proofs.WF.Exec.Exception,
    `TvmLean.Proofs.WF.Exec.Debug, `TvmLean.Proofs.WF.Exec.Tuple, `TvmLean.Proofs.WF.Exec.Misc,
    `TvmLean.Proofs.WF.Exec.TonEnv, `TvmLean.Proofs.WF.Exec.Crypto, `TvmLean.Proofs.WF.DictPrims,
    `TvmLean.Proofs.WF.Exec.Dict, `TvmLean.Proofs.WF.All, `TvmLean.Proofs.Fast.Twin,
    `TvmLean.Proofs.Fast.Bits, `TvmLean.Proofs.Fast.Sha256, `TvmLean.Proofs.Fast.Sha512,
    `TvmLean.Proofs.Fast.Hash, `TvmLean.Proofs.Fast.Dispatch, `TvmLean.Proofs.Fast.Run,
    `TvmLean.Proofs.Fast.Checkpoint, `TvmLean.Proofs.Fast.Wallet3, `TvmLean.Proofs.Fast.MadeLemmas, `TvmLean.Proofs.Fast.DecodeFact,
    `TvmLean.Proofs.Engine.Case, `TvmLean.Proofs.Engine.Contexts, `TvmLean.Proofs.Engine.Drive,
    `TvmLean.Proofs.Engine.EndLemmas, `TvmLean.Proofs.Engine.DictWF,
    `TvmLean.Proofs.Engine.Fallback, `TvmLean.Proofs.Engine.Prims, `TvmLean.Proofs.Engine.Rule, `TvmLean.Proofs.Engine.RulesBits, `TvmLean.Proofs.Engine.RulesBig, `TvmLean.Proofs.Engine.RulesClosure, `TvmLean.Proofs.Engine.General, `TvmLean.Proofs.Engine.Handler, `TvmLean.Proofs.Engine.Master, `TvmLean.Proofs.Engine.Words,
    `TvmLean.Proofs.Engine.RulesCell, `TvmLean.Proofs.Engine.RulesCell2, `TvmLean.Proofs.Engine.RulesDict, `TvmLean.Proofs.Engine.RulesSize, `TvmLean.Proofs.Engine.RulesAny, `TvmLean.Proofs.Engine.RulesHash, `TvmLean.Proofs.Engine.StepsSize,
    `TvmLean.Proofs.Engine.RulesDex, `TvmLean.Proofs.Engine.RulesFee, `TvmLean.Proofs.Engine.RulesFlow,
    `TvmLean.Proofs.Engine.RulesInt, `TvmLean.Proofs.Engine.RulesLast,
    `TvmLean.Proofs.Engine.RulesMisc, `TvmLean.Proofs.Engine.RulesMore, `TvmLean.Proofs.Engine.RulesMsg,
    `TvmLean.Proofs.Engine.RulesRest, `TvmLean.Proofs.Engine.RulesStack, `TvmLean.Proofs.Engine.RulesStack2, `TvmLean.Proofs.Engine.RulesStd,
    `TvmLean.Proofs.Engine.RulesTuple, `TvmLean.Proofs.Engine.Run, `TvmLean.Proofs.Engine.Search,
    `TvmLean.Proofs.Books.Close, `TvmLean.Proofs.Books.Runs,
    `TvmLean.Proofs.Engine.StepsDel, `TvmLean.Proofs.Engine.StepsGet, `TvmLean.Proofs.Engine.Sym,
    `TvmLean.Proofs.Engine.Table, `TvmLean.Proofs.Engine.Wp,
    `TvmLean.Proofs.Fast.Decode, `TvmLean.Proofs.Fast.Decode.Byte, `TvmLean.Proofs.Tx.Phases,
    `TvmLean.Proofs.Tx.Compute, `TvmLean.Proofs.Tx.Decompose, `TvmLean.Proofs.Tx.Actions,
    `TvmLean.Proofs.Tx.ActionPhase, `TvmLean.Proofs.Tx.Effect, `TvmLean.Proofs.Tx.ReadBack,
    `TvmLean.Proofs.Tx.Induction, `TvmLean.Proofs.Tx.Example, `TvmLean.Proofs.Exec.Load,
    `TvmLean.Proofs.Exec.Spec.Dispatch, `TvmLean.Proofs.Exec.Spec.Crypto, `TvmLean.Proofs.Exec.Spec.Msg,
    `TvmLean.Proofs.Exec.Cont, `TvmLean.Proofs.Exec.Spec.Loop, `TvmLean.Proofs.Exec.Spec.Dict,
    `TvmLean.Proofs.Tx.Shape, `TvmLean.Proofs.Basic, `TvmLean.Proofs.Exec.Dict.Label,
    `TvmLean.Proofs.Exec.Dict.Lookup,
    `TvmLean.Proofs.Exec.Dict.Set,
    `TvmLean.Proofs.Exec.Dict.Delete,
    `TvmLean.Proofs.Exec.Dict.Map, `TvmLean.Proofs.Exec.Dict.Check,
    `TvmLean.Proofs.Exec.Dict.Gas,
    `TvmLean.Proofs.Exec.Dict.Loaded,
    `TvmLean.Proofs.Exec.Spec.DictSet,
    `TvmLean.Proofs.Exec.Spec.DictDel,
    `TvmLean.Proofs.Exec.Pilot.DictSet,
    `TvmLean.Proofs.Exec.Dict.SetGet,
    `TvmLean.Proofs.Exec.Spec.DictSetGet,
    `TvmLean.Proofs.Exec.Closure,
    `TvmLean.Proofs.Exec.Pilot.Closure,
    `TvmLean.Proofs.Exec.LoopInv,
    `TvmLean.Proofs.Exec.Pilot.LoopInv,
    `TvmLean.Proofs.Exec.Framed,
    `TvmLean.Proofs.Exec.FramedDict, `TvmLean.Proofs.Exec.FramedDictSlice, `TvmLean.Proofs.Exec.JoinFuel,
    `TvmLean.Proofs.Exec.Spec.MsgAddr,
    `TvmLean.Proofs.Exec.Spec.MsgExt,
    `TvmLean.Proofs.Contracts.StorageCode,
    `TvmLean.Proofs.Contracts.StorageData,
    `TvmLean.Proofs.Contracts.StorageRun.Read,
    `TvmLean.Proofs.Contracts.StorageRun.Common,
    `TvmLean.Proofs.Contracts.StorageRun.External,
    `TvmLean.Proofs.Contracts.StorageRun.Other,
    `TvmLean.Proofs.Contracts.StorageRun.Deploy,
    `TvmLean.Proofs.Contracts.StorageRun.Accept,
    `TvmLean.Proofs.Contracts.StorageRun.Close,
    `TvmLean.Proofs.Contracts.StorageRun.Withdraw,
    `TvmLean.Proofs.Contracts.StorageRun.ProofEnd,
    `TvmLean.Proofs.Contracts.StorageRun.Proof,
    `TvmLean.Proofs.Contracts.StorageRun.Ops,
    `TvmLean.Proofs.Contracts.StorageRun.Sender,
    `TvmLean.Proofs.Contracts.StorageRun.Internal,
    `TvmLean.Proofs.Contracts.StorageInduction,
    `TvmLean.Proofs.All,
    `TvmLean.Proofs.Contracts.Wallet3Run.Tactic, `TvmLean.Proofs.Contracts.Wallet3Run.Common,
    `TvmLean.Proofs.Contracts.Wallet3Run.Other, `TvmLean.Proofs.Contracts.Wallet3Run.Accepted,
    `TvmLean.Proofs.Contracts.Wallet3Run.Signature, `TvmLean.Proofs.Contracts.Wallet3Run.External,
    `TvmLean.Proofs.Contracts.Wallet3Run.ExternalOld, `TvmLean.Proofs.Contracts.Wallet3Induction,
    `TvmLean.Proofs.Tx.NoSetCode, `TvmLean.Proofs.Exec.IteInst, `TvmLean.Proofs.Exec.Havoc,
    `TvmLean.Proofs.Tx.InMsg, `TvmLean.Proofs.Check.InMsg,
    `TvmLean.Proofs.Tx.Env, `TvmLean.Proofs.Tx.Inputs, `TvmLean.Proofs.Tx.InputsProof,
    `TvmLean.Proofs.Tx.JpNamed, `TvmLean.Proofs.Tx.OutMsg, `TvmLean.Proofs.Tx.OutMsgs,
    `TvmLean.Proofs.Tx.ActionOut, `TvmLean.Proofs.Tx.Sent, `TvmLean.Proofs.Tx.Rules,
    `TvmLean.Proofs.Layout.Change, `TvmLean.Proofs.Check.Sent, `TvmLean.Proofs.Check.TimeLimit, `TvmLean.Proofs.Check.Rules,
    `TvmLean.Proofs.Tx.Standard, `TvmLean.Proofs.Tx.Signed, `TvmLean.Proofs.Tx.OneSend, `TvmLean.Proofs.Tx.ActsBy, `TvmLean.Proofs.Tx.Carries, `TvmLean.Proofs.Tx.Reserve, `TvmLean.Proofs.Tx.ReserveLeaves, `TvmLean.Proofs.Check.StandardAttr, `TvmLean.Proofs.Check.Standard, `TvmLean.Proofs.Tx.KindRules,
    `TvmLean.Proofs.Check.KindRules,
    `TvmLean.Proofs.Exec.FramedStdAddr, `TvmLean.Proofs.Check.StackNorm, `TvmLean.Proofs.Check.MsgAddr,
    `TvmLean.Proofs.Check.BuilderNorm, `TvmLean.Proofs.Check.DataHolds,
    `TvmLean.Proofs.Check.CodePos, `TvmLean.Proofs.Check.CodeEq, `TvmLean.Proofs.Check.CodeCell, `TvmLean.Proofs.Tx.Libs, `TvmLean.Proofs.Tx.CodeCell, `TvmLean.Proofs.Tx.MsgState, `TvmLean.Proofs.Check.Committed,
    `TvmLean.Proofs.Check.FastDispatch, `TvmLean.Proofs.Check.Conds, `TvmLean.Proofs.Check.Disch, `TvmLean.Proofs.Exec.FineStep,
    `TvmLean.Proofs.Exec.Spec.InMsgAny, `TvmLean.Proofs.Exec.Spec.ParamAny, `TvmLean.Proofs.Exec.Spec.TypeErrors,
    `TvmLean.Proofs.Exec.Spec.DictEmpty,
    `TvmLean.Proofs.Check.FastStep, `TvmLean.Proofs.Check.CodeBits,
    `TvmLean.Proofs.Check.AppendMatch, `TvmLean.Proofs.Check.Layout,
    `TvmLean.Proofs.Layout.Field, `TvmLean.Proofs.Layout.MsgAddr, `TvmLean.Proofs.Layout.Header, `TvmLean.Proofs.Layout.Pilot,
    `TvmLean.Proofs.Layout.DictVals, `TvmLean.Proofs.Exec.DictGetValue, `TvmLean.Proofs.Exec.PaysIf, `TvmLean.Proofs.Exec.FineDict, `TvmLean.Proofs.Exec.FineMinMax, `TvmLean.Proofs.Exec.FineAddr, `TvmLean.Proofs.Exec.DictCodes, `TvmLean.Proofs.Check.DictVals,
    `TvmLean.Proofs.Check.AutoLoop, `TvmLean.Proofs.Check.SliceView, `TvmLean.Proofs.Check.TailView, `TvmLean.Proofs.Check.Flags, `TvmLean.Proofs.Check.CodeValue,
    `TvmLean.Proofs.Check.MapsTo, `TvmLean.Proofs.Check.Globals, `TvmLean.Proofs.Check.KnownErrors, `TvmLean.Proofs.Check.Map,
    `TvmLean.Proofs.Check.MapTx, `TvmLean.Proofs.Check.MapReport, `TvmLean.Proofs.Check.MapCheck,
    `TvmLean.Proofs.Exec.FramedDictMinMax, `TvmLean.Proofs.Exec.FramedDictNear, `TvmLean.Proofs.Exec.Spec.DictNearEmpty,
    `TvmLean.Proofs.Exec.FramedDictSet, `TvmLean.Proofs.Exec.FramedDictOptRef, `TvmLean.Proofs.Exec.DictErr,
    `TvmLean.Proofs.Exec.FramedDictMut, `TvmLean.Proofs.Exec.FramedDictSome, `TvmLean.Proofs.Exec.FramedAny, `TvmLean.Proofs.Check.Found, `TvmLean.Proofs.Check.ReduceMatch, `TvmLean.Proofs.Check.ReadOnce,
    `TvmLean.Proofs.Exec.FramedDictPfx, `TvmLean.Proofs.Exec.FramedDictSubdict,
    `TvmLean.Proofs.Exec.FramedExtraBalance, `TvmLean.Proofs.Exec.FramedBls,
    `TvmLean.Proofs.Exec.Dict.Near, `TvmLean.Proofs.Check.Unknown, `TvmLean.Proofs.Check.Tactic,
    `TvmLean.Proofs.Exec.Spec.Ctr, `TvmLean.Proofs.Exec.Spec.FlowRef, `TvmLean.Proofs.Exec.Spec.DictLoad,
    `TvmLean.Proofs.Check.Loops,
    `TvmLean.Proofs.Check.Contracts.Wallet3, `TvmLean.Proofs.Check.Contracts.Wallet2,
    `TvmLean.Proofs.Check.Contracts.SimpleWallet, `TvmLean.Proofs.Check.Attr,
    `TvmLean.Proofs.Check.Closers, `TvmLean.Proofs.Check.Forget, `TvmLean.Proofs.Check.Framed,
    `TvmLean.Proofs.Exec.FramedConfig, `TvmLean.Proofs.Exec.FramedAddr,
    `TvmLean.Proofs.Exec.FramedFees, `TvmLean.Proofs.Exec.FramedDictGetRef, `TvmLean.Proofs.Exec.FramedDictDel,
    `TvmLean.Proofs.Check.Contracts.SimpleWalletExt,
    `TvmLean.Proofs.Exec.Spec.Actions,
    `TvmLean.Proofs.Tx.Acts, `TvmLean.Proofs.Tx.Upgrade, `TvmLean.Proofs.Check.Upgrade,
    `TvmLean.Proofs.Check.Contracts.UpgradableWallet,
    `TvmLean.Proofs.Exec.Spec.SendMsg, `TvmLean.Proofs.Check.Reruns,
    `TvmLean.Proofs.Exec.Spec.Runvm,
    `TvmLean.Proofs.Exec.FoldRun, `TvmLean.Proofs.Exec.Spec.VarArgs,
    `TvmLean.Proofs.Exec.Spec.RunvmX, `TvmLean.Proofs.Exec.Spec.ContMany,
    `TvmLean.Proofs.Exec.Spec.SetContVarArgs, `TvmLean.Proofs.Exec.Spec.HashExt,
    `TvmLean.Proofs.Exec.Spec.RunvmArgs, `TvmLean.Proofs.Exec.Spec.CellCut,
    `TvmLean.Proofs.Exec.Spec.ContSave, `TvmLean.Proofs.Exec.Spec.Globals,
    `TvmLean.Proofs.Exec.Spec.Rand, `TvmLean.Proofs.Exec.Spec.Fees,
    `TvmLean.Proofs.Exec.Spec.CallArgs, `TvmLean.Proofs.Exec.Spec.FlowFlag,
    `TvmLean.Proofs.Exec.Spec.CellConst, `TvmLean.Proofs.Exec.Spec.CellCmp,
    `TvmLean.Proofs.Exec.Spec.Debug, `TvmLean.Proofs.Exec.Spec.FlowExt,
    `TvmLean.Proofs.Exec.Spec.TupleIdx,
    `TvmLean.Proofs.Exec.Spec.CellRest,
    `TvmLean.Proofs.Exec.Spec.CellLe,
    `TvmLean.Proofs.Exec.Spec.ContCc,
    `TvmLean.Proofs.Exec.Spec.ContData,
    `TvmLean.Proofs.Exec.Spec.ContReg,
    `TvmLean.Proofs.Exec.Spec.ContCtr,
    `TvmLean.Proofs.Exec.Spec.LoopEnd,
    `TvmLean.Proofs.Exec.Spec.DictSkip,
    `TvmLean.Proofs.Exec.Spec.StdAddr,
    `TvmLean.Proofs.Exec.Spec.GlobalId,
    `TvmLean.Proofs.Exec.Spec.CryptoBls,
    `TvmLean.Proofs.Exec.Spec.CellLoad,
    `TvmLean.Proofs.Exec.Spec.CryptoCheck,
    `TvmLean.Proofs.Exec.Spec.CryptoSecp,
    `TvmLean.Proofs.Exec.Spec.PopSave,
    `TvmLean.Proofs.Exec.Spec.CryptoRistMul,
    `TvmLean.Proofs.Exec.Spec.DictPfx,
    `TvmLean.Proofs.Exec.Spec.DictDelGet,
    `TvmLean.Proofs.Pipe.Rule, `TvmLean.Proofs.Pipe.Check, `TvmLean.Proofs.Pipe.Link, `TvmLean.Proofs.Pipe.Close]
  -- the kernel checks the proofs that follow every path through a phase of a transaction
  -- (`TvmLean.Proofs.Tx.Tactic`) on deeply nested terms: a larger thread stack than the default
  moreLeanArgs := #["--tstack=65536"]

lean_lib TvmLeanValidation where
  roots := #[`TvmLean.Validation]

lean_lib TvmLeanTests where
  srcDir := "."
  roots := #[
    `Tests.Tests,
    `Tests.All,
    `Tests.Instr,
    `Tests.Harness.Registry,
    `Tests.Harness.OracleHarness,
    `Tests.Harness.FuzzHarness,
    `Tests.Harness.Runner,
    `Tests.Harness.Cli,
    `Tests.Harness.CaseFile,
    `Tests.Harness.Splice,
    `Tests.Harness.OpcodeCheck,
    `Tests.Harness.Coverage,
    `Tests.Harness.Gen.Arith,
    `Tests.Harness.Gen.Cell,
    `Tests.Harness.Gen.Tuple,
    `Tests.Harness.Gen.TonEnv,
    `Tests.Harness.Gen.Control,
    `Tests.Harness.Gen.Msg,
    `Tests.Harness.Gen.CryptoVectors,
    `Tests.Harness.Gen.Crypto,
    `Tests.Harness.Gen.SharedCells,
    `Tests.Harness.Gen.DictShape,
    `Tests.Harness.Gen.LibraryNodes,
    `Tests.Harness.Gen.Addresses,
    `Tests.Harness.Gen.Digits,
    `Tests.Harness.Gen.VmCore,
    `Tests.Harness.Gen.Dict,
    `Tests.Harness.Gen.CellDepth,
    `Tests.Harness.Gen.Loops,
    `Tests.Harness.Gen.Closures,
    `Tests.Harness.Gen.Reading,
    `Tests.Harness.Gen.OwnOpcode,
    `Tests.Harness.Gen.Versions,
    `Tests.Harness.Gen.AdvancedSlices,
    `Tests.Harness.Gen.Klee,
    `Tests.Harness.Gen.GasSweep,
    `Tests.Harness.Gen.ExactGas,
    `Tests.Tx.Oracle,
    `Tests.Tx.Replay,
    `Tests.Tx.Gen,
    `Tests.Tx.StorageContract,
    `Tests.Tx.Corpus,
    `Tests.Tx.Real,
    `Tests.Tx.Coverage,
    `Tests.Tx.Aborts,
    `Tests.Tx.Mutate,
    `Tests.Tx.Verdict,
    `Tests.Tx.Wide,
    `Tests.Tx.SpliceTx
  ]

lean_exe "tvm-lean" where
  root := `Apps.Demo

lean_exe "tvm-lean-tests" where
  root := `Apps.Tests

lean_exe "tvm-lean-tx-test" where
  root := `Apps.TxTest

lean_exe "tvm-lean-replay" where
  root := `Apps.Replay

lean_lib TvmLeanPipe where
  roots := #[`Apps.Pipe.Run, `Apps.Pipe.Mutants]

/-- The concrete runs behind the gates of tools/pipeline. -/
lean_exe "tvm-lean-pipe" where
  root := `Apps.Pipe

lean_exe "tvm-lean-tests-subset" where
  root := `Apps.TestsSubset

lean_exe "tvm-lean-diff-test" where
  root := `Apps.DiffTest

lean_exe "tvm-lean-audit-decoder" where
  root := `Apps.AuditDecoder

lean_exe "tvm-lean-actions-debug" where
  root := `Apps.ActionsDebug

lean_exe "tvm-lean-trace-inspect" where
  root := `Apps.TraceInspect

lean_exe "tvm-lean-precompiled-snapshot" where
  root := `Apps.PrecompiledSnapshot

lean_exe "tvm-lean-progress" where
  root := `Apps.Progress

lean_exe "tvm-lean-coverage" where
  root := `Apps.Coverage

lean_exe "tvm-lean-oracle" where
  root := `Apps.Oracle

lean_exe "tvm-lean-oracle-validate" where
  root := `Apps.Oracle

/-- The modules of the symbolic execution (`tools/contract-check`), with all they import, compiled into one
shared library. `lean --load-dynlib` runs the tactics of a generated module from it; without it `lean` interprets
them, and the interpreter takes most of a step. The kernel checks the proofs either way. -/
target checkNative pkg : Dynlib := do
  let mut mods : Array Module := #[]
  for root in #[`TvmLean.Proofs.Check.Rules, `TvmLean.Proofs.Check.FastStep, `TvmLean.Proofs.Check.DataHolds,
      `TvmLean.Proofs.Check.CodeBits, `TvmLean.Proofs.Check.DictVals, `TvmLean.Proofs.Check.SliceView, `TvmLean.Proofs.Check.TailView, `TvmLean.Proofs.Check.Flags,
      `TvmLean.Proofs.Check.AutoLoop, `TvmLean.Proofs.Check.InMsg, `TvmLean.Proofs.Check.StackNorm,
      `TvmLean.Proofs.Check.Upgrade, `TvmLean.Proofs.Check.Sent, `TvmLean.Proofs.Engine.Case, `TvmLean.Proofs.Engine.Rule, `TvmLean.Proofs.Check.MapReport, `TvmLean.Proofs.Books.Close] do
    let some mod ← findModule? root | error s!"checkNative: no module {root}"
    let .ok imports _ ← (← mod.transImports.fetch).wait | error s!"checkNative: the imports of {root}"
    for m in imports.push mod do
      unless mods.any (·.name == m.name) do mods := mods.push m
  let mut objs := #[]
  for m in mods do
    for facet in m.nativeFacets true do objs := objs.push (← facet.fetch m)
  buildLeanSharedLib "tvmCheckNative" (pkg.sharedLibDir / nameToSharedLib "tvmCheckNative") objs #[]
