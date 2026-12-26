import TvmLean.Proofs.Tx.InMsg

/-!
# The library collections of a transaction

The VM of a compute phase is given the collections of `Tx.vmLibs` (C++ `compute_vm_libraries`): the masterchain's
public libraries, and before version 15 the account's own and that of the message's `StateInit`. A code that is a
library cell (exotic, `0x02` and the hash of the code) runs what they have under this hash.

* `LibCond`: a condition on what the VM is given: on each library collection (`lib`) and on the global version (`ver`);
  `LibCond.any`: none; `LibsOf Lib configRoot sa libs tf`: the transaction from the shard account `sa` with the public
  libraries `libs` satisfies it, whichever of its collections the VM is given; `vmLibs_of`: those it gave (`Tx.vmLibs`) do;
* `LibHolds C lib`: **the assumption** a statement on a code `C` kept in a library makes of these collections: under
  the representation hash of `C` the collection `lib` has `C` itself, or nothing; `keptInLibrary C`: that, and a global
  version from 9 on.
-/

namespace TvmLean.Tx

open TvmLean.Proofs.TxTac

/-- A condition on what the VM of a transaction is given besides the message and the account: on every library collection,
and on the global version. -/
structure LibCond where
  lib : Cell → Prop
  ver : Nat → Prop

/-- No condition. -/
def LibCond.any : LibCond := ⟨fun _ => True, fun _ => True⟩

/-- The condition `Lib` holds of a VM of the global version `gv` with the library collections `libs`. -/
def LibCond.Of (Lib : LibCond) (gv : Nat) (libs : Array Cell) : Prop := Lib.ver gv ∧ ∀ l ∈ libs, Lib.lib l

theorem LibCond.of_any (gv : Nat) (libs : Array Cell) : LibCond.any.Of gv libs := ⟨True.intro, fun _ _ => True.intro⟩

/-- The transaction ending in `tf`, from the shard account `sa` under the configuration `configRoot` with the masterchain's
public libraries `libs`, satisfies `Lib`: its global version, and every library collection it may give its VM. -/
structure LibsOf (Lib : LibCond) (configRoot sa : Cell) (libs : Option Cell) (tf : Tx) : Prop where
  /-- The global version of the configuration. -/
  ver : ∀ cfg, Config.decode configRoot = some cfg → Lib.ver cfg.globalVersion
  /-- The public libraries of the masterchain. -/
  pub : ∀ l, libs = some l → Lib.lib l
  /-- The account's own. -/
  own : ∀ wc addr sp a l, Account.unpack sa wc addr sp = some a → a.library = some l → Lib.lib l
  /-- That of the message's `StateInit`. -/
  msg : ∀ si l, msgStateInit? tf = some si → si.library = some l → Lib.lib l

theorem LibsOf.trivial (configRoot sa : Cell) (libs : Option Cell) (tf : Tx) : LibsOf .any configRoot sa libs tf :=
  ⟨fun _ _ => True.intro, fun _ _ => True.intro, fun _ _ _ _ _ _ _ => True.intro, fun _ _ _ _ => True.intro⟩

/-! ## The assumption -/

/-- **The assumption on the libraries**: under the representation hash of the code `C` the collection `lib` has `C`
itself, or nothing.

It says no more than that the collection holds no second cell with the hash of `C`: a lookup gives a root only if its
representation hash is the key (`lookupLibraryIn?_hash`, C++ `lookup_library_in`, crypto/vm/vm.cpp:705), so what
violates it is a collision of SHA-256 (`LibHolds.of_unique`), which nobody has seen. That there is none cannot be a
theorem (there are more cells than hashes), so the statements that need it assume it of the collections of every
transaction (`LibsOf`), and only of them.

A pruned branch of `C` is no counterexample: its representation hash is that of the branch itself, another one (it is
its hash at level 0 that is the hash of `C`). `root = C` is of all fields of the model's cell, the level mask too, which
is the computed one for every cell read from a bag of cells, as those of a collection are. -/
def LibHolds (C lib : Cell) : Prop :=
  ∀ root, lookupLibraryIn? (bytesToBits C.hashBytes) lib = some root → root = C

/-- **What is assumed of the transactions of an account whose code `C` is kept in a library**: `LibHolds C` of every library
collection the VM may be given, and a global version from 9 on (the network has it since long): from there on
`VmState::convert_code_cell` (crypto/vm/vm.cpp:84) loads the code of a library cell itself and starts in it; before, the VM
starts in a cell with one reference to it, which stays in `c3` too. -/
def keptInLibrary (C : Cell) : LibCond := ⟨LibHolds C, fun gv => 9 ≤ gv⟩

/-- **A library is found under its own hash**: the root a lookup gives has the representation hash looked up. -/
theorem lookupLibraryIn?_hash {h : BitString} {lib root : Cell} (hr : lookupLibraryIn? h lib = some root) :
    root.hashBytes = bitStringToBytesBE h := by
  unfold lookupLibraryIn? at hr
  split at hr
  · cases hr
  · cases hr
  · split at hr
    · cases hr
    · dsimp only at hr
      split at hr
      · rename_i heq
        cases hr
        exact eq_of_beq heq
      · cases hr

/-- The bits of bytes, `bytesToBits`, after one more byte. -/
theorem bytesToBits_push (bs : Array UInt8) (b : UInt8) :
    bytesToBits (bs.push b) = bytesToBits bs ++ natToBits b.toNat 8 := by
  unfold bytesToBits
  rw [Array.foldl_push]

theorem bitsToByte_congr {x y : BitString} {i j : Nat} (h : ∀ k, k < 8 → x[i + k]! = y[j + k]!) :
    bitsToByte x i 8 = bitsToByte y j 8 := by
  rw [Compiled.bitsToByte_eq]
  simp only [Compiled.bitsToByte, if_true, Compiled.byteAt, Compiled.bitAt]
  have h0 := h 0 (by omega)
  rw [Nat.add_zero, Nat.add_zero] at h0
  rw [h0, h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

theorem bitsToByte_natToBits (b : UInt8) : bitsToByte (natToBits b.toNat 8) 0 8 = b := by
  have key : ∀ n : Fin 256, bitsToByte (natToBits n.1 8) 0 8 = UInt8.ofNat n.1 := by decide +kernel
  have := key ⟨b.toNat, b.toNat_lt⟩
  rw [this]
  exact UInt8.ofNat_toNat

/-- Induction on the bytes, one more at the end. -/
theorem bytes_induction {P : Array UInt8 → Prop} (h0 : P #[]) (h : ∀ bs b, P bs → P (bs.push b)) (bs : Array UInt8) : P bs := by
  have key : ∀ l : List UInt8, P l.reverse.toArray := by
    intro l
    induction l with
    | nil => exact h0
    | cons b l ih => rw [List.reverse_cons, ← List.push_toArray]; exact h _ b ih
  have := key bs.toList.reverse
  rwa [List.reverse_reverse, Array.toArray_toList] at this

theorem bytesToBits_sizeOf (bs : Array UInt8) : (bytesToBits bs).size = 8 * bs.size := by
  induction bs using bytes_induction with
  | h0 => rfl
  | h bs b ih => simp only [bytesToBits_push, Array.size_append, ih, Array.size_push, natToBits, Array.size_ofFn]; omega

theorem bitStringToBytesBE_eq_map (x : BitString) :
    bitStringToBytesBE x = ((List.range (x.size / 8)).map fun i => bitsToByte x (i * 8) 8).toArray := by
  unfold bitStringToBytesBE
  simp only [Id.run, Nat.sub_zero, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, pure_bind]
  rw [← List.range_eq_range']
  have : ∀ (l : List Nat) (a : Array UInt8), l.foldl (fun b i => b.push (bitsToByte x (i * 8) 8)) a =
      a ++ (l.map fun i => bitsToByte x (i * 8) 8).toArray := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons i l ih => intro a; rw [List.foldl_cons, ih]; simp
  exact (this _ _).trans (by simp)

/-- The bytes of the bits of bytes. -/
theorem bitStringToBytesBE_bytesToBits (bs : Array UInt8) : bitStringToBytesBE (bytesToBits bs) = bs := by
  induction bs using bytes_induction with
  | h0 => rfl
  | h bs b ih =>
    have hs := bytesToBits_sizeOf bs
    have hs' : (bytesToBits (bs.push b)).size / 8 = bs.size + 1 := by
      rw [bytesToBits_sizeOf, Array.size_push]; omega
    rw [bitStringToBytesBE_eq_map, hs']
    rw [bitStringToBytesBE_eq_map, hs, Nat.mul_div_cancel_left _ (by decide : 0 < 8)] at ih
    rw [List.range_succ, List.map_append, List.map_singleton, ← List.push_toArray]
    congr 1
    · refine Eq.trans ?_ ih
      congr 1
      refine List.map_congr_left fun i hi => bitsToByte_congr fun k hk => ?_
      rw [List.mem_range] at hi
      rw [bytesToBits_push, getElem!_def, getElem!_def, Array.getElem?_append_left (by omega)]
    · refine Eq.trans (bitsToByte_congr fun k hk => ?_) (bitsToByte_natToBits b)
      rw [bytesToBits_push, getElem!_def, getElem!_def, Array.getElem?_append_right (by omega)]
      congr 2
      omega

/-- The assumption holds of every collection if no other cell has the representation hash of `C`. -/
theorem LibHolds.of_unique {C : Cell} (h : ∀ c : Cell, c.hashBytes = C.hashBytes → c = C) (lib : Cell) :
    LibHolds C lib := fun root hr =>
  h root ((lookupLibraryIn?_hash hr).trans (bitStringToBytesBE_bytesToBits _))

/-- What violates the assumption is a second cell with the hash of `C`. -/
theorem LibHolds.of_not {C lib : Cell} (h : ¬LibHolds C lib) : ∃ c, c ≠ C ∧ c.hashBytes = C.hashBytes :=
  Classical.byContradiction fun hn => h fun root hr => Classical.byContradiction fun hne =>
    hn ⟨root, hne, (lookupLibraryIn?_hash hr).trans (bitStringToBytesBE_bytesToBits _)⟩

/-! ## The collections the VM is given -/

/-- A collection, if there is one, satisfies `Lib`. -/
@[reducible] def LibOk (Lib : Cell → Prop) (o : Option Cell) : Prop := ∀ l, o = some l → Lib l

/-- An account with libraries is one `Account.unpack` reads (`account_none` gives an account without). -/
theorem load_library (sa : Cell) (wc : Int) (addr : BitString) (sp : Bool) :
    OKo (fun a : Account => ∀ l, a.library = some l → Account.unpack sa wc addr sp = some a) (Account.load sa wc addr sp) := by
  unfold Account.load
  tx_vcg
  all_goals first
    | (intro _ h; cases h; done)
    | (cases Account.unpack sa wc addr sp with
       | none => trivial
       | some a => exact fun _ _ => rfl)

theorem newTx_libs (cfg : Config) (shardAccount inMsg : Cell) (kind : TxKind) (wc : Int) (addr addrBits : BitString)
    (lt now : Nat) (libs : Option Cell) :
    OKe (fun r : Tx × Array StoragePrices × SizeLimits × GasPrices × MsgPrices =>
        (∃ a, Account.load shardAccount wc addr (wc == -1 && cfg.isSpecialSmc addr) = some a ∧
          r.1.newLibrary = a.library) ∧ r.1.inMsgLibrary = none ∧ r.1.globalLibs = libs)
      (newTx cfg shardAccount inMsg kind wc addr addrBits lt now libs) := by
  unfold newTx
  tx_vcg
  all_goals tx_solve

theorem newTx_gv (cfg : Config) (shardAccount inMsg : Cell) (kind : TxKind) (wc : Int) (addr addrBits : BitString)
    (lt now : Nat) (libs : Option Cell) :
    OKe (fun r : Tx × Array StoragePrices × SizeLimits × GasPrices × MsgPrices => r.1.gv = cfg.globalVersion)
      (newTx cfg shardAccount inMsg kind wc addr addrBits lt now libs) := by
  unfold newTx
  tx_vcg
  all_goals tx_solve

theorem unpackInputMsg_lib (t : Tx) (sl : SizeLimits) (fwd : MsgPrices) :
    OKo (OKe fun u => u.inMsgLibrary = t.inMsgLibrary) (t.unpackInputMsg sl fwd) := by
  unfold Tx.unpackInputMsg
  tx_vcg
  all_goals rfl

theorem storagePhaseRun_lib (t : Tx) (pr : Array StoragePrices) (gas : GasPrices) (adj : Bool) :
    OKo (fun u => u.inMsgLibrary = t.inMsgLibrary) (t.storagePhaseRun pr gas adj) := by
  unfold Tx.storagePhaseRun
  tx_vcg
  all_goals rfl

theorem creditPhaseRun_lib (t : Tx) : OKe (OKo fun u => u.inMsgLibrary = t.inMsgLibrary) t.creditPhaseRun := by
  unfold Tx.creditPhaseRun
  tx_vcg
  all_goals rfl

/-- `u` has the libraries of `t`. -/
@[reducible] def Tx.SameLibs (t u : Tx) : Prop :=
  u.inMsgLibrary = t.inMsgLibrary ∧ u.newLibrary = t.newLibrary ∧ u.globalLibs = t.globalLibs

theorem Tx.SameLibs.trans {t u v : Tx} (h1 : t.SameLibs u) (h2 : u.SameLibs v) : t.SameLibs v :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem unpackInputMsg_libs {t u : Tx} {sl : SizeLimits} {fwd : MsgPrices} (h : t.unpackInputMsg sl fwd = some (.ok u)) :
    t.SameLibs u := by
  have ⟨⟨_, _, _, _, g⟩, ⟨_, _, l, _⟩, _⟩ := OKe_of (OKo_of (unpackInputMsg_spec t sl fwd) h) rfl
  exact ⟨OKe_of (OKo_of (unpackInputMsg_lib t sl fwd) h) rfl, l, g⟩

theorem storagePhaseRun_libs {t u : Tx} {pr : Array StoragePrices} {gas : GasPrices} {adj : Bool}
    (h : t.storagePhaseRun pr gas adj = some u) : t.SameLibs u := by
  have ⟨⟨⟨_, _, _, _, g⟩, _⟩, _, _, l, _⟩ := OKo_of (storagePhaseRun_spec t pr gas adj) h
  exact ⟨OKo_of (storagePhaseRun_lib t pr gas adj) h, l, g⟩

theorem creditPhaseRun_libs {t u : Tx} (h : t.creditPhaseRun = .ok (some u)) : t.SameLibs u := by
  have ⟨⟨⟨_, _, _, _, g⟩, _⟩, _, _, l, _⟩ := OKo_of (OKe_of (creditPhaseRun_spec t) h) rfl
  exact ⟨OKo_of (OKe_of (creditPhaseRun_lib t) h) rfl, l, g⟩

/-- The storage and credit phases keep the libraries. -/
theorem StorageCredit.libs {pr : Array StoragePrices} {gas : GasPrices} {nc : Bool} {t1 t2 : Tx}
    (h : StorageCredit pr gas nc t1 t2) : t1.SameLibs t2 := by
  rcases h with ⟨ts, hs, ⟨_, rfl⟩ | ⟨_, hc⟩⟩ | ⟨tc, hs, ⟨_, rfl⟩ | ⟨_, hc⟩⟩
  · exact storagePhaseRun_libs hs
  · exact (storagePhaseRun_libs hs).trans (creditPhaseRun_libs hc)
  · exact storagePhaseRun_libs hs
  · exact (creditPhaseRun_libs hc).trans (storagePhaseRun_libs hs)

theorem payGas_lib (t : Tx) (gas : GasPrices) (cp : ComputePhase) :
    OKe (fun r : Tx × ComputePhase => t.SameLibs r.1 ∧ r.1.inMsgState = t.inMsgState) (t.payGas gas cp) := by
  unfold Tx.payGas
  tx_vcg
  all_goals exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩

theorem checkInMsgStateHash_lib (t : Tx) :
    OKo (fun u => t.SameLibs u ∧ u.inMsgState = t.inMsgState) t.checkInMsgStateHash := by
  unfold Tx.checkInMsgStateHash
  tx_vcg
  all_goals exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩

/-- The library of the `StateInit` `s` of a message. -/
def stateLib (s : Option Cell) : Option Cell := (s.bind (Reader.runExact Account.Reader.stateInit)).bind (·.library)

/-- `unpack_msg_state` takes a library from the message's `StateInit` only. -/
theorem unpackMsgState_lib (t : Tx) (sl : SizeLimits) (libOnly : Bool) :
    OKp (fun r : Tx × Bool => (r.1.inMsgLibrary = t.inMsgLibrary ∨ r.1.inMsgLibrary = stateLib t.inMsgState) ∧
        (r.1.newLibrary = t.newLibrary ∨ r.1.newLibrary = stateLib t.inMsgState) ∧ r.1.globalLibs = t.globalLibs ∧
        r.1.inMsgState = t.inMsgState)
      (t.unpackMsgState sl libOnly) := by
  unfold Tx.unpackMsgState
  tx_vcg
  all_goals first
    | exact ⟨Or.inl rfl, Or.inl rfl, rfl, rfl⟩
    | (refine ⟨?_, ?_, rfl, rfl⟩ <;> first
        | exact Or.inl rfl
        | (refine Or.inr ?_; unfold stateLib; rw [‹t.inMsgState.bind _ = some _›]; rfl))

/-- The libraries of the transaction `u` in a compute phase from `t₀`. -/
@[reducible] def LibInv (Q : Option Cell → Prop) (t₀ u : Tx) : Prop :=
  Q u.inMsgLibrary ∧ Q u.newLibrary ∧ u.globalLibs = t₀.globalLibs ∧ u.inMsgState = t₀.inMsgState ∧
    Q (stateLib t₀.inMsgState)

set_option maxHeartbeats 4000000 in
theorem computePhaseRun_libs (Q : Option Cell → Prop) (t₀ : Tx) (gas : GasPrices) (sl : SizeLimits) (seed : BitString)
    (h : LibInv Q t₀ t₀) :
    OKe (OKo (fun u => LibInv Q t₀ u)) (t₀.computePhaseRun gas sl seed) := by
  unfold Tx.computePhaseRun
  tx_vcg keep_jps
  tx_jp_spec [LibInv Q t₀]
  all_goals tx_vcg_inv [LibInv Q t₀]
  all_goals try trivial
  all_goals tx_specs [payGas_lib, checkInMsgStateHash_lib, unpackMsgState_lib]
  all_goals tx_close [Tx.inMsgLibrary, Tx.newLibrary, Tx.globalLibs, Tx.inMsgState] [LibInv, Tx.SameLibs]

/-- `u` has the global version of `t₀`. -/
@[reducible] def GvInv (t₀ u : Tx) : Prop := u.gv = t₀.gv

theorem payGas_gv (t : Tx) (gas : GasPrices) (cp : ComputePhase) :
    OKe (fun r : Tx × ComputePhase => r.1.gv = t.gv) (t.payGas gas cp) := by
  unfold Tx.payGas
  tx_vcg
  all_goals rfl

theorem checkInMsgStateHash_gv (t : Tx) : OKo (fun u => u.gv = t.gv) t.checkInMsgStateHash := by
  unfold Tx.checkInMsgStateHash
  tx_vcg
  all_goals rfl

theorem unpackMsgState_gv (t : Tx) (sl : SizeLimits) (libOnly : Bool) :
    OKp (fun r : Tx × Bool => r.1.gv = t.gv) (t.unpackMsgState sl libOnly) := by
  unfold Tx.unpackMsgState
  tx_vcg
  all_goals rfl

set_option maxHeartbeats 4000000 in
theorem computePhaseRun_gv (t₀ : Tx) (gas : GasPrices) (sl : SizeLimits) (seed : BitString) :
    OKe (OKo (fun u => u.gv = t₀.gv)) (t₀.computePhaseRun gas sl seed) := by
  unfold Tx.computePhaseRun
  tx_vcg keep_jps
  tx_jp_spec [GvInv t₀]
  all_goals tx_vcg_inv [GvInv t₀]
  all_goals try trivial
  all_goals tx_specs [payGas_gv, checkInMsgStateHash_gv, unpackMsgState_gv]
  all_goals tx_close [Tx.gv] [GvInv]

/-- **What the VM is given satisfies `Lib`** if the transaction does (`LibsOf`), for the phases up to the compute phase, which
ends in `t3`. -/
theorem vmLibs_of {Lib : LibCond} {cfg : Config} {configRoot sa inMsg : Cell} {kind : TxKind} {wc : Int} {addr addrBits : BitString}
    {lt now : Nat} {libs : Option Cell} {pr : Array StoragePrices} {gas : GasPrices} {sl : SizeLimits} {fwd : MsgPrices}
    {seed : BitString} {t0 t2 t3 tf : Tx}
    (hnew : newTx cfg sa inMsg kind wc addr addrBits lt now libs = .ok (t0, pr, sl, gas, fwd))
    (h02 : t0.SameLibs t2) (hc : t2.computePhaseRun gas sl seed = .ok (some t3)) (hin : tf.inMsgState = t2.inMsgState)
    (hl : LibsOf Lib configRoot sa libs tf) (hv : Lib.ver t3.gv) : Lib.Of t3.gv t3.vmLibs := by
  obtain ⟨⟨a, hu, hla⟩, hm0, hg0⟩ := OKe_of (newTx_libs cfg sa inMsg kind wc addr addrBits lt now libs) hnew
  obtain ⟨e1, e2, e3⟩ := h02
  dsimp only at hla hm0 hg0
  have h : LibInv (LibOk Lib.lib) t2 t2 := by
    refine ⟨?_, ?_, rfl, rfl, ?_⟩
    · rw [e1, hm0]; intro l h; cases h
    · rw [e2, hla]; intro l h; exact hl.own _ _ _ a l (OKo_of (load_library _ _ _ _) hu l h) h
    · intro l h
      unfold stateLib at h
      rw [← hin] at h
      cases hs : tf.inMsgState.bind (Reader.runExact Account.Reader.stateInit) with
      | none => rw [hs] at h; cases h
      | some si => rw [hs] at h; exact hl.msg si l hs h
  obtain ⟨h1, h2, h3, -, -⟩ := OKo_of (OKe_of (computePhaseRun_libs (LibOk Lib.lib) t2 gas sl seed h) hc) rfl
  refine ⟨hv, fun l hm => ?_⟩
  unfold Tx.vmLibs at hm
  rw [Array.mem_append] at hm
  rcases hm with hm | hm
  · split at hm
    · simp only [Array.mem_filterMap, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false, id] at hm
      obtain ⟨o, rfl | rfl, ho⟩ := hm
      · exact h1 l ho
      · exact h2 l ho
    · simp at hm
  · rw [h3, e3, hg0] at hm
    cases libs with
    | none => simp at hm
    | some g =>
      simp only [Option.toArray_some, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm
      exact hl.pub _ rfl

/-! ## The global version of the VM -/

theorem gv_of_msg {cfg : Config} {sa inMsg : Cell} {wc : Int} {addr addrBits : BitString} {lt now : Nat} {libs : Option Cell}
    {pr : Array StoragePrices} {gas : GasPrices} {sl : SizeLimits} {fwd : MsgPrices} {seed : BitString} {nc : Bool} {t0 t1 t2 t3 : Tx}
    (hnew : newTx cfg sa inMsg .ord wc addr addrBits lt now libs = .ok (t0, pr, sl, gas, fwd))
    (hin : t0.unpackInputMsg sl fwd = some (.ok t1)) (hsc : StorageCredit pr gas nc t1 t2)
    (hc : t2.computePhaseRun gas sl seed = .ok (some t3)) : t3.gv = cfg.globalVersion := by
  have h0 := OKe_of (newTx_gv cfg sa inMsg .ord wc addr addrBits lt now libs) hnew
  have ⟨⟨_, _, _, g1, _⟩, _⟩ := OKe_of (OKo_of (unpackInputMsg_spec t0 sl fwd) hin) rfl
  have g3 := OKo_of (OKe_of (computePhaseRun_gv t2 gas sl seed) hc) rfl
  rw [g3, ← h0, ← g1]
  rcases hsc with ⟨ts, hs, ⟨_, rfl⟩ | ⟨_, hcr⟩⟩ | ⟨tc, hs, ⟨_, rfl⟩ | ⟨_, hcr⟩⟩
  · exact (OKo_of (storagePhaseRun_spec t1 pr gas false) hs).1.1.2.2.2.1
  · exact ((OKo_of (OKe_of (creditPhaseRun_spec ts) hcr) rfl).1.1.2.2.2.1).trans
      (OKo_of (storagePhaseRun_spec t1 pr gas false) hs).1.1.2.2.2.1
  · exact (OKo_of (storagePhaseRun_spec _ pr gas nc) hs).1.1.2.2.2.1
  · exact ((OKo_of (storagePhaseRun_spec tc pr gas nc) hs).1.1.2.2.2.1).trans
      (OKo_of (OKe_of (creditPhaseRun_spec t1) hcr) rfl).1.1.2.2.2.1

theorem gv_of_tickTock {cfg : Config} {sa inMsg : Cell} {kind : TxKind} {wc : Int} {addr addrBits : BitString} {lt now : Nat}
    {libs : Option Cell} {pr : Array StoragePrices} {gas : GasPrices} {sl : SizeLimits} {fwd : MsgPrices} {seed : BitString}
    {t0 t2 t3 : Tx} (hnew : newTx cfg sa inMsg kind wc addr addrBits lt now libs = .ok (t0, pr, sl, gas, fwd))
    (hs : t0.storagePhaseRun pr gas false = some t2) (hc : t2.computePhaseRun gas sl seed = .ok (some t3)) :
    t3.gv = cfg.globalVersion := by
  have h0 := OKe_of (newTx_gv cfg sa inMsg kind wc addr addrBits lt now libs) hnew
  have g3 := OKo_of (OKe_of (computePhaseRun_gv t2 gas sl seed) hc) rfl
  rw [g3, ← h0]
  exact (OKo_of (storagePhaseRun_spec t0 pr gas false) hs).1.1.2.2.2.1

end TvmLean.Tx
