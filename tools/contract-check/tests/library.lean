
/-! # The assumption on the libraries, used

Put by `tests/run.py` (`library_assumption_used`) after the module that `contract-check tolk/counter.boc tolk/counter.lean --name
LibraryUsed --as-library` generates: the theorem of that module applied to one transaction of the model, `emulate` of a
message that deploys the contract with the library cell as its code and asks it to count, once with the library among the
masterchain's public ones and once without it. Every premise on the transaction but the version of the configuration (evaluated below), the assumption on the libraries
too, is proved here for these very cells; that the transaction runs is evaluated below (`#eval`): with the library the contract
runs and counts, without it the compute phase fails and nothing is stored. -/

namespace TvmLean.Contracts.Checked.LibraryUsed

open TvmLean TvmLean.Tx

set_option Elab.async false
set_option maxRecDepth 100000

/-- The owner, `addr_std$10`, workchain 0. -/
def owner : Layout.Addr := ⟨0, 0x1111⟩
def addrBits (hash : Nat) : BitString := natToBits 2 2 ++ natToBits 0 1 ++ natToBits 0 8 ++ natToBits hash 256
/-- The data: the owner and the counter 5. -/
def data0 : Cell := Cell.mkOrdinary (addrBits 0x1111 ++ natToBits 5 64) #[]
/-- The `StateInit` with the library cell as the code: no prefix, no tick-tock, the code, the data, no library. -/
def init0 : Cell := Cell.mkOrdinary #[false, false, true, true, false] #[codeCell, data0]
/-- Its hash, the address (checked below). -/
def address : Nat := ADDRESS
/-- An internal message to this address with 1 TON, `init0` by reference and the body `Increase 7` in place. -/
def msg0 : Cell := Cell.mkOrdinary (#[false, true, false, false] ++ addrBits 0x2222 ++ addrBits address ++ natToBits 4 4 ++
  natToBits 1000000000 32 ++ #[false] ++ natToBits 0 4 ++ natToBits 0 4 ++ natToBits 0 64 ++ natToBits 0 32 ++
  #[true, true] ++ #[false] ++ natToBits 1 32 ++ natToBits 7 32) #[init0]
/-- Public libraries with the code alone: a dictionary of one key, its label `hml_long$10`, the value a reference. -/
def libs0 : Cell := Cell.mkOrdinary (natToBits 2 2 ++ natToBits 256 9 ++ bytesToBits code.hashBytes ++ natToBits 0 2) #[code]

/-- The library is found: the assumption is of a collection that has the code. -/
theorem found : lookupLibraryIn? (bytesToBits code.hashBytes) libs0 = some code := by fast_decide

theorem libs0_holds : LibHolds code libs0 := fun _ h => (Option.some.inj (found.symm.trans h)).symm

theorem init_read : (readInMsg msg0).bind (·.init) = some init0 := by fast_decide
theorem state_read : (Reader.runExact Account.Reader.stateInit init0).map (fun si => (si.code, si.data, si.library)) =
    some (some codeCell, some data0, none) := by fast_decide
theorem data0_inv : Inv owner (some data0) := by
  unfold Inv
  check_data_holds []

/-- The theorem of the module, for one transaction from no account, whatever public libraries satisfy the assumption. -/
theorem one_transaction {configRoot tx acc : Cell} {now lt : Nat} {seed hash : BitString} {libs : Option Cell}
    (hver : ∀ cfg, Config.decode configRoot = some cfg → 9 ≤ cfg.globalVersion) (hl : ∀ l, libs = some l → LibHolds code l) (hh : hash.size = 256)
    (he : emulate configRoot (noAccount hash 0) msg0 now lt seed libs = .ok tx acc) :
    Good (fun code' data => code' = some codeCell ∧ Inv owner data) (shardAccountCell acc hash lt) := by
  obtain ⟨tf, sl, t', hf, hc⟩ := emulate_step configRoot (noAccount hash 0) msg0 now lt seed libs he
  have hm : ∀ m c, readInMsg msg0 = some m → m.init = some c → c = init0 := fun m c h1 h2 => by
    have h := init_read
    rw [h1] at h
    exact Option.some.inj (h2.symm.trans h)
  have hs : ∀ si, Reader.runExact Account.Reader.stateInit init0 = some si →
      si.code = some codeCell ∧ si.data = some data0 ∧ si.library = none := fun si h1 => by
    have h := state_read
    rw [h1] at h
    simpa using h
  refine reachable owner (Start := (· = noAccount hash 0)) (Init := (· = init0)) ?_ ?_
    (.step (.start rfl) (.ord hash lt he hf hc (hf.deployOK hm) hh (hf.libsOf hver hl ?_ ?_)))
  · rintro _ rfl; exact noAccount_good _ hh 0
  · rintro c si rfl hsi
    exact ⟨(hs si hsi).1, by rw [(hs si hsi).2.1]; exact data0_inv⟩
  · intro wc addr sp a l ha hal
    exact absurd hal (by rw [noAccount_library hh 0 ha]; exact fun h => by cases h)
  · intro m c si l h1 h2 h3 h4
    obtain rfl := hm m c h1 h2
    rw [(hs si h3).2.2] at h4; cases h4

/-- With the library. -/
theorem present {configRoot tx acc : Cell} {now lt : Nat} {seed hash : BitString} (hh : hash.size = 256)
    (hver : ∀ cfg, Config.decode configRoot = some cfg → 9 ≤ cfg.globalVersion)
    (he : emulate configRoot (noAccount hash 0) msg0 now lt seed (some libs0) = .ok tx acc) :
    Good (fun code' data => code' = some codeCell ∧ Inv owner data) (shardAccountCell acc hash lt) :=
  one_transaction hver (fun l h => by cases h; exact libs0_holds) hh he

/-- Without it. -/
theorem absent {configRoot tx acc : Cell} {now lt : Nat} {seed hash : BitString} (hh : hash.size = 256)
    (hver : ∀ cfg, Config.decode configRoot = some cfg → 9 ≤ cfg.globalVersion)
    (he : emulate configRoot (noAccount hash 0) msg0 now lt seed none = .ok tx acc) :
    Good (fun code' data => code' = some codeCell ∧ Inv owner data) (shardAccountCell acc hash lt) :=
  one_transaction hver (fun l h => by cases h) hh he

#print axioms present
#print axioms absent

/-- The status and the counter of the account that the transaction leaves. -/
def counterAfter (configRoot : Cell) (libs : Option Cell) : Except String (Bool × Option Nat) :=
  match emulate configRoot (noAccount (natToBits 0 256) 0) msg0 1700000000 1000000 (natToBits 1 256) libs with
  | .ok _ acc => match Account.unpack (shardAccountCell acc (natToBits 0 256) 1000000) 0 (natToBits address 256) false with
    | some a => .ok (a.status == .active, a.data.map fun d => bitsToNat (d.bits.extract 267 331))
    | none => .error "the account written does not read"
  | .externalNotAccepted c => .error s!"not accepted {c}"
  | .failed s => .error s
  | .unsupported s => .error s

def check : IO Unit := do
  let .ok cfg := stdBocDeserialize (← IO.FS.readBinFile "CONFIG") | throw (IO.userError "config")
  let some c := Config.decode cfg | throw (IO.userError "the configuration")
  unless 9 ≤ c.globalVersion do throw (IO.userError s!"the global version is {c.globalVersion}")
  unless bytesToBits init0.hashBytes == natToBits address 256 do
    throw (IO.userError s!"the address is {bitsToNat (bytesToBits init0.hashBytes)}")
  let shown (libs : Option Cell) : String := match counterAfter cfg libs with
    | .ok (active, n) => s!"active {active}, the counter {n}"
    | .error e => e
  IO.println s!"with the library: {shown (some libs0)}"
  IO.println s!"without it: {shown none}"

#eval check

end TvmLean.Contracts.Checked.LibraryUsed
