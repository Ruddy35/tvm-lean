import Tests.Harness.Splice
import Tests.Tx.Verdict

/-!
# Transactions whose contracts are put together from the oracle cases of all suites

`Tests.Splice` joins programs of the suites and runs them in the VM alone. Here such a program, each piece on the stack of its
case and under a handler, is the code of an account, maybe after `ACCEPT` and with random output actions before, between or
after the pieces; the rest of the transaction is random too: global version, a variant of the configuration, the account
(workchain, state, balance, debts, extra currencies, libraries, anycast, tick-tock flags), the message (internal, external,
bounced, with a `StateInit`), or a tick-tock transaction; and in a third of the cases random cells are changed
(`Tests.Tx.Mutate`). So every instruction runs on the `c7` a transaction gives, on its gas limits and credit, and what it leaves
in the registers, in the gas and in the set of loaded libraries goes on into the action phase, the fees and the bounce.
-/

namespace Tests.Tx.SpliceTx

open TvmLean TvmLean.Tx Tests.Tx

/-- The program of one to three cases and up to two random actions, and the libraries of one of the cases. -/
def program (pool : Array (OracleCase × Cell)) (rng0 : StdGen) : Cell × Option Cell × Cell × StdGen := Id.run do
  let mut rng := rng0
  let cellOf (is : List Instr) : Cell := let (b, r) := Splice.instrBits is; Cell.mkOrdinary b r
  let (accepts, r) := randNat rng 0 3
  let (n, r) := pick r #[1, 1, 2, 2, 3]
  rng := r
  let mut codes : List Cell := if accepts > 0 then [cellOf [.tonEnvOp .accept]] else []
  let mut libs : Option Cell := none
  let mut value : Cell := (({} : W).uint 0xabcd 16).cell
  for _ in [0:n] do
    let (act, r) := randNat rng 0 3
    rng := r
    if act = 0 then
      let (a, r) := randAction rng
      rng := r
      codes := codes ++ [asm a]
    let (k, r) := randNat rng 0 (pool.size - 1)
    rng := r
    if let some (c, code) := pool[k]? then
      let (flips, r) := pick rng #[0, 0, 0, 0, 1, 2]
      let (code, r) := Splice.flipBits code flips r
      rng := r
      if let some l := c.initLibraries[0]? then libs := some l
      for v in c.initStack do if let .cell x := v then value := x
      -- a third without the handler: the exception ends the VM
      let (bare, r) := randNat rng 0 2
      rng := r
      match Splice.separate [(code, c.initStack)] with
      | some ps => codes := codes ++ (if bare = 0 then ps.dropLast ++ [code] else ps)
      | none => codes := codes ++ [code]
  let (w, r) := pick rng #[0, 1, 2, 3, 4, 9, 9, 9, 9, 9]
  rng := r
  let (act, r) := randNat rng 0 2
  rng := r
  if act = 0 then
    let (a, r) := randAction rng
    rng := r
    codes := codes ++ [asm a]
  let (code, _, r) := Splice.maybeInRunvm (Splice.wrap (Splice.chainCode codes) w) rng
  rng := r
  return (code, libs, value, rng)

/-- An amount: small, random, or at the edge of what the balance or the gas prices make of it. -/
def amount (rng : StdGen) : Nat × StdGen :=
  let (k, rng) := randNat rng 0 9
  if k ≤ 6 then randAmount rng
  else if k = 7 then pick rng #[1, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64, 2 ^ 100, 2 ^ 119, 2 ^ 120 - 1]
  else let (a, rng) := randAmount rng; randNat rng 0 (a + 400)

/-- One random transaction. -/
def randCase (cfg0 : Cell) (pool : Array (OracleCase × Cell)) (i : Nat) (rng0 : StdGen) : TxCase × StdGen := Id.run do
  let (v, rng) := randNat rng0 0 16
  let variants := (("plain", withVersion cfg0 v 46) :: configVariants cfg0 v).toArray
  let (cv, rng) := randNat rng 0 (2 * variants.size)
  let (cname, cfg) := variants[cv]?.getD variants[0]!
  let (code, libs, value, rng) := program pool rng
  let (dk, rng) := randNat rng 0 2
  let data := if dk = 0 && value.bits.size ≤ 1023 then value else (({} : W).uint 0xabcd 16).cell
  let (mc, rng) := randNat rng 0 4
  let wc : Int := if mc = 0 then -1 else 0
  let (kind, rng) := randNat rng 0 11
  let (bal, rng) := amount rng
  let (paidAgo, rng) := pick rng #[0, 1, 100, 100000, 10000000, 1700000200]
  let (due, rng) := pick rng #[0, 0, 0, 0, 7000, 2000000000]
  let (value, rng) := amount rng
  let (bounce, rng) := randBool rng
  let (mkind, rng) := randNat rng 0 9
  let (bodyBits, rng) := randNat rng 0 200
  let (accX, rng) := pick rng #[none, none, extra2, extra3]
  let (msgX, rng) := pick rng #[none, none, extraOf [(7, amt 1)], extraOf [(100, amt 5), (3, amt 77)]]
  let (flags, rng) := pick rng #[0, 0, 0, 1, 2, 3, 4]
  let (lib, rng) := pick rng #[none, none, none, simpleLibs true [LibLoads.libA, LibLoads.libB], simpleLibs false [code]]
  let (global, rng) := randNat rng 0 3
  let libs := if global = 0 then globalLibsOf [LibLoads.libA, LibLoads.libC] else libs
  let (special, rng) := pick rng #[none, none, some (true, false), some (true, true)]
  let (fpl, rng) := pick rng #[none, none, none, none, some 0, some 8, some 30]
  let (bounced, rng) := randNat rng 0 9
  let (codeLib, rng) := randNat rng 0 15
  -- the code as a library cell, found in the global libraries or not
  let (code, libs) := if codeLib = 0 then (libraryCellOf code, globalLibsOf [code]) else (code, libs)
  let a := natToBits 0x1111111111111111111111111111111111111111111111111111111111111111 256
  let si := Cov.stateInitX (some code) (some data) fpl special lib
  let siAddr := bytesToBits si.hashBytes
  let (addr, st, init) :=
    if kind ≤ 6 then (a, AccState.active code data, none)
    else if kind = 7 then (siAddr, AccState.uninit, some si)
    else if kind = 8 then (siAddr, AccState.none, some si)
    else if kind = 9 then (siAddr, AccState.frozen siAddr, some si)
    else if kind = 10 then (siAddr, AccState.active code data, some si)
    else (a, AccState.frozen (natToBits 99 256), none)
  let none? := kind = 8
  let acc := mkAccount wc addr st (if none? then 0 else bal) (1700000200 - paidAgo) (if none? then 0 else due)
    (if none? then 0 else 1000) (if none? then none else accX) (library := lib) (special := special)
    (fpl := if kind = 10 then fpl else none)
  let body := natToBits 0x12345678 32 ++ natToBits 0 bodyBits
  let msg := if mkind ≤ 1 then extMsg wc addr init body
    else intMsg wc addr value bounce init body (extraFlags := flags) (extra := msgX) (bounced := bounced = 0)
      (src := if mkind = 2 then (-1, a) else (0, Cov.src0))
  let c : TxCase :=
    { name := s!"splice/{i}/v{v}/{cname}/k{kind}", config := cfg, account := acc, msg, now := 1700000200, lt := 3000000, seed, libs }
  let c := if mkind = 9 && kind ≤ 6 then { c with tickTock := some bounce } else c
  let (m, rng) := randNat rng 0 2
  if m = 0 then return Mutate.mutateCase c i rng
  return (c, rng)

/-- `count` random transactions; those with a cell that cannot be sent are left out. -/
def spliceCases (cfg0 : Cell) (pool : Array (OracleCase × Cell)) (count seed : Nat) : Array TxCase := Id.run do
  let mut rng := mkStdGen seed
  let mut out := #[]
  for i in [0:count] do
    let (c, r) := randCase cfg0 pool i rng
    rng := r
    let ok (x : Cell) : Bool := x.depthLe Cell.maxDepth && Mutate.sendable x
    if ok c.account && ok c.msg && ok c.config && c.libs.all ok then
      out := out.push c
  return out

/-- `--splice-tx count/seed`. -/
def run (cases : Array OracleCase) (count seed : Nat) : IO UInt32 := do
  let cfgFile := "tools/txoracle/testnet-config.b64"
  let cfg ← match stdBocDeserialize (base64Decode (← IO.FS.readFile cfgFile).trim) with
    | .ok c => pure c
    | .error _ => throw (IO.userError s!"cannot read {cfgFile}")
  let pool := Splice.poolOf cases
  runBatches "spliced" (spliceCases cfg pool) count seed

end Tests.Tx.SpliceTx
