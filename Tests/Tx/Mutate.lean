import Tests.Tx.Real
import Tests.Tx.Coverage

/-!
# Transactions with a changed cell

The cases of the suites, each with one to three random changes somewhere in the account, the message, a parameter of the
configuration, the libraries or the code (so in the action lists the code writes): a bit flipped, a run of bits set or
cleared, bits cut off or added, a reference dropped, doubled, moved or replaced, a cell replaced by its library cell. The
TL-B readers and validators of C++ and of the model must take or refuse the same cells, and the transactions must be the same.
C++ aborts on some of them (an exception nothing catches): the oracle must run each in a process of its own
(`txoracle.py --isolate`).
-/

namespace Tests.Tx.Mutate

open TvmLean TvmLean.Tx

/-- A cell with the bits and the references changed, the same kind. -/
def mkLike (c : Cell) (bits : BitString) (refs : Array Cell) : Cell := Cell.mkOrdinary bits refs

/-- One random change of `c` itself; `pool`: cells to put in place of a reference. -/
def mutateHere (c : Cell) (pool : Array Cell) (rng : StdGen) : Cell × StdGen := Id.run do
  let n := c.bits.size
  let (k, rng) := randNat rng 0 15
  if k ≤ 5 && n > 0 then
    -- the first bits are tags, flags and lengths: half of the flips are there
    let (hi, rng) := randBool rng
    let (i, rng) := randNat rng 0 (if hi then Nat.min (n - 1) 40 else n - 1)
    return (mkLike c (c.bits.set! i (!c.bits[i]!)) c.refs, rng)
  else if k ≤ 7 && n > 0 then
    let (i, rng) := randNat rng 0 (n - 1)
    let (len, rng) := pick rng #[4, 8, 16, 32, 64, 120]
    let (b, rng) := randBool rng
    let mut bits := c.bits
    for j in [i:Nat.min n (i + len)] do bits := bits.set! j b
    return (mkLike c bits c.refs, rng)
  else if k = 8 && n > 0 then
    let (d, rng) := pick rng #[1, 2, 8, 32]
    return (mkLike c (c.bits.extract 0 (n - d)) c.refs, rng)
  else if k = 9 && n < 1000 then
    let (d, rng) := pick rng #[1, 2, 8, 20]
    let (b, rng) := randBool rng
    return (mkLike c (c.bits ++ Array.replicate d b) c.refs, rng)
  else if k = 10 && c.refs.size > 0 then
    let (i, rng) := randNat rng 0 (c.refs.size - 1)
    return (mkLike c c.bits (c.refs.eraseIdx! i), rng)
  else if k = 11 && c.refs.size < 4 then
    let (r, rng) := pick rng (pool.push Cell.empty)
    let (i, rng) := randNat rng 0 c.refs.size
    return (mkLike c c.bits (c.refs.extract 0 i ++ #[r] ++ c.refs.extract i 4), rng)
  else if k = 12 && c.refs.size > 1 then
    let (i, rng) := randNat rng 0 (c.refs.size - 2)
    return (mkLike c c.bits ((c.refs.set! i c.refs[i + 1]!).set! (i + 1) c.refs[i]!), rng)
  else if k = 13 && c.refs.size > 0 then
    let (r, rng) := pick rng (pool.push Cell.empty)
    let (i, rng) := randNat rng 0 (c.refs.size - 1)
    return (mkLike c c.bits (c.refs.set! i r), rng)
  else if k = 14 && c.refs.size > 0 then
    let (i, rng) := randNat rng 0 (c.refs.size - 1)
    return (mkLike c c.bits (c.refs.set! i (libraryCellOf c.refs[i]!)), rng)
  else
    -- a bit inserted or removed: all that follows is read one bit off
    let (i, rng) := randNat rng 0 n
    let (b, rng) := randBool rng
    if n < 1000 && b then return (mkLike c (c.bits.extract 0 i ++ #[b] ++ c.bits.extract i n) c.refs, rng)
    return (mkLike c (c.bits.extract 0 i ++ c.bits.extract (i + 1) n) c.refs, rng)

/-- One random change in the tree of `c`, `fuel` levels down at most; a special cell is not entered (its hash or its
children would not match). -/
def mutate : Nat → Cell → Array Cell → StdGen → Cell × StdGen
  | 0, c, pool, rng => mutateHere c pool rng
  | fuel + 1, c, pool, rng =>
    let (d, rng) := randNat rng 0 3
    if d = 0 || c.refs.isEmpty then mutateHere c pool rng
    else
      let (i, rng) := randNat rng 0 (c.refs.size - 1)
      let r := c.refs[i]!
      if r.special then mutateHere c pool rng
      else
        let (r', rng) := mutate fuel r (pool ++ c.refs) rng
        (mkLike c c.bits (c.refs.set! i r'), rng)

/-- Whether the cell can go to C++ as a bag of cells: at most 1023 bits and 4 references everywhere, of level 0. -/
def sendable (c : Cell) : Bool :=
  match c.computeLevelInfo? with
  | .ok _ => c.levelMask == 0
  | .error _ => false

/-- The parameters of the configuration a transaction reads. -/
def readParams : Array Nat := #[0, 5, 8, 12, 14, 18, 19, 20, 21, 24, 25, 31, 43, 44, 45]

/-- `c` with one to three random changes. -/
def mutateCase (c : TxCase) (i : Nat) (rng0 : StdGen) : TxCase × StdGen := Id.run do
  let mut rng := rng0
  let name := c.name
  let mut c := c
  -- what was changed: `a` the account, `m` the message, `p<n>` a parameter, `l` the libraries
  let mut what := ""
  let (n, r) := pick rng #[1, 1, 1, 2, 3]
  rng := r
  for _ in [0:n] do
    let (w, r) := randNat rng 0 19
    let pool := #[c.msg, Cell.empty]
    if w ≤ 8 then
      let (m, r) := mutate 6 c.account pool r
      rng := r
      if sendable m then
        c := { c with account := m }
        what := what ++ "a"
    else if w ≤ 16 then
      let (m, r) := mutate 6 c.msg pool r
      rng := r
      if sendable m then
        c := { c with msg := m }
        what := what ++ "m"
    else if w ≤ 18 then
      let (p, r) := pick r readParams
      rng := r
      if let some v := dictGet (some c.config) (natToBits p 32) then
        if v.haveRefs 1 then
          let (m, r) := mutate 3 v.cell.refs[v.refPos]! #[] rng
          rng := r
          if sendable m then
            c := { c with config := withParam c.config p m }
            what := what ++ s!"p{p}"
    else
      rng := r
      if let some l := c.libs then
        let (m, r) := mutate 3 l pool rng
        rng := r
        if sendable m then
          c := { c with libs := some m }
          what := what ++ "l"
  return ({ c with name := s!"mutate/{i}/{what}/{name}" }, rng)

/-- `count` changed cases of `base`. -/
def mutatedCases (base : Array TxCase) (count seed : Nat) : Array TxCase := Id.run do
  let mut rng := mkStdGen seed
  let mut out := #[]
  for i in [0:count] do
    let (k, r) := randNat rng 0 (base.size - 1)
    rng := r
    if let some b := base[k]? then
      let (c, r) := mutateCase b i rng
      out := out.push c
      rng := r
  return out

/-- `count` cases of `base` under another global version (0..16, drawn at random), with the capabilities 46; half of them
changed too. Contracts of the mainnet so run in versions they never ran in. -/
def reversionedCases (base : Array TxCase) (count seed : Nat) : Array TxCase := Id.run do
  let mut rng := mkStdGen seed
  let mut out := #[]
  for i in [0:count] do
    let (k, r) := randNat rng 0 (base.size - 1)
    let (v, r) := randNat r 0 16
    let (m, r) := randBool r
    rng := r
    if let some b := base[k]? then
      let b := { b with config := withVersion b.config v 46, name := s!"v{v}/{b.name}" }
      if m then
        let (c, r) := mutateCase b i rng
        out := out.push c
        rng := r
      else out := out.push { b with name := s!"version/{i}/{b.name}" }
  return out

end Tests.Tx.Mutate
