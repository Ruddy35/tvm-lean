import TvmLean.Proofs.DecEq
import TvmLean.Proofs.Tx.Rules
import TvmLean.Proofs.Exec.Spec.CellExt
import TvmLean.Proofs.Exec.Spec.Crypto
import TvmLean.Proofs.Exec.Dict.Map
import TvmLean.Proofs.Exec.FineAddr

/-!
# Rules for any contract

Rules (TvmLean/Proofs/Tx/Rules.lean) that speak of no contract in particular, only of where in the data it keeps a public
key, a counter, an address: numbers a tool finds by running the code (`contract-check --standard`), and which decide
nothing: a rule with wrong numbers is one that is not proved.

Who may do something is a list of `Who`: the holder of a key of the data, an address of the data, or of a list in the data, a
contract deployed with a code the data holds (`Authorised who`: the message comes from one of them).

* `ExternalSigned who`: an external message takes effect only so signed (with nobody: none ever takes effect);
* `CounterGuard s w q`: an external message takes effect only if it carries the counter the data has, which then grows,
  and no transaction makes it smaller. **`no_replay`: then an external message that took effect once never does again**, in
  any state reachable by transactions, as long as the account is not deployed anew (`no_replay_while`: while the code is this one);
* `FieldKept s who`, `RestKept l who`, `DataKept who`: the field at the place `s` of the data, all bits after the fields `l`
  and the references, all of the data, change only by an authorised message (with nobody: never);
* `SendsBy who`: only an authorised message makes the contract send anything; `SendsTo places`: whatever it sends goes to one
  of these addresses of the data; `SendsBack who`: to others than the authorised, only to the sender of the message it
  answers; `SendsWithin who`: and with no more than the message brought;
* `CodeBy who`: a code is installed only by an authorised message.

These speak of messages that take effect. A run that fails changes nothing, but the account may have paid for it:
`Check.RunsPay code P (Authorised who)` (TvmLean/Proofs/Check/Rules.lean), of every run on an external message whatever its end:
it comes to `ACCEPT` or `SETGASLIMIT` only if the message is of `who`; before that nobody pays.

What they do not say: that the owner of the key or of the address is who the author meant, that an authorised message can
do no harm, that the contract can always be used, or that it is without other faults. A contract may break one and be sound
(one that anybody may tell to count).
-/

namespace TvmLean.Tx

/-! ## Places in the data -/

/-- A field of the data by the bits it takes, from the bit it starts at. -/
inductive Part where
  /-- `n` bits: a number, a key, a standard address (267) -/
  | bits (n : Nat)
  /-- an amount (`VarUInteger 16`): its length in bytes in 4 bits, then its bytes -/
  | coins
  /-- a standard address or none (`addr_none$00`) -/
  | optAddr
  /-- an address of any form (`MsgAddress`: none, external, standard, variable), as `LDMSGADDR` reads it -/
  | msgAddr
  deriving DecidableEq, Repr

/-- The bits the `MsgAddress` at the bit `p` of the cell `c` takes, as the TVM reads it at the versions before 10, which know
every form of it; those up to the end of the cell if there is none. -/
def msgAddrSize (c : Cell) (p : Nat) : Nat :=
  match Slice.skipMessageAddr ⟨c, p, 0⟩ 0 with
  | .ok s => s.bitPos - p
  | .error _ => c.bits.size - p

/-- The bits the part takes at the bit `p` of the cell `c`. -/
def Part.size (c : Cell) (p : Nat) : Part → Nat
  | .bits n => n
  | .coins => 4 + 8 * bitsToNat (c.bits.extract p (p + 4))
  | .optAddr => if c.bits.extract p (p + 2) = #[false, false] then 2 else 267
  | .msgAddr => msgAddrSize c p

/-- The bit after the parts `l` of the cell `c`, the first of them at the bit `p`. -/
def endOf (c : Cell) : List Part → (p : Nat) → Nat
  | [], p => p
  | k :: l, p => endOf c l (p + k.size c p)

/-- A field of the data: the parts before it, from the start of the cell, and itself. -/
structure Place where
  after : List Part
  part : Part
  deriving DecidableEq, Repr

/-- The bits at the place `s` of the cell `c`. -/
def Place.get (s : Place) (c : Cell) : BitString :=
  c.bits.extract (endOf c s.after 0) (endOf c s.after 0 + s.part.size c (endOf c s.after 0))

/-- The amount at the place `s` of the cell `c`, a `.coins` one: the number in its bytes. -/
def Place.amount (s : Place) (c : Cell) : Nat :=
  bitsToNat (c.bits.extract (endOf c s.after 0 + 4)
    (endOf c s.after 0 + 4 + 8 * bitsToNat (c.bits.extract (endOf c s.after 0) (endOf c s.after 0 + 4))))

/-- The two cells have the same at the place `s`: the same amount (it can be written in more ways than one), else the same
bits. -/
def Place.Same (s : Place) (a b : Cell) : Prop :=
  match s.part with
  | .coins => s.amount a = s.amount b
  | _ => s.get a = s.get b

/-- The number at the place `s` of the cell `c`. -/
def Place.num (s : Place) (c : Cell) : Nat := bitsToNat (s.get c)

/-! ## Signatures -/

/-- Where in the body of the message the 512 bits of a signature are, and what of the message is signed. -/
inductive SigPlace where
  /-- at the bit `q`, of everything after them -/
  | after (q : Nat)
  /-- at the bit `q`, of the `i`-th reference of the body -/
  | ref (q i : Nat)
  /-- the last bits, of everything before them -/
  | last
  deriving DecidableEq, Repr

/-- The bits of the signature. -/
def SigPlace.bits (body : Slice) : SigPlace → BitString
  | .after q | .ref q _ => (body.advanceBits q).readBits 512
  | .last => (body.advanceBits (body.bitsRemaining - 512)).readBits 512

/-- The cell whose hash is signed. -/
def SigPlace.cell (body : Slice) : SigPlace → Cell
  | .after q => (body.advanceBits (q + 512)).toCellRemaining
  | .ref _ i => body.cell.refs[body.refPos + i]!
  | .last => Cell.mkOrdinary (body.readBits (body.bitsRemaining - 512))
      (body.cell.refs.extract body.refPos body.cell.refs.size)

/-- What of a message is signed, as the TVM checks it: a hash (`CHKSIGNU`), or the bits themselves (`CHKSIGNS`). -/
inductive Signed where
  /-- the hash of a cell of the body, or of its bits and references -/
  | hash (sig : SigPlace)
  /-- the signature is at the bit `q` of the body, the bits after it are signed, as whole bytes: **not the references of the body** -/
  | bits (q : Nat)
  deriving DecidableEq, Repr

/-- The signature in the message of `e` is good for the public key `key`. -/
def Signed.By (e : Env) (key : Nat) : Signed → Prop
  | .hash sig => chkSignU e.gv (cellHash (sig.cell e.body)) key (sig.bits e.body) = true
  | .bits q => chkSignS e.gv ((e.body.advanceBits (q + 512)).readBits ((e.body.advanceBits (q + 512)).bitsRemaining / 8 * 8)) key
      ((e.body.advanceBits q).readBits 512) = true

/-! ## Who -/

/-- A part of the data of a contract deployed with a code the data holds, as the contract that asks for it puts it together. -/
inductive InitPart where
  /-- these bits (a balance of 0) -/
  | lit (b : List Bool)
  /-- the address of the contract that asks (`my_address`) -/
  | me
  /-- what the data of the contract that asks has at this place (the address of the minter) -/
  | field (s : Place)
  /-- one address of any form, whosever: the one who asks says it -/
  | addr
  /-- `n` bits, whatever they are: the one who asks says them -/
  | any (n : Nat)
  /-- what stands at the place `s` of the cell the references `path` lead to from the data of the contract that asks (`Who.senderIn`) -/
  | fieldIn (path : List Nat) (s : Place)
  /-- bits of which nothing is said, not even how many -/
  | free
  deriving DecidableEq, Repr

/-- The references of a cell the contract that asks puts together, one after another, as far down as it puts them together. -/
inductive InitCells where
  | nil
  /-- nothing is said of these, not even how many -/
  | free
  /-- a cell, whatever it is: the one who asks says it -/
  | any (rest : InitCells)
  /-- the `j`-th reference of the cell the references `path` lead to from the data of the contract that asks (the code of a third contract) -/
  | data (path : List Nat) (j : Nat) (rest : InitCells)
  /-- the references of the address of the contract that asks (`my_address`), put there with it: a slice carries its references along, and that this one has none is not said -/
  | me (rest : InitCells)
  /-- a cell made of these parts and these references -/
  | cell (parts : List InitPart) (refs : InitCells) (rest : InitCells)
  deriving DecidableEq, Repr

/-- A cell a name is read in. -/
inductive Where where
  /-- the cell the references `path` lead to, one after another, from the data (nothing is said if a library cell stands in the way, `reached`) -/
  | data (path : List Nat)
  /-- the cell the references `path` lead to from the cell of the parameter `i` of the network's configuration, the one the transaction runs with -/
  | config (i : Nat) (path : List Nat)
  deriving DecidableEq, Repr

/-- What is said of the workchain of an account known by its number. -/
inductive Chain where
  /-- nothing: **the account with this number in any workchain** -/
  | any
  | num (wc : Int)
  /-- that of the contract itself (`my_address`) -/
  | mine
  deriving DecidableEq, Repr

/-- How a dictionary of addresses is asked for the sender's: the key. -/
inductive ListKey where
  /-- the address as it stands in the message (a standard one: 267 bits) -/
  | address
  /-- the account (256 bits), and what the contract asks of the workchain -/
  | account (c : Chain)
  /-- the workchain in 8 bits, then the account -/
  | both
  deriving DecidableEq, Repr

/-- The bits of a key. -/
def ListKey.size : ListKey → Nat
  | .address => 267
  | .account _ => 256
  | .both => 264

/-- Someone the data names, or the configuration of the network. **Who controls the configuration (the validators, by their votes) says who the names in it
are**: a list with such a name says that they, too, may have done what it is a list for. -/
inductive Who where
  /-- who signs messages with the key at the place `key`: the message has such a signature at `sig` -/
  | signer (key : Place) (sig : SigPlace)
  /-- the address at the place `s`: an internal message from it -/
  | sender (s : Place)
  /-- the address at the place `s` of the cell the references `path` lead to, one after another from the data: an internal message from it (said
  if these references are ordinary cells: in the place of one a library can stand, and what is in that is not said) -/
  | senderIn (path : List Nat) (s : Place)
  /-- a contract deployed with the code in the `i`-th reference of the data (a jetton wallet for its minter and for the other
  wallets, an NFT item for its collection) and with data made of these parts and these references (`some j`: the `j`-th of the
  data here, `none`: any): an internal message from an address whose 256 bits, after the workchain, are the hash of such a
  `StateInit` (`code` and `data`, nothing else). **What is free in the data (`addr`, `any`, `none`) anybody may choose**: whoever
  deploys such a contract is it -/
  | sibling (i : Nat) (parts : List InitPart) (refs : List (Option Nat))
  /-- as `sibling`, the code in the `i`-th reference of the cell the references `path` lead to from the data (`senderIn`), and what is in the references of its
  data said as far as the contract that asks puts them together. What is free (`addr`, `any`, `free`, `InitCells.any`, `InitCells.free`) anybody may choose -/
  | siblingIn (path : List Nat) (i : Nat) (parts : List InitPart) (refs : InitCells)
  /-- as `siblingIn`, of a code that is written here: the contract's own, for one that asks whether another of its kind wrote (`MYCODE`: a jetton wallet), or one that is a
  constant of its code (`cellAt`) -/
  | siblingOf (code : Cell) (parts : List InitPart) (refs : InitCells)
  /-- an address of a list the data keeps (the plugins or extensions of a wallet): the bit at the place `s` says that the
  `i`-th reference of the data is a dictionary, and the sender's address as the TVM reads it (`REWRITESTDADDR`) is a key of it:
  the account (`n = 256`), with the workchain before it (`n = 264`) -/
  | listed (s : Place) (i n : Nat)
  /-- the account whose 256 bits are at the place `s` of the cell `w` (of the parameter 0 of the configuration: the config contract, of the parameter 1:
  the elector), in the workchain `wc` (`any`: **in any**): an internal message from it, its address as the TVM reads it (`REWRITESTDADDR`) -/
  | account (w : Where) (s : Place) (wc : Chain)
  /-- an address of a list (the extensions or plugins of a wallet): the bit at the place `s` of the cell `w` says that its `r`-th reference is a dictionary, and
  the sender's address is a key of it, as `k` says -/
  | listedIn (w : Where) (s : Place) (r : Nat) (k : ListKey)
  /-- who signs messages with the key in the 256 bits at the place `key` of the cell `w` -/
  | signerAt (w : Where) (key : Place) (sig : Signed)
  /-- who signs messages with a key of a dictionary (a validator of the current set, whose keys the parameter 34 of the configuration has): the bit at the place
  `s` of the cell `w` says that its `r`-th reference is a dictionary with keys of `n` bits, a value of it has the public key in the 256 bits from its bit
  `k`, and the message has such a signature at `sig` -/
  | signerIn (w : Where) (s : Place) (r n k : Nat) (sig : Signed)
  /-- **anybody**, with the operation `n`: an internal message whose body starts with the number `n` in 32 bits (of a shorter body: the number
  its bits are, so that an empty one has the operation 0). In a list of those who may do something it says that everybody may, by this
  operation -/
  | op (n : Nat)
  /-- the contract itself: a message from its own address (one it has sent, whoever made it send) -/
  | self
  /-- a message of the contract's own that came back (what is in it was put there by the contract; that it is one of its own is not said) -/
  | bounced
  /-- nobody: a tick-tock transaction -/
  | clock
  /-- `w`, by a message that did not come back (`Fresh`): a message of the contract's own that bounced comes from the address it was sent to, whose owner has written nothing -/
  | fresh (w : Who)
  /-- **anybody**, by any external message -/
  | anyExternal
  /-- **anybody**, by any internal message -/
  | anyInternal
  /-- **anybody**, by any transaction: of what such a list may do nothing is said -/
  | anybody
  deriving DecidableEq, Repr

/-- The cell the references `path` lead to from `c`: a constant of the code `c` (`Who.siblingOf`). -/
def cellAt (c : Cell) : (path : List Nat) → Cell
  | [] => c
  | i :: path => cellAt c.refs[i]! path

/-- The `StateInit` of a contract with this code and data: neither `split_depth` nor `special`, no library. -/
def initCell (code data : Cell) : Cell := Cell.mkOrdinary #[false, false, true, true, false] #[code, data]

/-- The cell the references `path` lead to from `c`, if they are ordinary cells. -/
def reached (c : Cell) : (path : List Nat) → Option Cell
  | [] => some c
  | i :: path => if c.refs[i]!.special then none else reached c.refs[i]! path

/-- The bits `x` are the part, by the environment `e` and the data `old` of the contract that asks. -/
def InitPart.Is (e : Env) (old : Cell) : InitPart → BitString → Prop
  | .lit b, x => x = b.toArray
  | .me, x => x = e.myAddr.bits
  | .field s, x => x = s.get old
  | .addr, x => ∃ gv, Slice.skipMessageAddr ⟨Cell.mkOrdinary x #[], 0, 0⟩ gv = .ok ⟨Cell.mkOrdinary x #[], x.size, 0⟩
  | .any n, x => x.size = n
  | .fieldIn path s, x => ∀ c, reached old path = some c → x = s.get c
  | .free, _ => True

/-- The bits `b` are the parts, one after another. -/
def InitBits (e : Env) (old : Cell) : List InitPart → BitString → Prop
  | [], b => b = #[]
  | p :: l, b => ∃ x r, b = x ++ r ∧ p.Is e old x ∧ InitBits e old l r

/-- The references `l` are these. -/
def InitRefs (old : Cell) : List (Option Nat) → List Cell → Prop
  | [], l => l = []
  | _ :: _, [] => False
  | none :: t, _ :: l => InitRefs old t l
  | some j :: t, c :: l => c = old.refs[j]! ∧ InitRefs old t l

/-- The references `l` are these. -/
def InitCells.Are (e : Env) (old : Cell) : InitCells → List Cell → Prop
  | .nil, l => l = []
  | .free, _ => True
  | .any t, l => ∃ c r, l = c :: r ∧ t.Are e old r
  | .data path j t, l => ∃ c r, l = c :: r ∧ (∀ d, reached old path = some d → c = d.refs[j]!) ∧ t.Are e old r
  | .me t, l => ∃ r, l = e.myAddr.refs.toList ++ r ∧ t.Are e old r
  | .cell parts refs t, l => ∃ c r, l = c :: r ∧ InitBits e old parts c.bits ∧ refs.Are e old c.refs.toList ∧ t.Are e old r

/-- The cell of the parameter `i` of the configuration `root`, a dictionary with keys of 32 bits, if there is one. -/
def configParam (root : Cell) (i : Nat) : Option Cell := (Dict.get (some root) (natToBits i 32)).map fun v => v.cell.refs[v.refPos]!

/-- The cell `w` satisfies `P`. **Of a cell of the configuration it is said if that is a dictionary of ordinary cells** (`Dict.WF`: as every one the network
takes is) and no library cell stands in the way; that there is the parameter is part of it. -/
def Where.Has (e : Env) (old : Cell) (P : Cell → Prop) : Where → Prop
  | .data path => ∀ c, reached old path = some c → P c
  | .config i path => Dict.WF (some e.configRoot) 32 → ∃ c, configParam e.configRoot i = some c ∧ (c.special = false → ∀ d, reached c path = some d → P d)

/-- The workchain of an address, as the TVM reads it, is this one. -/
def Chain.Is (e : Env) (wc : Int) : Chain → Prop
  | .any => True
  | .num n => wc = n
  | .mine => ∃ a, (Slice.ofCell e.myAddr).stdAddr e.gv = some (wc, a)

/-- The key for the sender's address. -/
def ListKey.Is (e : Env) (key : BitString) : ListKey → Prop
  | .address => key = e.sender.extract 0 267
  | .account c => ∃ wc a, (Slice.ofCell (Cell.mkOrdinary e.sender #[])).stdAddr e.gv = some (wc, a) ∧ c.Is e wc ∧ key = natToBits a 256
  | .both => ∃ wc a, (Slice.ofCell (Cell.mkOrdinary e.sender #[])).stdAddr e.gv = some (wc, a) ∧ key = twosBits wc 8 ++ natToBits a 256

/-- The message is none that came back, as the network writes these (`Transaction::prepare_bounce_phase`, transaction.cpp): with the flag `bounced`, and a body that begins with `0xffffffff` and the first bits of
the body sent (`capBounceMsgBody`, which the network has), or with `0xfffffffe` (`new_bounce_body`). So a contract that looks at the flag and one that asks for another operation both know it. -/
def Fresh (e : Env) : Prop :=
  e.info.bounced = false ∨ (bitsToNat (e.body.readBits 32) ≠ 0xffffffff ∧ bitsToNat (e.body.readBits 32) ≠ 0xfffffffe)

/-- The message of `e` comes from this one, by the data `old`. -/
def Who.Is (e : Env) (old : Cell) : Who → Prop
  | .signer key sig => (e.kind = .external ∨ e.kind = .internal) ∧
      chkSignU e.gv (cellHash (sig.cell e.body)) (key.num old) (sig.bits e.body) = true
  | .sender s => e.kind = .internal ∧ e.sender = s.get old
  | .senderIn path s => e.kind = .internal ∧ ∀ c, reached old path = some c → e.sender = s.get c
  | .sibling i parts refs => e.kind = .internal ∧ ∃ data : Cell, InitBits e old parts data.bits ∧ InitRefs old refs data.refs.toList ∧
      e.sender.extract 11 267 = natToBits (cellHash (initCell old.refs[i]! data)) 256
  | .siblingIn path i parts refs => e.kind = .internal ∧ ∀ c, reached old path = some c → ∃ data : Cell, InitBits e old parts data.bits ∧
      refs.Are e old data.refs.toList ∧ e.sender.extract 11 267 = natToBits (cellHash (initCell c.refs[i]! data)) 256
  | .siblingOf code parts refs => e.kind = .internal ∧ ∃ data : Cell, InitBits e old parts data.bits ∧ refs.Are e old data.refs.toList ∧
      e.sender.extract 11 267 = natToBits (cellHash (initCell code data)) 256
  | .listed s i n => e.kind = .internal ∧ s.get old = #[true] ∧ ∃ wc account,
      (Slice.ofCell (Cell.mkOrdinary e.sender #[])).stdAddr e.gv = some (wc, account) ∧
        Dict.value (some old.refs[i]!) (if n = 264 then twosBits wc 8 ++ natToBits account 256 else natToBits account 256) ≠ none
  | .account w s wc => e.kind = .internal ∧ ∃ wc' a, (Slice.ofCell (Cell.mkOrdinary e.sender #[])).stdAddr e.gv = some (wc', a) ∧
      wc.Is e wc' ∧ w.Has e old fun c => a = s.num c
  | .listedIn w s r k => e.kind = .internal ∧ w.Has e old fun c => s.get c = #[true] ∧
      (Dict.WF (some c.refs[r]!) k.size → ∃ key, k.Is e key ∧ Dict.get (some c.refs[r]!) key ≠ none)
  | .signerAt w key sig => (e.kind = .external ∨ e.kind = .internal) ∧ w.Has e old fun c => sig.By e (key.num c)
  | .signerIn w s r n k sig => (e.kind = .external ∨ e.kind = .internal) ∧ w.Has e old fun c => s.get c = #[true] ∧
      (Dict.WF (some c.refs[r]!) n → ∃ key v, key.size = n ∧ Dict.get (some c.refs[r]!) key = some v ∧ sig.By e (bitsToNat ((v.advanceBits k).readBits 256)))
  | .op n => e.kind = .internal ∧ bitsToNat (e.body.readBits 32) = n
  | .self => e.kind = .internal ∧ e.sender = e.myAddr.bits
  | .bounced => e.kind = .internal ∧ e.info.bounced = true
  | .clock => e.kind ≠ .internal ∧ e.kind ≠ .external
  | .fresh w => Fresh e ∧ w.Is e old
  | .anyExternal => e.kind = .external
  | .anyInternal => e.kind = .internal
  | .anybody => True

/-- The message of `e` comes from one of `who`. -/
def Authorised (who : List Who) (e : Env) (old : Cell) : Prop := ∃ w ∈ who, w.Is e old

/-- **An external message takes effect only from one of `who`** (of whom only the signers send any). -/
def ExternalSigned (who : List Who) (e : Env) (old _new _actions : Cell) : Prop :=
  e.kind = .external → Authorised who e old

/-- **The field at the place `s` of the data changes only by an authorised message.** -/
def FieldKept (s : Place) (who : List Who) (e : Env) (old new _actions : Cell) : Prop :=
  s.Same new old ∨ Authorised who e old

/-- The bits of the data after the parts `l`, and its references, change only by an authorised message. -/
def RestKept (l : List Part) (who : List Who) (e : Env) (old new _actions : Cell) : Prop :=
  (new.bits.extract (endOf new l 0) new.bits.size = old.bits.extract (endOf old l 0) old.bits.size ∧ new.refs = old.refs) ∨ Authorised who e old

/-- **The data changes only by an authorised message.** -/
def DataKept (who : List Who) (e : Env) (old new _actions : Cell) : Prop :=
  new = old ∨ Authorised who e old

/-- **Only an authorised message makes the contract send anything** (but the bounce of the message, which is not the
contract's). -/
def SendsBy (who : List Who) (e : Env) (old _new actions : Cell) : Prop :=
  ∀ o, Sent e actions o → Authorised who e old

/-- **Whatever the contract sends goes to one of these addresses of the data.** -/
def SendsTo (places : List Place) (e : Env) (old _new actions : Cell) : Prop :=
  ∀ o, Sent e actions o → o.external = false ∧ ∃ s ∈ places, o.dest = s.get old

/-- **Not told by an authorised message, the contract sends only back to the sender.** -/
def SendsBack (who : List Who) (e : Env) (old _new actions : Cell) : Prop :=
  ∀ o, Sent e actions o → Authorised who e old ∨ (e.kind = .internal ∧ o.external = false ∧ o.dest = e.sender)

/-- **Not told by an authorised message, the contract sends no more than the message brought**, each message for itself. -/
def SendsWithin (who : List Who) (e : Env) (old _new actions : Cell) : Prop :=
  ∀ o, Sent e actions o → Authorised who e old ∨ o.value.grams ≤ e.value

/-- **A code is installed only by an authorised message.** -/
def CodeBy (who : List Who) (e : Env) (old _new actions : Cell) : Prop :=
  (∃ c, ActionIn actions (.setCode c)) → Authorised who e old

/-! ## Replay -/

/-- The message carries the counter of the data: the `w` bits at the bit `q` of its body are the number at the place `s`. Of the
gas (`Check.RunsPay`): the account pays for no external message with another one. -/
def Counted (s : Place) (w q : Nat) (e : Env) (old : Cell) : Prop :=
  bitsToNat ((e.body.advanceBits q).readBits w) = s.num old

/-- **The counter of the data guards external messages**: the number at the place `s` of the data never becomes
smaller, and an external message takes effect only if the `w` bits at the bit `q` of its body are that number, which then
grows. -/
def CounterGuard (s : Place) (w q : Nat) (e : Env) (old new _actions : Cell) : Prop :=
  s.num old ≤ s.num new ∧
    (e.kind = .external → bitsToNat ((e.body.advanceBits q).readBits w) = s.num old ∧ s.num old < s.num new)

/-- The message `inMsg` takes effect on the shard account `sa`: the model runs a transaction (`emulate`'s, at some time,
logical time, ...) that ends in the account `acc`, and in it a committed run of the account's code on this external
message, whose VM satisfies `Lib`. -/
def AcceptsWith (Lib : LibCond) (configRoot sa inMsg : Cell) (now lt : Nat) (seed : BitString) (libs : Option Cell) (prevBlocks : Value)
    (acc : Cell) : Prop :=
  ∃ e cfg wc addr t₀ tf sl t', msgEnv configRoot sa inMsg now lt prevBlocks = some e ∧ e.kind = .external ∧
    configOf configRoot prevBlocks = some cfg ∧ StartsFrom sa cfg wc addr .ord t₀ ∧
    EmulateRun cfg sa inMsg now lt seed libs tf sl ∧ tf.computeState sl = some (t', acc) ∧
    ∃ code data c4 c5, TookEffect Lib e code data c4 c5 t₀ tf

/-- `AcceptsWith` with any libraries. -/
abbrev Accepts : Cell → Cell → Cell → Nat → Nat → BitString → Option Cell → Value → Cell → Prop := AcceptsWith .any

/-- No deployment. -/
@[reducible] def NoDeploy : Cell → Prop := fun _ => False

/-- The `w` bits at the bit `q` of the body of the message, wherever the body is (in the message or in a reference of it),
whatever the envelope says besides (the source, the import fee, a `StateInit`). -/
def bodyBits (inMsg : Cell) (q w : Nat) : Option BitString :=
  (readInMsg inMsg).map fun m => (m.body.advanceBits q).readBits w

/-- The body of the environment of a message is that of the message, whatever the account. -/
theorem msgEnv_bodyBits {configRoot sa inMsg : Cell} {now lt : Nat} {pb : Value} {e : Env}
    (h : msgEnv configRoot sa inMsg now lt pb = some e) (q w : Nat) :
    bodyBits inMsg q w = some ((e.body.advanceBits q).readBits w) := by
  simp only [msgEnv, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, m, hm, h⟩ := h
  cases h
  simp only [bodyBits, hm, Option.map_some]
  rfl

/-- The message `inMsg` takes effect of the kind `Eff` on the shard account `sa`: as `AcceptsWith`, for the runs whose environment,
data before and after and actions satisfy `Eff`. -/
def TakesEffectWith (Lib : LibCond) (Eff : Env → Cell → Cell → Cell → Prop) (configRoot sa inMsg : Cell) (now lt : Nat) (seed : BitString)
    (libs : Option Cell) (prevBlocks : Value) (acc : Cell) : Prop :=
  ∃ e cfg wc addr t₀ tf sl t', msgEnv configRoot sa inMsg now lt prevBlocks = some e ∧
    configOf configRoot prevBlocks = some cfg ∧ StartsFrom sa cfg wc addr .ord t₀ ∧
    EmulateRun cfg sa inMsg now lt seed libs tf sl ∧ tf.computeState sl = some (t', acc) ∧
    ∃ code data c4 c5, TookEffect Lib e code data c4 c5 t₀ tf ∧ Eff e (data.getD Cell.empty) c4 c5

/-- `TakesEffectWith` with any libraries. -/
abbrev TakesEffect (Eff : Env → Cell → Cell → Cell → Prop) :
    Cell → Cell → Cell → Nat → Nat → BitString → Option Cell → Value → Cell → Prop := TakesEffectWith .any Eff

/-- **The counter of the data guards the messages with the effect `Eff`**: `CounterGuard`, for these in place of the external
ones. -/
def CounterFor (Eff : Env → Cell → Cell → Cell → Prop) (s : Place) (w q : Nat) (e : Env) (old new actions : Cell) : Prop :=
  s.num old ≤ s.num new ∧
    (Eff e old new actions → bitsToNat ((e.body.advanceBits q).readBits w) = s.num old ∧ s.num old < s.num new)

/-- The external messages, whatever they do. -/
@[reducible] def External (e : Env) (_old _new _actions : Cell) : Prop := e.kind = .external

/-- An internal message that is of none of `who` and does something: it changes the data, sends a message or installs a code. (A
wallet that takes signed messages from anybody's hand, wallet v5: `who` its extensions.) -/
def Inside (who : List Who) (e : Env) (old new actions : Cell) : Prop :=
  e.kind = .internal ∧ ¬Authorised who e old ∧ (new ≠ old ∨ (∃ o, Sent e actions o) ∨ ∃ c, ActionIn actions (.setCode c))

/-- **The counter of the data guards what is asked in internal messages**: one that is of none of `who` does something only if it
carries the counter the data has, which then grows. (`no_replay_of` with `Inside who`.) -/
def InsideGuard (s : Place) (w q : Nat) (who : List Who) : Env → Cell → Cell → Cell → Prop := CounterFor (Inside who) s w q

/-- What is to be shown of a run: it is of one of `who`, does nothing, or carries the counter. -/
theorem insideGuard_of {s : Place} {w q : Nat} {who : List Who} {e : Env} {old new acts : Cell}
    (h : s.num old ≤ s.num new ∧ (Authorised who e old ∨ (new = old ∧ acts = Cell.empty) ∨
      (bitsToNat ((e.body.advanceBits q).readBits w) = s.num old ∧ s.num old < s.num new))) : InsideGuard s w q who e old new acts := by
  refine ⟨h.1, fun ⟨_, hno, hdid⟩ => ?_⟩
  rcases h.2 with h | ⟨hd, rfl⟩ | h
  · exact (hno h).elim
  · rcases hdid with h | ⟨o, h⟩ | ⟨c, i, hi, _⟩
    · exact (h hd).elim
    · obtain ⟨_, _, _, ⟨i, hi, _⟩, _⟩ := h
      exact (hi 0 (Nat.zero_le _) ⟨rfl, rfl⟩).elim
    · exact (hi 0 (Nat.zero_le _) ⟨rfl, rfl⟩).elim
  · exact h

theorem insideGuard_of_authorised {s : Place} {w q : Nat} {who : List Who} {e : Env} {old new acts : Cell} (h : Authorised who e old)
    (h1 : s.num old ≤ s.num new) : InsideGuard s w q who e old new acts := insideGuard_of ⟨h1, Or.inl h⟩

theorem AcceptsWith.takesEffect {Lib : LibCond} {configRoot sa inMsg : Cell} {now lt : Nat} {seed : BitString} {libs : Option Cell} {prevBlocks : Value}
    {acc : Cell} (h : AcceptsWith Lib configRoot sa inMsg now lt seed libs prevBlocks acc) :
    TakesEffectWith Lib External configRoot sa inMsg now lt seed libs prevBlocks acc := by
  obtain ⟨e, cfg, wc, addr, t₀, tf, sl, t', he, hk, hcfg, hst, hf, hcs, code, data, c4, c5, h⟩ := h
  exact ⟨e, cfg, wc, addr, t₀, tf, sl, t', he, hcfg, hst, hf, hcs, code, data, c4, c5, h, hk⟩

section

variable {Lib : LibCond} {configRoot : Cell} {C : Cell} {P : Option Cell → Prop} {R : Env → Cell → Cell → Cell → Prop} {s : Place} {w q : Nat}
  {Eff : Env → Cell → Cell → Cell → Prop}

/-- The invariant "the data satisfies `P` and its counter is at least `n`". -/
@[reducible] def FromCount (P : Option Cell → Prop) (s : Place) (n : Nat) (data : Option Cell) : Prop :=
  P data ∧ n ≤ s.num (data.getD Cell.empty)

theorem KeepsRuleWith.fromCount {K : Env → Cell → Prop} (hrun : KeepsRuleWith Lib C P K R)
    (hR : ∀ e old new a, R e old new a → CounterFor Eff s w q e old new a) (n : Nat) : KeepsRuleWith Lib C (FromCount P s n) K R := by
  intro e data c4 c5 hwf ⟨hP, hn⟩ hran
  obtain ⟨h4, hk, hr⟩ := hrun e data c4 c5 hwf hP hran
  exact ⟨⟨h4, Nat.le_trans hn (hR _ _ _ _ hr).1⟩, hk, hr⟩

/-- The first time: the message carried the counter `n` of the data, which is greater in the account left. -/
theorem counted_once {K : Env → Cell → Prop} (hrun : KeepsRuleWith Lib C P K R)
    (hR : ∀ e old new a, R e old new a → CounterFor Eff s w q e old new a)
    {sa inMsg : Cell} (hg : Good (CodeData C P) sa)
    {now lt : Nat} {seed : BitString} {libs : Option Cell} {prevBlocks : Value} {acc : Cell}
    (h1 : TakesEffectWith Lib Eff configRoot sa inMsg now lt seed libs prevBlocks acc)
    (hdep1 : ∀ tf sl, EmulateFinal configRoot sa inMsg now lt seed libs tf sl → DeployOK NoDeploy tf)
    {hash : BitString} (hh : hash.size = 256) (lt' : Nat) :
    ∃ e n, msgEnv configRoot sa inMsg now lt prevBlocks = some e ∧ bitsToNat ((e.body.advanceBits q).readBits w) = n ∧
      Good (CodeOrInstalled C (FromCount P s (n + 1)) K) (shardAccountCell acc hash lt') := by
  obtain ⟨e, cfg, wc, addr, t₀, tf, sl, t', he, hcfg, hst, hf, hcs, code, data, c4, c5, ⟨hwf, hsrc, hran, hd, hnc, _⟩, hk⟩ := h1
  obtain ⟨hcode, hp⟩ := hsrc.inv (Inv := fun code data => code = some C ∧ P data) (hst.good hg)
    (hdep1 tf sl (hf.final hcfg)) (fun _ _ h => h.elim)
  cases hcode
  obtain ⟨h4, hno, hr⟩ := hrun e data c4 c5 hwf hp hran
  obtain ⟨_, hcount⟩ := hR _ _ _ _ hr
  obtain ⟨hb, hlt⟩ := hcount hk
  refine ⟨e, _, he, hb, ?_⟩
  intro wc addr sp a hu ha
  obtain ⟨_, hc, hda⟩ := computeState_readBack hcs (hf.final hcfg).fits hh lt' hu ha
  refine ⟨?_, ?_⟩
  · rw [hc]
    rcases hnc with ⟨h, _⟩ | ⟨c, h, hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨c, e, h, hno c hc⟩
  · rw [hda, hd]
    exact ⟨h4, hlt⟩

/-- Ever after: a message that carries the counter `n` takes no effect on an account whose counter is greater. -/
theorem not_counted_again {K : Env → Cell → Prop} (hrun : KeepsRuleWith Lib C P K R)
    (hR : ∀ e old new a, R e old new a → CounterFor Eff s w q e old new a) {n : Nat} {sa sa' inMsg inMsg' : Cell} {e : Env}
    {now lt : Nat} {prevBlocks : Value} (he : msgEnv configRoot sa inMsg now lt prevBlocks = some e)
    (hsame : bodyBits inMsg' q w = bodyBits inMsg q w) (hb : bitsToNat ((e.body.advanceBits q).readBits w) = n) (hg : Good (CodeData C (FromCount P s (n + 1))) sa')
    {now' lt' : Nat} {seed' : BitString} {libs' : Option Cell} {prevBlocks' : Value} {acc' : Cell}
    (hdep : ∀ tf sl, EmulateFinal configRoot sa' inMsg' now' lt' seed' libs' tf sl → DeployOK NoDeploy tf) :
    ¬TakesEffectWith Lib Eff configRoot sa' inMsg' now' lt' seed' libs' prevBlocks' acc' := by
  rintro ⟨e', cfg', wc', addr', t₀', tf', sl', _, he', hcfg', hst', hf', _, code', data', c4', c5', ⟨hwf', hsrc', hran', _⟩, hk'⟩
  obtain ⟨hcode', hp', hn'⟩ := hsrc'.inv
    (Inv := fun code data => code = some C ∧ FromCount P s (n + 1) data)
    (hst'.good hg) (hdep tf' sl' (hf'.final hcfg')) (fun _ _ h => h.elim)
  cases hcode'
  obtain ⟨_, _, hr'⟩ := hrun e' data' c4' c5' hwf' hp' hran'
  obtain ⟨hb', _⟩ := (hR _ _ _ _ hr').2 hk'
  rw [msgEnv_bodyBits he, msgEnv_bodyBits he', Option.some.injEq] at hsame
  rw [hsame] at hb'
  omega

/-- **A message that had the effect `Eff` once never has it again**, nor any other message that carries the same counter: `no_replay`
for any effect the counter guards. -/
theorem no_replay_of (hrun : KeepsRuleWith Lib C P (fun _ _ => False) R)
    (hR : ∀ e old new a, R e old new a → CounterFor Eff s w q e old new a)
    {sa inMsg : Cell} (hg : Good (CodeData C P) sa)
    {now lt : Nat} {seed : BitString} {libs : Option Cell} {prevBlocks : Value} {acc : Cell}
    (h1 : TakesEffectWith Lib Eff configRoot sa inMsg now lt seed libs prevBlocks acc)
    (hdep1 : ∀ tf sl, EmulateFinal configRoot sa inMsg now lt seed libs tf sl → DeployOK NoDeploy tf)
    {inMsg' : Cell} (hsame : bodyBits inMsg' q w = bodyBits inMsg q w)
    {hash : BitString} (hh : hash.size = 256) {lt' : Nat} {sa' : Cell}
    (h : ReachableWith Lib configRoot NoDeploy (· = shardAccountCell acc hash lt') sa')
    {now' lt2 : Nat} {seed' : BitString} {libs' : Option Cell} {prevBlocks' : Value} {acc' : Cell}
    (hdep2 : ∀ tf sl, EmulateFinal configRoot sa' inMsg' now' lt2 seed' libs' tf sl → DeployOK NoDeploy tf) :
    ¬TakesEffectWith Lib Eff configRoot sa' inMsg' now' lt2 seed' libs' prevBlocks' acc' := by
  obtain ⟨e, n, he, hb, hg1⟩ := counted_once hrun hR hg h1 hdep1 hh lt'
  refine not_counted_again hrun hR he hsame hb ?_ hdep2
  refine ReachableWith.good_rule (Start := (· = shardAccountCell acc hash lt')) (fun sa hs => ?_) (fun _ _ h => h.elim)
    (hrun.fromCount hR (n + 1)) (fun _ _ h => h.elim) h
  rw [hs]
  exact fun wc addr sp a hu ha => ⟨(hg1 wc addr sp a hu ha).1.resolve_right fun ⟨_, _, _, h⟩ => h, (hg1 wc addr sp a hu ha).2⟩

/-- `no_replay_while` for the messages with the effect `Eff`. -/
theorem no_replay_while_of {K : Env → Cell → Prop} (hrun : KeepsRuleWith Lib C P K R)
    (hR : ∀ e old new a, R e old new a → CounterFor Eff s w q e old new a)
    {sa inMsg : Cell} (hg : Good (CodeData C P) sa)
    {now lt : Nat} {seed : BitString} {libs : Option Cell} {prevBlocks : Value} {acc : Cell}
    (h1 : TakesEffectWith Lib Eff configRoot sa inMsg now lt seed libs prevBlocks acc)
    (hdep1 : ∀ tf sl, EmulateFinal configRoot sa inMsg now lt seed libs tf sl → DeployOK NoDeploy tf)
    {inMsg' : Cell} (hsame : bodyBits inMsg' q w = bodyBits inMsg q w)
    {hash : BitString} (hh : hash.size = 256) {lt' : Nat} {sa' : Cell}
    (h : ReachableWhileWith Lib configRoot NoDeploy (· = shardAccountCell acc hash lt') C sa')
    (hcode : Good (fun code' _ => code' = some C) sa')
    {now' lt2 : Nat} {seed' : BitString} {libs' : Option Cell} {prevBlocks' : Value} {acc' : Cell}
    (hdep2 : ∀ tf sl, EmulateFinal configRoot sa' inMsg' now' lt2 seed' libs' tf sl → DeployOK NoDeploy tf) :
    ¬TakesEffectWith Lib Eff configRoot sa' inMsg' now' lt2 seed' libs' prevBlocks' acc' := by
  obtain ⟨e, n, he, hb, hg1⟩ := counted_once hrun hR hg h1 hdep1 hh lt'
  refine not_counted_again hrun hR he hsame hb ?_ hdep2
  exact ReachableWhileWith.good_now (Start := (· = shardAccountCell acc hash lt')) (fun sa hs => by rw [hs]; exact hg1)
    (fun _ _ h => h.elim) (hrun.fromCount hR (n + 1)) h hcode

/-- **An external message that took effect once never does again**, nor does any other that carries the same counter. Let
every committed run of the code `C` keep the invariant `P` and obey a rule from which `CounterGuard s w q` follows, and let
`inMsg` take effect on a shard account where the invariant holds, leaving the account `acc`. Then in every shard account
reachable from it by transactions, with any messages at any time, without a deployment, no message `inMsg'` with the same `w`
bits at the bit `q` of its body takes effect, unless it deploys the account anew itself: not `inMsg` (`hsame` is `rfl`), not
its body in another envelope, which anybody can make, nor the same with another signature. -/
theorem no_replay (hrun : KeepsRuleWith Lib C P (fun _ _ => False) R)
    (hR : ∀ e old new a, R e old new a → CounterGuard s w q e old new a)
    {sa inMsg : Cell} (hg : Good (CodeData C P) sa)
    {now lt : Nat} {seed : BitString} {libs : Option Cell} {prevBlocks : Value} {acc : Cell}
    (h1 : AcceptsWith Lib configRoot sa inMsg now lt seed libs prevBlocks acc)
    (hdep1 : ∀ tf sl, EmulateFinal configRoot sa inMsg now lt seed libs tf sl → DeployOK NoDeploy tf)
    {inMsg' : Cell} (hsame : bodyBits inMsg' q w = bodyBits inMsg q w)
    {hash : BitString} (hh : hash.size = 256) {lt' : Nat} {sa' : Cell}
    (h : ReachableWith Lib configRoot NoDeploy (· = shardAccountCell acc hash lt') sa')
    {now' lt2 : Nat} {seed' : BitString} {libs' : Option Cell} {prevBlocks' : Value} {acc' : Cell}
    (hdep2 : ∀ tf sl, EmulateFinal configRoot sa' inMsg' now' lt2 seed' libs' tf sl → DeployOK NoDeploy tf) :
    ¬AcceptsWith Lib configRoot sa' inMsg' now' lt2 seed' libs' prevBlocks' acc' :=
  fun ha => no_replay_of (Eff := External) hrun hR hg h1.takesEffect hdep1 hsame hh h hdep2 ha.takesEffect

/-- **An external message that took effect once never does again while the code is `C`** (`no_replay` for a code that may
install others): in every shard account reachable by transactions followed from accounts with the code `C`, and whose code is
`C` still, no message with the counter of `inMsg` takes effect. Of what an installed code does nothing is known. -/
theorem no_replay_while {K : Env → Cell → Prop} (hrun : KeepsRuleWith Lib C P K R)
    (hR : ∀ e old new a, R e old new a → CounterGuard s w q e old new a)
    {sa inMsg : Cell} (hg : Good (CodeData C P) sa)
    {now lt : Nat} {seed : BitString} {libs : Option Cell} {prevBlocks : Value} {acc : Cell}
    (h1 : AcceptsWith Lib configRoot sa inMsg now lt seed libs prevBlocks acc)
    (hdep1 : ∀ tf sl, EmulateFinal configRoot sa inMsg now lt seed libs tf sl → DeployOK NoDeploy tf)
    {inMsg' : Cell} (hsame : bodyBits inMsg' q w = bodyBits inMsg q w)
    {hash : BitString} (hh : hash.size = 256) {lt' : Nat} {sa' : Cell}
    (h : ReachableWhileWith Lib configRoot NoDeploy (· = shardAccountCell acc hash lt') C sa')
    (hcode : Good (fun code' _ => code' = some C) sa')
    {now' lt2 : Nat} {seed' : BitString} {libs' : Option Cell} {prevBlocks' : Value} {acc' : Cell}
    (hdep2 : ∀ tf sl, EmulateFinal configRoot sa' inMsg' now' lt2 seed' libs' tf sl → DeployOK NoDeploy tf) :
    ¬AcceptsWith Lib configRoot sa' inMsg' now' lt2 seed' libs' prevBlocks' acc' :=
  fun ha => no_replay_while_of (Eff := External) hrun hR hg h1.takesEffect hdep1 hsame hh h hcode hdep2 ha.takesEffect

end

end TvmLean.Tx
