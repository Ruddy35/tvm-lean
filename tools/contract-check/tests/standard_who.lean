import TvmLean.Proofs.Check.Standard

/-!
Who a message is of, by what a path knows (`check_rule_prep`, TvmLean/Proofs/Check/Standard.lean), on made-up paths: each true
statement is closed, each false one next to it is not (`tools/contract-check/tests/run.py`, `who_a_message_is_of`).
-/

open TvmLean Tx

set_option maxRecDepth 100000
set_option linter.unusedVariables false

section

variable (src addr rest r : BitString) (myAddr c msg : Cell) (R : Array Cell) (gv : Nat) (e : Env)

-- a jetton wallet of this minter
example (hr : c.refs = R) (ha : Layout.MsgAddrOk gv addr)
    (h : natToBits 4 3 ++ twosBits 0 8 ++ natToBits (cellHash
      (Cell.mkOrdinary (natToBits 0 2 ++ #[true] ++ #[true] ++ natToBits 0 1)
        (#[R[1]!].push (Cell.mkOrdinary (natToBits ((natLenBits 0 + 7) / 8) 4 ++ natToBits 0 ((natLenBits 0 + 7) / 8 * 8) ++ addr ++
          (Slice.ofCell myAddr).toCellRemaining.bits) (#[].push R[1]!))))) 256 = src) :
    DataKept [.sibling 1 [.lit [false, false, false, false], .lit [], .addr, .me] [some 1]]
      { e with kind := .internal, myAddr := myAddr, info := { e.info with src := src } } c msg msg := by
  check_rule_prep []

-- the same code with another minter in its data (`addr` twice): not a wallet of this one
example (hr : c.refs = R) (ha : Layout.MsgAddrOk gv addr)
    (h : natToBits 4 3 ++ twosBits 0 8 ++ natToBits (cellHash
      (Cell.mkOrdinary (natToBits 0 2 ++ #[true] ++ #[true] ++ natToBits 0 1)
        (#[R[1]!].push (Cell.mkOrdinary (natToBits ((natLenBits 0 + 7) / 8) 4 ++ natToBits 0 ((natLenBits 0 + 7) / 8 * 8) ++ addr ++
          addr) (#[].push R[1]!))))) 256 = src) : True := by
  fail_if_success
    have : DataKept [.sibling 1 [.lit [false, false, false, false], .lit [], .addr, .me] [some 1]]
        { e with kind := .internal, myAddr := myAddr, info := { e.info with src := src } } c msg msg := by
      check_rule_prep []
      done
  trivial

-- the owner, read from the message cell after its flags
example (x : Nat) (hh : IntHeader msg { e.info with src := src }) (hb : msg.bits = natToBits x 4 ++ (addr ++ rest))
    (ha : Layout.MsgAddrOk gv addr) (hc : c.bits = natToBits 0 4 ++ (addr ++ r)) :
    DataKept [.sender ⟨[.coins], .msgAddr⟩]
      { e with kind := .internal, myAddr := myAddr, info := { e.info with src := src } } c msg msg := by
  check_rule_prep []

-- the address that comes second there is the destination: not the sender
example (x : Nat) (dest : BitString) (hh : IntHeader msg { e.info with src := src })
    (hb : msg.bits = natToBits x 4 ++ (addr ++ (dest ++ rest))) (ha : Layout.MsgAddrOk gv addr) (hd : Layout.MsgAddrOk gv dest)
    (hc : c.bits = natToBits 0 4 ++ (dest ++ r)) : True := by
  fail_if_success
    have : DataKept [.sender ⟨[.coins], .msgAddr⟩]
        { e with kind := .internal, myAddr := myAddr, info := { e.info with src := src } } c msg msg := by
      check_rule_prep []
      done
  trivial

-- an address of the data known by the form of the data only (the invariant), kept, with another amount before it
example (x v x' v' : Nat) (r' : BitString) (hx : x < 16) (hx' : x' < 16) (ha : Contracts.Storage.MsgAddr.Valid addr)
    (hc : c.bits = natToBits x 4 ++ (natToBits v (x * 8) ++ (addr ++ r))) (hm : msg.bits = natToBits x' 4 ++ (natToBits v' (x' * 8) ++ (addr ++ r'))) :
    FieldKept ⟨[.coins], .msgAddr⟩ [] e c msg msg := by
  check_rule_prep []

-- a plugin of a list in the data, by its workchain and account
example (key : Nat) (wc : Int) (account : Nat) (v : Cell) (r' : Cell) (hr : c.refs = #[r'].push msg) (hb : c.bits = natToBits key 256 ++ #[true])
    (h1 : (Slice.ofCell (Cell.mkOrdinary src #[])).stdAddr e.gv = some (wc, account))
    (h2 : Dict.value (some (#[r'].push msg)[0]!) (twosBits wc 8 ++ natToBits account 256) = some v) :
    DataKept [.listed ⟨[.bits 256], .bits 1⟩ 0 264]
      { e with kind := .internal, myAddr := myAddr, info := { e.info with src := src } } c msg msg := by
  check_rule_prep []

example (key : Nat) (wc : Int) (account : Nat) (v d : Cell) (hr : c.refs = #[d] ++ R) (hb : c.bits = natToBits key 256 ++ (#[true] ++ r))
    (h1 : (Slice.ofCell (Cell.mkOrdinary src #[])).stdAddr e.gv = some (wc, account))
    (h2 : Dict.value (some d) (twosBits wc 8 ++ natToBits account 256) = some v) :
    DataKept [.listed ⟨[.bits 256], .bits 1⟩ 0 264]
      { e with kind := .internal, myAddr := myAddr, info := { e.info with src := src } } c msg msg := by
  check_rule_prep []

-- found in another dictionary: not one of the list
example (key : Nat) (wc : Int) (account : Nat) (v other : Cell) (r' : Cell) (hr : c.refs = #[r'].push msg) (hb : c.bits = natToBits key 256 ++ #[true])
    (h1 : (Slice.ofCell (Cell.mkOrdinary src #[])).stdAddr e.gv = some (wc, account))
    (h2 : Dict.value (some other) (twosBits wc 8 ++ natToBits account 256) = some v) : True := by
  fail_if_success
    have : DataKept [.listed ⟨[.bits 256], .bits 1⟩ 0 264]
        { e with kind := .internal, myAddr := myAddr, info := { e.info with src := src } } c msg msg := by
      check_rule_prep []
      done
  trivial

end
