import Tests.Harness.Registry

/-!
# Addresses cut short, for every instruction that reads one

Branches of `skip_message_addr`, `parse_message_addr`, `do_rewrite_addr` and `exec_store_opt_std_address` (tonops.cpp:1608-2030)
that no case took when the coverage of the C++ was measured (`docs/audit/coverage-cpp.md`): an address that ends inside each of its
fields, a rewriting prefix longer than the address, a standard address that does not fit into the builder.
-/

namespace Tests.Gen.Addresses

open TvmLean

private def sl (b : BitString) : Value := .slice (Slice.ofCell (Cell.mkOrdinary b #[]))

private def addrs : Array (String × BitString) :=
  let any (depth n : Nat) : BitString := #[true] ++ natToBits depth 5 ++ natToBits 0x15555555 n
  let var (len wc : Nat) (a : BitString) : BitString := natToBits len 9 ++ natToBits wc 32 ++ a
  #[("std-tag", #[true, false]), ("std-any-depth", #[true, false, true] ++ natToBits 5 3),
    ("std-any-cut", #[true, false] ++ any 20 8), ("std-any-31", #[true, false] ++ any 31 31 ++ natToBits 7 264),
    ("std-wc", #[true, false, false] ++ natToBits 0 4), ("std-addr", #[true, false, false] ++ natToBits 0 8 ++ natToBits 9 255),
    ("std", #[true, false, false] ++ natToBits 255 8 ++ natToBits 9 256),
    ("std-any", #[true, false] ++ any 30 30 ++ natToBits 0 8 ++ natToBits 9 256),
    ("var-tag", #[true, true]), ("var-len", #[true, true, false] ++ natToBits 5 5), ("var-wc", #[true, true, false] ++ natToBits 64 9 ++ natToBits 3 31),
    ("var-addr", #[true, true, false] ++ var 64 0 (natToBits 5 63)), ("var", #[true, true, false] ++ var 64 (2 ^ 32 - 1) (natToBits 5 64)),
    ("var-0", #[true, true, false] ++ var 0 0 #[]), ("var-256", #[true, true, false] ++ var 256 0 (natToBits 5 256)),
    ("var-any-cut", #[true, true] ++ any 20 19), ("var-any-len", #[true, true] ++ any 9 9 ++ natToBits 5 8),
    ("var-any-longer", #[true, true] ++ any 30 30 ++ var 16 0 (natToBits 5 16)), ("var-any-equal", #[true, true] ++ any 16 16 ++ var 16 0 (natToBits 5 16)),
    ("var-any-256", #[true, true] ++ any 7 7 ++ var 256 5 (natToBits 5 256)),
    ("extern-tag", #[false, true]), ("extern-len", #[false, true] ++ natToBits 5 8), ("extern-cut", #[false, true] ++ natToBits 9 9 ++ natToBits 5 8),
    ("extern-0", #[false, true] ++ natToBits 0 9), ("extern-511", #[false, true] ++ natToBits 511 9 ++ natToBits 5 511), ("one-bit", #[true]), ("none", #[false, false])]

private def reads (suite : String) (op : TonEnvInstr) : Array OracleCase :=
  addrs.flatMap fun (n, a) => #[("", #[]), ("/tail", #[true, false, true])].map fun (t, tail) =>
    { name := s!"oracle/address/{n}{t}", instr := { name := suite }, program := #[.tonEnvOp op], initStack := #[.int (.num 7), sl (a ++ tail)] }

/-- The addresses (and none) into a builder with room for all of it, for all but a bit, for nothing. -/
private def stores (suite : String) (op : TonEnvInstr) : Array OracleCase :=
  let std := #[true, false, false] ++ natToBits 255 8 ++ natToBits 9 256
  (addrs.map fun (n, a) => (n, sl a)).push ("null", .null) |>.flatMap fun (n, a) =>
    (#[1023 - std.size, 1024 - std.size, 1022, 1023] : Array Nat).map fun used =>
      { name := s!"oracle/address/{n}/used{used}", instr := { name := suite }, program := #[.tonEnvOp op],
        initStack := #[a, .builder { bits := Array.replicate used true, refs := #[] }] }

/-- The cases of the suite named `suite`. -/
def casesFor (suite : String) : Array OracleCase :=
  match suite with
  | "LDMSGADDR" => reads suite (.ldMsgAddr false)
  | "LDMSGADDRQ" => reads suite (.ldMsgAddr true)
  | "PARSEMSGADDR" => reads suite (.parseMsgAddr false)
  | "PARSEMSGADDRQ" => reads suite (.parseMsgAddr true)
  | "REWRITESTDADDR" => reads suite (.rewriteStdAddr false)
  | "REWRITESTDADDRQ" => reads suite (.rewriteStdAddr true)
  | "REWRITEVARADDR" => reads suite (.rewriteVarAddr false)
  | "REWRITEVARADDRQ" => reads suite (.rewriteVarAddr true)
  | "LDSTDADDR" => reads suite (.ldStdAddr false)
  | "LDSTDADDRQ" => reads suite (.ldStdAddr true)
  | "LDOPTSTDADDR" => reads suite (.ldOptStdAddr false)
  | "LDOPTSTDADDRQ" => reads suite (.ldOptStdAddr true)
  | "STSTDADDR" => stores suite (.stStdAddr false)
  | "STSTDADDRQ" => stores suite (.stStdAddr true)
  | "STOPTSTDADDR" => stores suite (.stOptStdAddr false)
  | "STOPTSTDADDRQ" => stores suite (.stOptStdAddr true)
  | _ => #[]

end Tests.Gen.Addresses
