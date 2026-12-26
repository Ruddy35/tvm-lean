import TvmLean.Model
import TvmLean.Semantics.VM.Ops.Stack
import TvmLean.Semantics.VM.Ops.Cells
import TvmLean.Semantics.VM.Ops.Gas
import TvmLean.Semantics.VM.Ops.Cont
import TvmLean.Semantics.VM.Ops.State

namespace TvmLean

def VM.checkUnderflow (n : Nat) : VM Unit := do
  let st ← get
  if st.stack.size < n then
    throw .stkUnd

/-- The count of the stack operations that take it from the stack (`PICK`, `ROLL`, `ROLLREV`,
`BLKSWX`, `REVX`, `DROPX`, `XCHGX`, `CHKDEPTH`, `ONLYTOPX`, `ONLYX`): C++ `pop_smallint_range` up to
`2^30 - 1` from version 4, up to 255 before (stackops.cpp:404-530). -/
def VM.popStackCount : VM Nat := do
  VM.popNatUpTo (if (← get).globalVersion ≥ 4 then (1 <<< 30) - 1 else 255)

/-- The cell loader of C++ `load_cell_slice_impl` (cells/CellSlice.cpp) in this VM: a library cell
is replaced by the root of its library from `VmState.libraries`, any other exotic cell is cell_und
(`libraryResolveLoads` at the VM's global version), and so is a library the step refuses
(`VmState.librariesRefused`, `max_library_loads`). Passed as `resolve` to the dictionary functions,
which load every node this way; `VM.registerCellLoad` charges the loads and registers the libraries
loaded. -/
def VM.cellResolver : VM (Cell → Except Excno Cell) := do
  let st ← get
  return fun c => (libraryResolveLoads st.libraries st.globalVersion c st.librariesRefused).2

/-- C++ `load_cell_slice` / `load_cell_slice_ref`: the load of `c` is charged (with the loads of
following a library, `VM.registerCellLoad`), then `c` is resolved as by `VM.cellResolver`. -/
def VM.loadCellSlice (c : Cell) : VM Slice := do
  VM.registerCellLoad c
  let st ← get
  match (libraryResolveLoads st.libraries st.globalVersion c st.librariesRefused).2 with
  | .ok r => return Slice.ofCell r
  | .error e => throw e

/-- C++ `VmState::load_library` (vm.cpp:644-668) called by an instruction itself (`XLOAD`, from
version 5): the library is admitted (`VmState.admitLibrary`, `max_library_loads`), then looked up in
the VM's library collections (free from version 4); `none` if refused or not found. -/
def VM.loadLibrary (hash : BitString) : VM (Option Cell) := do
  let (st, refused) := (← get).admitLibrary hash
  set st
  if refused then
    return none
  return st.libraries.findSome? (lookupLibraryIn? hash ·)

/-- C++ `DataCell::create` (cells/DataCell.cpp:78) of a new ordinary cell with references `refs`,
its creation already charged: cell_ov if it would be deeper than `Cell.maxDepth` (`CellBuilder::
finalize` throws `CellWriteError`, `VmState::run_inner` turns it into cell_ov). The charge comes before
(`register_cell_create`, CellBuilder.cpp:45-66, 85-98), and from version 4 it throws at once where it exhausts the
gas: out of gas then, not cell_ov. -/
def VM.checkNewCellDepth (refs : Array Cell) : VM Unit := do
  if !Cell.refsDepthOk refs then
    if (← get).gasExhaustedNow then
      throw .outOfGas
    throw .cellOv

/-- `VM.checkNewCellDepth` where the creation is not charged (`CellBuilder::finalize_novm`: `BTOS`, `HASHBU`): cell_ov. -/
def VM.checkNovmCellDepth (refs : Array Cell) : VM Unit := do
  if !Cell.refsDepthOk refs then
    throw .cellOv

/-- Gas for the `created` cells of a dictionary set operation (C++ `dict_set`, `dict_lookup_set`,
`pfx_dict_set`, dict.cpp) whose new root is `newRoot?`; `path` gives the nodes on the key's path in
it, root first (`dictKeyPath`, `pfxDictKeyPath`). C++ creates the cells bottom-up — the leaf of the
key, the lower part of a split edge (when `created` exceeds the path by one), then the forks of the
path up to the root — each charged before `DataCell::create`, which fails at the first one deeper
than `Cell.maxDepth` (cell_ov). Depth grows towards the root, so the root decides whether one fails;
the cells up to the lowest failing one are then charged. -/
def VM.chargeDictSetCreates (newRoot? : Option Cell) (created : Nat) (path : Cell → Array Cell) : VM Unit := do
  if created == 0 then
    return
  match newRoot? with
  | some root =>
      if !Cell.refsDepthOk root.refs then
        let nodes := path root
        let split : Nat := created - nodes.size
        -- the lowest node over the limit, counted from the leaf
        let up : Nat := (nodes.reverse.findIdx? (fun c => !Cell.refsDepthOk c.refs)).getD 0
        VM.chargeCellCreates (if up == 0 then 1 else up + split + 1)
        throw .cellOv
  | none => pure ()
  VM.chargeCellCreates created

/-- Gas for the `created` cells of a dictionary delete (C++ `dict_lookup_delete`,
`pfx_dict_lookup_delete`, dict.cpp:1117-1187, 913-998) whose new root is `newRoot?`: the edge merged with
the child left, then the forks of the path of the deleted key up to the root, the first `created` nodes
of `path`. The merged edge and the forks take the content of the nodes loaded, so where a node is a library
cell (of depth 0) the new cells are as deep as its library: C++ fails at the first one deeper than
`Cell.maxDepth` (`CellBuilder::finalize`, cell_ov), as for a set. -/
abbrev VM.chargeDictDeleteCreates (newRoot? : Option Cell) (created : Nat) (path : Cell → Array Cell) : VM Unit :=
  VM.chargeDictSetCreates newRoot? created fun root => (path root).extract 0 created

/-- C++ `VmState::throw_exception` called by an instruction: `raise` makes the exception stack and
continuation, then the exception gas is charged (`consume_gas_chk`, vm.cpp:389, 399: out of gas at once
in every version) and the jump to `c2` fails with stk_und if `c2` expects more arguments than the stack
holds (`adjust_jump_cont`). -/
def VM.throwToHandler (raise : VmState → VmState) : VM Unit := do
  modify raise
  modify fun st => st.consumeGas exceptionGasPrice
  if (← get).gas.remaining < 0 then
    throw .outOfGas
  if (← get).excHandlerNeedsMoreArgs then
    throw .stkUnd

/--
Marks an instruction path as not yet implemented.

The VM core still uses `Excno` as the execution error channel, so this bridges the
structured `VmError.unimplemented` marker to `Excno.unimplemented`.
-/
def VM.unimplementedInstr (id : InstrId) (msg : String := "not yet implemented") : VM α := do
  let _ : VmError := .unimplemented id msg
  throw .unimplemented

def VM.execNullSwapIf (cond : Bool) (depth : Nat) (count : Nat) : VM Unit := do
  -- Matches C++ `exec_null_swap_if` / `exec_null_swap_if_many` (tupleops.cpp).
  let st ← get
  if depth + 1 > st.stack.size then
    throw .stkUnd
  let x ← VM.popIntFinite
  let trigger : Bool := if cond then x != 0 else x == 0
  if trigger then
    for _ in [0:count] do
      VM.push .null
    for i in [0:depth] do
      VM.swap i (i + count)
  VM.push (.int (.num x))

def VM.getUnpackedConfigTuple : VM (Array Value) := do
  -- Mirrors C++ `get_unpacked_config_tuple(st)` (tonops.cpp:131-142):
  --   t1 := tuple_index(c7, 0); t2 := tuple_index(t1, 14); return t2
  -- each `as_tuple_range(255)` (stack.cpp:312-319): type_chk for a tuple of more than 255 entries
  match (← get).regs.c7[0]? with
  | none => throw .rangeChk
  | some (Value.tuple params) =>
      if 255 < params.size then
        throw .typeChk
      match params[14]? with
      | none => throw .rangeChk
      | some (Value.tuple unpacked) => if 255 < unpacked.size then throw .typeChk else return unpacked
      | some _ => throw .typeChk
  | some _ =>
      throw .typeChk

/-- C++ `Config::do_get_msg_prices` (mc-config.cpp, `tlb::unpack`: trailing data allowed), cell_und
when it does not parse: (lump_price, bit_price, cell_price, ihr_factor, first_frac). -/
def parseMsgPrices (pricesCs : Slice) : Except Excno (Int × Int × Int × Nat × Nat) := do
  let (tag, s1) ← pricesCs.takeBitsAsNatCellUnd 8
  if tag != 0xea then
    throw .cellUnd
  let (lumpPrice, s2) ← s1.takeBitsAsNatCellUnd 64
  let (bitPrice, s3) ← s2.takeBitsAsNatCellUnd 64
  let (cellPrice, s4) ← s3.takeBitsAsNatCellUnd 64
  let (ihrFactor, s5) ← s4.takeBitsAsNatCellUnd 32 -- ihr_price_factor
  let (firstFrac, s6) ← s5.takeBitsAsNatCellUnd 16
  let (_, _) ← s6.takeBitsAsNatCellUnd 16 -- next_frac
  return (Int.ofNat lumpPrice, Int.ofNat bitPrice, Int.ofNat cellPrice, ihrFactor, firstFrac)

def VM.getMsgPrices (isMasterchain : Bool) : VM (Int × Int × Int × Nat × Nat) := do
  -- Mirrors `util::get_msg_prices(get_unpacked_config_tuple(st), is_masterchain)`.
  -- Returns (lump_price, bit_price, cell_price, ihr_factor, first_frac).
  let unpacked ← VM.getUnpackedConfigTuple
  let idx : Nat := if isMasterchain then 4 else 5
  match unpacked[idx]? with
  | some (.slice pricesCs) =>
      match parseMsgPrices pricesCs with
      | .ok p => return p
      | .error e => throw e
  | some .null => throw .typeChk
  | some _ => throw .typeChk
  | none => throw .rangeChk

def VM.getGasPrices (isMasterchain : Bool) : VM (Nat × Nat × Nat) := do
  -- Mirrors `util::get_gas_prices(get_unpacked_config_tuple(st), is_masterchain)`.
  -- Returns (gas_price, flat_gas_limit, flat_gas_price).
  let unpacked ← VM.getUnpackedConfigTuple
  let idx : Nat := if isMasterchain then 2 else 3

  let parseTail (tag : Nat) (flat : Bool) (s : Slice) : Except Excno Nat := do
    if tag == 0xdd then
      -- `do_get_gas_limits_prices` (mc-config.cpp:795-806) tries `gas_prices_ext#de` on what follows
      -- `gas_flat_pfx#d1`, but `gas_prices#dd` on the whole slice (`cs = cs0`): after the prefix it is
      -- not read
      if flat then
        throw .cellUnd
      let (gasPrice, s2) ← s.takeBitsAsNatCellUnd 64
      let (_, s3) ← s2.takeBitsAsNatCellUnd 64 -- gas_limit
      let (_, s4) ← s3.takeBitsAsNatCellUnd 64 -- gas_credit
      let (_, s5) ← s4.takeBitsAsNatCellUnd 64 -- block_gas_limit
      let (_, s6) ← s5.takeBitsAsNatCellUnd 64 -- freeze_due_limit
      let (_, _) ← s6.takeBitsAsNatCellUnd 64 -- delete_due_limit
      return gasPrice
    else if tag == 0xde then
      let (gasPrice, s2) ← s.takeBitsAsNatCellUnd 64
      let (_, s3) ← s2.takeBitsAsNatCellUnd 64 -- gas_limit
      let (_, s4) ← s3.takeBitsAsNatCellUnd 64 -- special_gas_limit
      let (_, s5) ← s4.takeBitsAsNatCellUnd 64 -- gas_credit
      let (_, s6) ← s5.takeBitsAsNatCellUnd 64 -- block_gas_limit
      let (_, s7) ← s6.takeBitsAsNatCellUnd 64 -- freeze_due_limit
      let (_, _) ← s7.takeBitsAsNatCellUnd 64 -- delete_due_limit
      return gasPrice
    else
      throw .cellUnd

  let parseGasLimitsPrices (cs : Slice) : Except Excno (Nat × Nat × Nat) := do
    let (tag0, s1) ← cs.takeBitsAsNatCellUnd 8
    if tag0 == 0xd1 then
      let (flatLimit, s2) ← s1.takeBitsAsNatCellUnd 64
      let (flatPrice, s3) ← s2.takeBitsAsNatCellUnd 64
      let (tag1, s4) ← s3.takeBitsAsNatCellUnd 8
      let gasPrice ← parseTail tag1 true s4
      return (gasPrice, flatLimit, flatPrice)
    else
      let gasPrice ← parseTail tag0 false s1
      return (gasPrice, 0, 0)

  match unpacked[idx]? with
  | some (.slice pricesCs) =>
      match (parseGasLimitsPrices pricesCs : Except Excno (Nat × Nat × Nat)) with
      | .ok (gasPrice, flatGasLimit, flatGasPrice) => return (gasPrice, flatGasLimit, flatGasPrice)
      | .error e => throw e
  | some .null => throw .typeChk
  | some _ => throw .typeChk
  | none => throw .rangeChk

def VM.extractCc (saveCr : Nat) (stackCopy : Int := -1) (ccArgs : Int := -1) : VM Continuation := do
  -- Mirrors C++ `VmState::extract_cc(save_cr, stack_copy, cc_args)`.
  let st ← get
  let codeAfter : Slice ←
    match st.cc with
    | .ordinary code _ _ _ => pure code
    | _ => throw .typeChk

  let depth : Nat := st.stack.size
  let mut bottom : Stack := #[]
  let mut newStack : Stack := st.stack
  let mut chargeSplitGas : Bool := false

  if decide (stackCopy < 0) then
    -- Keep the whole stack, capture nothing.
    bottom := #[]
    newStack := st.stack
  else
    let copy : Nat := stackCopy.toNat
    if copy > depth then
      throw .stkUnd
    if copy = depth then
      bottom := #[]
      newStack := st.stack
    else if copy = 0 then
      bottom := st.stack
      newStack := #[]
    else
      let split : Nat := depth - copy
      bottom := st.stack.take split
      newStack := st.stack.extract split depth
      chargeSplitGas := true

  -- Update stack and charge stack gas only when we actually split off a non-empty `newStack` via `copy > 0`.
  -- C++ charges only for the strict split path (`0 < copy < depth`).
  let st :=
    if chargeSplitGas then
      ({ st with stack := newStack }).consumeStackGas newStack.size
    else
      { st with stack := newStack }

  -- `consume_stack_gas(new_stk)` (vm.cpp:359) throws out of gas at once: the jump after it, which may
  -- charge the stack of the callee, is not made (`CALLCCVARARGS` splits off up to 254 values; the
  -- first 32 are free)
  if chargeSplitGas && st.gasExhaustedNow then
    set st
    throw .outOfGas

  let mut ccCregs : OrdCregs := OrdCregs.empty
  let mut regs := st.regs
  if (saveCr &&& 1) = 1 then
    ccCregs := { ccCregs with c0 := some regs.c0 }
    regs := { regs with c0 := .quit 0 }
  if (saveCr &&& 2) = 2 then
    ccCregs := { ccCregs with c1 := some regs.c1 }
    regs := { regs with c1 := .quit 1 }
  if (saveCr &&& 4) = 4 then
    ccCregs := { ccCregs with c2 := some regs.c2 }

  set { st with regs := regs }

  let ccCdata : OrdCdata := { stack := bottom, nargs := ccArgs }
  return .ordinary codeAfter (.quit 0) ccCregs ccCdata

def VM.pushCode : VM Unit := do
  -- Mirrors C++ `VmState::push_code()`: push current remaining code slice.
  let st ← get
  match st.cc with
  | .ordinary code _ _ _ =>
      VM.push (.slice code)
  | _ =>
      throw .typeChk

end TvmLean
