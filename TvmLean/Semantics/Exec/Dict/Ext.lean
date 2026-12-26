import TvmLean.Semantics.Exec.Common

namespace TvmLean

/-! DICTEXT family: newer dict ops (LDDICTS, *SETGET/*DELGET, SUBDICT*, PFXDICT*). -/

namespace DictExt

private def pushBool (b : Bool) : VM Unit :=
  VM.pushSmallInt (if b then -1 else 0)

private def pushDictRoot (c? : Option Cell) : VM Unit := do
  match c? with
  | none => VM.push .null
  | some c => VM.push (.cell c)

private def consumeCreatedGas (created : Nat) : VM Unit :=
  VM.chargeCellCreates created

private def registerLoaded (loaded : Array Cell) : VM Unit := do
  for c in loaded do
    VM.registerCellLoad c

private def prechargeRootLoad (dictCell? : Option Cell) : VM Unit := do
  match dictCell? with
  | some c => VM.registerCellLoad c
  | none => pure ()

private def loadedWithoutRoot (dictCell? : Option Cell) (loaded : Array Cell) : Array Cell :=
  match dictCell? with
  | none => loaded
  | some root => loaded.filter (fun c => c != root)

/-- Cells loaded by `dictExtractPrefixGo` up to the point where it stops, including the node at
which it fails. C++ loads (and charges) each node before validating it, so on the error path these
loads are still paid for. Same traversal and termination measure as `dictExtractPrefixGo`. -/
def dictExtractPrefixVisited (keyBits : Nat) (pfx : BitString) (prefixLen : Nat)
    (cell : Cell) (m : Nat) (resolve : Cell → Except Excno Cell := Cell.rejectSpecial) : Array Cell :=
  let remaining : Nat := keyBits - m
  match parseDictLabel (resolve := resolve) cell remaining with
  | .error _ => #[cell]
  | .ok lbl =>
      match dictValidateNodeExt lbl remaining with
      | .error _ => #[cell]
      | .ok _ =>
          let l : Nat := Nat.min (prefixLen - m) lbl.len
          if bitsCommonPrefixLen (dictLabelBits lbl) (pfx.extract m (m + l)) < l then
            #[cell]
          else if hlt : m + lbl.len < prefixLen then
            if !lbl.remainder.haveRefs 2 then
              #[cell]
            else
              let m1 : Nat := m + lbl.len
              let child := lbl.remainder.cell.refs[if pfx[m1]! then 1 else 0]!
              #[cell] ++ dictExtractPrefixVisited (resolve := resolve) keyBits pfx prefixLen child (m1 + 1)
          else
            #[cell]
termination_by prefixLen - m
decreasing_by all_goals (simp_wf; omega)

private def extractRefOrThrow (valueSlice : Slice) : VM Cell := do
  if valueSlice.bitsRemaining == 0 && valueSlice.refsRemaining == 1 then
    return valueSlice.cell.refs[valueSlice.refPos]!
  else
    throw .dictErr

private def slicePrefix (s : Slice) (bits : Nat) (refs : Nat := 0) : Except Excno (Slice × Slice) := do
  if !s.haveBits bits || !s.haveRefs refs then
    throw .cellUnd
  let mid : Slice := { s with bitPos := s.bitPos + bits, refPos := s.refPos + refs }
  let prefixCell : Cell := Slice.prefixCell s mid
  return (Slice.ofCell prefixCell, mid)

/-! Prefix dictionary helpers (TON `PrefixDictionary`, `pfx_dict_set`, `pfx_dict_lookup_delete`). -/

private def pfxLabelCommonPrefixLen (labelBits keyBits : BitString) (m : Nat) : Nat :=
  let cmpLen : Nat := Nat.min m labelBits.size
  let keyPart : BitString := keyBits.take cmpLen
  bitsCommonPrefixLen labelBits keyPart

-- `go` lifted to the top level so that its termination can be proved (measure: remaining key
-- length `m`, which strictly decreases on every descent). Behaviour is unchanged.
/-- C++ `PrefixDictionary::lookup_prefix`. Every visited node is loaded (and charged) before it is
parsed, so an error carries the cells loaded up to and including the failing node: their loads are
charged before the error is raised, as in C++ (`LabelParser` loads the cell, then fails). -/
private def pfxLookupPrefixGo (keyBits : BitString) (keyLen : Nat) (cell : Cell) (nRem m pos : Nat)
    (loaded : Array Cell) (resolve : Cell → Except Excno Cell := Cell.rejectSpecial) : Except (Excno × Array Cell) (Option Slice × Nat × Array Cell) := do
  let loaded := loaded.push cell
  let lbl ←
    match parseDictLabel (resolve := resolve) cell nRem with
    | .ok l => pure l
    | .error e => throw (e, loaded)
  let labelBits : BitString := dictLabelBits lbl
  let l : Nat :=
    let keyPart := keyBits.extract pos (pos + Nat.min m lbl.len)
    bitsCommonPrefixLen labelBits keyPart
  if l < lbl.len then
    return (none, pos + l, loaded)
  let nRem := nRem - lbl.len
  let m := m - lbl.len
  let pos := pos + lbl.len
  let payload0 : Slice := lbl.remainder.advanceBits lbl.storedBits
  if !payload0.haveBits 1 then
    throw (.dictErr, loaded)
  let ctor : Bool := (payload0.readBits 1)[0]!
  let payload : Slice := { payload0 with bitPos := payload0.bitPos + 1 }
  if !ctor then
    return (some payload, pos, loaded)
  -- Fork node
  if nRem = 0 then
    throw (.dictErr, loaded)
  if payload.bitsRemaining != 0 || payload.refsRemaining != 2 then
    throw (.dictErr, loaded)
  if hm : m = 0 then
    return (none, keyLen, loaded)
  else
    let swBit : Bool := keyBits[pos]!
    let child := payload.cell.refs[if swBit then 1 else 0]!
    pfxLookupPrefixGo (resolve := resolve) keyBits keyLen child (nRem - 1) (m - 1) (pos + 1) loaded
termination_by m
decreasing_by all_goals (simp_wf; omega)

private def pfxLookupPrefixWithCells (root : Option Cell) (keyBits : BitString) (keyLen : Nat) (n : Nat) (resolve : Cell → Except Excno Cell := Cell.rejectSpecial) :
    Except (Excno × Array Cell) (Option Slice × Nat × Array Cell) := do
  match root with
  | none => return (none, 0, #[])
  | some rootCell => pfxLookupPrefixGo (resolve := resolve) keyBits keyLen rootCell n keyLen 0 #[]

private def pfxSetGenAuxWithCells (root : Option Cell) (key : BitString) (n : Nat)
    (storeVal : Builder → Except Excno Builder) (mode : DictSetMode) (resolve : Cell → Except Excno Cell := Cell.rejectSpecial) :
    Except (Excno × Array Cell) (Option Cell × Bool × Nat × Array Cell) := do
  let m : Nat := key.size
  if m > n then
    return (root, false, 0, #[])
  match root with
  | none =>
      if mode == .replace then
        return (none, false, 0, #[])
      let enc : BitString := dictLabelEncode key m n
      let b0 ← withLoads #[] (builderStoreBitsChecked Builder.empty enc)
      let b1 ← withLoads #[] (builderStoreBitsChecked b0 #[false]) -- leaf ctor = 0
      let b2 ← withLoads #[] (storeVal b1)
      return (some b2.finalize, true, 1, #[])
  | some cell =>
      -- C++ `LabelParser` loads `cell` first: an error below leaves it loaded
      let lbl ← withLoads #[cell] (parseDictLabel (resolve := resolve) cell n)
      let labelBits : BitString := dictLabelBits lbl
      let l : Nat :=
        let keyPart := key.take (Nat.min m lbl.len)
        bitsCommonPrefixLen labelBits keyPart
      if l < lbl.len then
        if l = m || mode == .replace then
          return (some cell, false, 0, #[cell])

        -- Insert a new fork inside the current edge.
        let q : Nat := l + 1
        let newKey : BitString := key.extract q m
        let enc1 : BitString := dictLabelEncode newKey (m - q) (n - q)
        let b1 ← withLoads #[cell] (builderStoreBitsChecked Builder.empty enc1)
        let b1 ← withLoads #[cell] (builderStoreBitsChecked b1 #[false])
        let b1 ← withLoads #[cell] (storeVal b1)
        let cNew := b1.finalize

        let t : Nat := lbl.len - q
        let oldSuffix : BitString := labelBits.extract q lbl.len
        let payloadSlice : Slice := lbl.remainder.advanceBits lbl.storedBits
        let payloadCell : Cell := payloadSlice.toCellRemaining
        let enc2 : BitString := dictLabelEncode oldSuffix t (n - q)
        let b2 ← withLoads #[cell] (builderStoreBitsChecked Builder.empty enc2)
        let b2 ← withLoads #[cell] (builderAppendCellChecked b2 payloadCell)
        let cOld := b2.finalize

        let prefBits : BitString := key.take l
        let encF : BitString := dictLabelEncode prefBits l n
        let bF ← withLoads #[cell] (builderStoreBitsChecked Builder.empty encF)
        let bF ← withLoads #[cell] (builderStoreBitsChecked bF #[true]) -- fork ctor = 1
        let swBit : Bool := key[l]!
        let (left, right) := if swBit then (cOld, cNew) else (cNew, cOld)
        let bF ← withLoads #[cell] (builderStoreRefChecked bF left)
        let bF ← withLoads #[cell] (builderStoreRefChecked bF right)
        return (some bF.finalize, true, 3, #[cell])

      -- Label matches fully.
      let payload0 : Slice := lbl.remainder.advanceBits lbl.storedBits
      if !payload0.haveBits 1 then
        throw (.dictErr, #[cell])
      let ctor : Bool := (payload0.readBits 1)[0]!
      let payload : Slice := { payload0 with bitPos := payload0.bitPos + 1 }
      let nRem : Nat := n - lbl.len
      let mRem : Nat := m - lbl.len
      if !ctor then
        -- Leaf
        if mRem != 0 || mode == .add then
          return (some cell, false, 0, #[cell])
        let enc : BitString := dictLabelEncode key m n
        let b0 ← withLoads #[cell] (builderStoreBitsChecked Builder.empty enc)
        let b0 ← withLoads #[cell] (builderStoreBitsChecked b0 #[false])
        let b0 ← withLoads #[cell] (storeVal b0)
        return (some b0.finalize, true, 1, #[cell])

      -- Fork. With no bits left after its label (`nRem = 0`) the key ends here too (`m ≤ n`): unchanged below, where
      -- `lookup_prefix` throws (dict.cpp:868-879)
      if payload.bitsRemaining != 0 || payload.refsRemaining != 2 then
        throw (.dictErr, #[cell])
      if hm : mRem = 0 then
        return (some cell, false, 0, #[cell])
      else
        -- proof-only fact (no runtime effect): needed for the termination argument
        have hlt : lbl.len < key.size := Nat.lt_of_sub_ne_zero hm
        let swBit : Bool := key[lbl.len]!
        let childKey : BitString := key.extract (lbl.len + 1) m
        let left0 := payload.cell.refs[0]!
        let right0 := payload.cell.refs[1]!
        if swBit then
          let (rightNew?, ok, createdChild, loadedChild) ←
            underCell cell (pfxSetGenAuxWithCells (resolve := resolve) (some right0) childKey (nRem - 1) storeVal mode)
          if !ok then
            return (some cell, false, 0, #[cell] ++ loadedChild)
          match rightNew? with
          | none => throw (.dictErr, #[cell] ++ loadedChild)
          | some rightNew =>
              let enc : BitString := dictLabelEncode (key.take lbl.len) lbl.len n
              let b ← withLoads (#[cell] ++ loadedChild) (builderStoreBitsChecked Builder.empty enc)
              let b ← withLoads (#[cell] ++ loadedChild) (builderStoreBitsChecked b #[true])
              let b ← withLoads (#[cell] ++ loadedChild) (builderStoreRefChecked b left0)
              let b ← withLoads (#[cell] ++ loadedChild) (builderStoreRefChecked b rightNew)
              return (some b.finalize, true, createdChild + 1, #[cell] ++ loadedChild)
        else
          let (leftNew?, ok, createdChild, loadedChild) ←
            underCell cell (pfxSetGenAuxWithCells (resolve := resolve) (some left0) childKey (nRem - 1) storeVal mode)
          if !ok then
            return (some cell, false, 0, #[cell] ++ loadedChild)
          match leftNew? with
          | none => throw (.dictErr, #[cell] ++ loadedChild)
          | some leftNew =>
              let enc : BitString := dictLabelEncode (key.take lbl.len) lbl.len n
              let b ← withLoads (#[cell] ++ loadedChild) (builderStoreBitsChecked Builder.empty enc)
              let b ← withLoads (#[cell] ++ loadedChild) (builderStoreBitsChecked b #[true])
              let b ← withLoads (#[cell] ++ loadedChild) (builderStoreRefChecked b leftNew)
              let b ← withLoads (#[cell] ++ loadedChild) (builderStoreRefChecked b right0)
              return (some b.finalize, true, createdChild + 1, #[cell] ++ loadedChild)
termination_by key.size
decreasing_by all_goals (simp_wf; omega)

private def pfxLookupDeleteWithCells (root : Option Cell) (key : BitString) (n : Nat) (resolve : Cell → Except Excno Cell := Cell.rejectSpecial) :
    Except (Excno × Array Cell) (Option Slice × Option Cell × Nat × Array Cell) := do
  let m : Nat := key.size
  match root with
  | none => return (none, none, 0, #[])
  | some cell =>
      -- C++ `LabelParser` loads `cell` first: an error below leaves it loaded
      let lbl ← withLoads #[cell] (parseDictLabel (resolve := resolve) cell n)
      let labelBits : BitString := dictLabelBits lbl
      let l : Nat :=
        let keyPart := key.take (Nat.min m lbl.len)
        bitsCommonPrefixLen labelBits keyPart
      if hl : l < lbl.len then
        return (none, some cell, 0, #[cell])
      else
        let payload0 : Slice := lbl.remainder.advanceBits lbl.storedBits
        if !payload0.haveBits 1 then
          throw (.dictErr, #[cell])
        let ctor : Bool := (payload0.readBits 1)[0]!
        let payload : Slice := { payload0 with bitPos := payload0.bitPos + 1 }
        if !ctor then
          if lbl.len < m then
            return (none, some cell, 0, #[cell])
          return (some payload, none, 0, #[cell])
        -- Fork
        if payload.bitsRemaining != 0 || payload.refsRemaining != 2 then
          throw (.dictErr, #[cell])
        if heq : lbl.len = m then
          return (none, some cell, 0, #[cell])
        else
          -- proof-only facts (no runtime effect): needed for the termination argument
          have hl' : lbl.len ≤ bitsCommonPrefixLen labelBits (key.take (Nat.min m lbl.len)) := Nat.le_of_not_lt hl
          have hb := bitsCommonPrefixLen_le_right labelBits (key.take (Nat.min m lbl.len))
          have hs : (key.take (Nat.min m lbl.len)).size ≤ key.size := by
            simp [Array.take]; omega
          have hlt : lbl.len < key.size := by
            have : lbl.len ≠ key.size := heq
            omega
          let swBit : Bool := key[lbl.len]!
          let childKey : BitString := key.extract (lbl.len + 1) m
          let left0 := payload.cell.refs[0]!
          let right0 := payload.cell.refs[1]!
          let child0 := if swBit then right0 else left0
          let (oldVal?, childNew?, createdChild, loadedChild) ←
            underCell cell (pfxLookupDeleteWithCells (resolve := resolve) (some child0) childKey (n - lbl.len - 1))
          match oldVal? with
          | none =>
              return (none, some cell, 0, #[cell] ++ loadedChild)
          | some oldVal =>
              match childNew? with
              | some childNew =>
                  -- Both children present: rebuild fork with updated child. C++ writes the label anew
                  -- (`append_dict_label`, dict.cpp:975), not the bits of `cell`, which may be a library
                  -- cell or have its label encoded otherwise.
                  let newRefs : Array Cell := if swBit then #[left0, childNew] else #[childNew, right0]
                  let newCell : Cell := Cell.mkOrdinary (dictLabelEncode labelBits lbl.len n ++ #[true]) newRefs
                  return (some oldVal, some newCell, createdChild + 1, #[cell] ++ loadedChild)
              | none =>
                  -- One child removed: merge current edge with the surviving child (C++ loads it first).
                  let survivorBit : Bool := !swBit
                  let survivor : Cell := if swBit then left0 else right0
                  let childN : Nat := n - lbl.len - 1
                  let lbl2 ← withLoads (#[cell] ++ loadedChild ++ #[survivor]) (parseDictLabel (resolve := resolve) survivor childN)
                  let childLabelBits : BitString := dictLabelBits lbl2
                  let combinedLabelBits : BitString := dictLabelBits lbl ++ #[survivorBit] ++ childLabelBits
                  let combinedLen : Nat := lbl.len + 1 + lbl2.len
                  let enc : BitString := dictLabelEncode combinedLabelBits combinedLen n
                  let payload2 : Slice := lbl2.remainder.advanceBits lbl2.storedBits
                  let payloadCell2 : Cell := payload2.toCellRemaining
                  let b0 ← withLoads (#[cell] ++ loadedChild ++ #[survivor]) (builderStoreBitsChecked Builder.empty enc)
                  let b1 ← withLoads (#[cell] ++ loadedChild ++ #[survivor]) (builderAppendCellChecked b0 payloadCell2)
                  return (some oldVal, some b1.finalize, createdChild + 1, #[cell] ++ loadedChild ++ #[survivor])
termination_by key.size
decreasing_by all_goals (simp_wf; omega)

end DictExt

set_option maxHeartbeats 1000000 in
def execInstrDictExt (i : Instr) (next : VM Unit) : VM Unit := do
  match i with
  | .dictExt op =>
      match op with
      | .lddicts preload =>
          let s ← VM.popSlice
          if !s.haveBits 1 then
            throw .cellUnd
          let present : Bool := (s.readBits 1)[0]!
          let refs : Nat := if present then 1 else 0
          if !s.haveRefs refs then
            throw .cellUnd
          let stop : Slice := { s with bitPos := s.bitPos + 1, refPos := s.refPos + refs }
          let dictCell : Cell := Slice.prefixCell s stop
          VM.push (.slice (Slice.ofCell dictCell))
          if !preload then
            VM.push (.slice stop)

      | .mutGet intKey unsigned byRef mode =>
          VM.checkUnderflow (if mode == .del then 3 else 4)
          let n ← VM.popNatUpTo 1023
          let dictCell? ← VM.popMaybeCell
          let keyBits? : Option BitString ←
            if mode == .del then
              if intKey then
                -- C++ `exec_dict_deleteget` (crypto/vm/dictops.cpp:411) reads the key with
                -- `pop_int_finite` for every form, REF or not: a NaN key is `int_ov`. A key that
                -- does not fit `n` is `range_chk` from `integer_key` (`quiet` is false,
                -- crypto/vm/dict.h:207-208, dict.cpp:432), so the miss branch at
                -- dictops.cpp:412-416 is never taken.
                let idx ← VM.popIntFinite
                match dictKeyBits? idx n unsigned with
                | some bs => pure (some bs)
                | none => throw .rangeChk
              else
                let keySlice ← VM.popSlice
                if keySlice.haveBits n then
                  pure (some (keySlice.readBits n))
                else
                  throw .cellUnd
            else
              if intKey then
                let idxVal ← VM.popInt
                match idxVal with
                | .nan => throw .rangeChk
                | .num idx =>
                    match dictKeyBits? idx n unsigned with
                    | some bs => pure (some bs)
                    | none => throw .rangeChk
              else
                let keySlice ← VM.popSlice
                if keySlice.haveBits n then
                  pure (some (keySlice.readBits n))
                else
                  pure none

          let okFlagFor (setMode : DictSetMode) : Bool := setMode != .add

          match mode with
          | .del =>
              let keyBits ←
                match keyBits? with
                | some bs => pure bs
                | none => throw .cellUnd
              if byRef then
                DictExt.prechargeRootLoad dictCell?
                match dictDeleteWithLoads (resolve := (← VM.cellResolver)) dictCell? keyBits with
                | .error (e, loaded0) =>
                    DictExt.registerLoaded (DictExt.loadedWithoutRoot dictCell? loaded0)
                    throw e
                | .ok (oldVal?, newRoot?, created, loaded) =>
                    let loaded := DictExt.loadedWithoutRoot dictCell? loaded
                    DictExt.registerLoaded loaded
                    VM.chargeDictDeleteCreates newRoot? created (dictKeyPath · keyBits)
                    DictExt.pushDictRoot newRoot?
                    match oldVal? with
                    | none =>
                        DictExt.pushBool false
                    | some oldVal =>
                        let c ← DictExt.extractRefOrThrow oldVal
                        VM.push (.cell c)
                        DictExt.pushBool true
              else
                DictExt.prechargeRootLoad dictCell?
                match dictDeleteWithLoads (resolve := (← VM.cellResolver)) dictCell? keyBits with
                | .error (e, loaded0) =>
                    DictExt.registerLoaded (DictExt.loadedWithoutRoot dictCell? loaded0)
                    throw e
                | .ok (oldVal?, newRoot?, created, loaded) =>
                    let loaded := DictExt.loadedWithoutRoot dictCell? loaded
                    DictExt.registerLoaded loaded
                    VM.chargeDictDeleteCreates newRoot? created (dictKeyPath · keyBits)
                    DictExt.pushDictRoot newRoot?
                    match oldVal? with
                    | none =>
                        DictExt.pushBool false
                    | some oldVal =>
                        VM.push (.slice oldVal)
                        DictExt.pushBool true

          | .set | .replace | .add =>
              let setMode : DictSetMode :=
                match mode with
                | .set => .set
                | .replace => .replace
                | .add => .add
                | .del => .set
              let ok_f : Bool := okFlagFor setMode
              if byRef then
                let newValueRef ← VM.popCell
                let keyBits ←
                  match keyBits? with
                  | some bs => pure bs
                  | none => throw .cellUnd
                DictExt.prechargeRootLoad dictCell?
                match dictLookupSetRefWithCells (resolve := (← VM.cellResolver)) dictCell? keyBits newValueRef setMode with
                | .error e =>
                    let loaded := DictExt.loadedWithoutRoot dictCell? (dictLookupVisitedCells (resolve := (← VM.cellResolver)) dictCell? keyBits)
                    DictExt.registerLoaded loaded
                    throw e
                | .ok (oldVal?, newRoot?, _ok, created, loaded) =>
                    let loaded := DictExt.loadedWithoutRoot dictCell? loaded
                    DictExt.registerLoaded loaded
                    VM.chargeDictSetCreates newRoot? created (dictKeyPath · keyBits)
                    DictExt.pushDictRoot newRoot?
                    match oldVal? with
                    | some oldVal =>
                        let c ← DictExt.extractRefOrThrow oldVal
                        VM.push (.cell c)
                        DictExt.pushBool ok_f
                    | none =>
                        DictExt.pushBool (!ok_f)
              else
                let newValue ← VM.popSlice
                let keyBits ←
                  match keyBits? with
                  | some bs => pure bs
                  | none => throw .cellUnd
                DictExt.prechargeRootLoad dictCell?
                match dictLookupSetSliceWithCells (resolve := (← VM.cellResolver)) dictCell? keyBits newValue setMode with
                | .error e =>
                    let loaded := DictExt.loadedWithoutRoot dictCell? (dictLookupVisitedCells (resolve := (← VM.cellResolver)) dictCell? keyBits)
                    DictExt.registerLoaded loaded
                    throw e
                | .ok (oldVal?, newRoot?, _ok, created, loaded) =>
                    let loaded := DictExt.loadedWithoutRoot dictCell? loaded
                    DictExt.registerLoaded loaded
                    VM.chargeDictSetCreates newRoot? created (dictKeyPath · keyBits)
                    DictExt.pushDictRoot newRoot?
                    match oldVal? with
                    | some oldVal =>
                        VM.push (.slice oldVal)
                        DictExt.pushBool ok_f
                    | none =>
                        DictExt.pushBool (!ok_f)

      | .mutGetB intKey unsigned mode =>
          VM.checkUnderflow 4
          let n ← VM.popNatUpTo 1023
          let dictCell? ← VM.popMaybeCell
          let keyBits? : Option BitString ←
            if intKey then
              let idxVal ← VM.popInt
              match idxVal with
              | .nan => throw .rangeChk
              | .num idx =>
                  match dictKeyBits? idx n unsigned with
                  | some bs => pure (some bs)
                  | none => throw .rangeChk
            else
              let keySlice ← VM.popSlice
              if keySlice.haveBits n then
                pure (some (keySlice.readBits n))
              else
                pure none
          let newValue ← VM.popBuilder
          let keyBits ←
            match keyBits? with
            | some bs => pure bs
            | none => throw .cellUnd
          let ok_f : Bool := mode != .add
          DictExt.prechargeRootLoad dictCell?
          match dictLookupSetBuilderWithCells (resolve := (← VM.cellResolver)) dictCell? keyBits newValue mode with
          | .error e =>
              let loaded := DictExt.loadedWithoutRoot dictCell? (dictLookupVisitedCells (resolve := (← VM.cellResolver)) dictCell? keyBits)
              DictExt.registerLoaded loaded
              throw e
          | .ok (oldVal?, newRoot?, _ok, created, loaded) =>
              let loaded := DictExt.loadedWithoutRoot dictCell? loaded
              DictExt.registerLoaded loaded
              VM.chargeDictSetCreates newRoot? created (dictKeyPath · keyBits)
              DictExt.pushDictRoot newRoot?
              match oldVal? with
              | some oldVal =>
                  VM.push (.slice oldVal)
                  DictExt.pushBool ok_f
              | none =>
                  DictExt.pushBool (!ok_f)

      | .del intKey unsigned =>
          VM.checkUnderflow 3
          let n ← VM.popNatUpTo 1023
          let dictCell? ← VM.popMaybeCell
          let keyBits? : Option BitString ←
            if intKey then
              let idx ← VM.popIntFinite
              pure (dictKeyBits? idx n unsigned)
            else
              let keySlice ← VM.popSlice
              if keySlice.haveBits n then
                pure (some (keySlice.readBits n))
              else
                throw .cellUnd
          match keyBits? with
          | none =>
              -- Matches TON `exec_dict_delete`: out-of-range integer key throws range_chk (no quiet mode).
              throw .rangeChk
          | some keyBits =>
              DictExt.prechargeRootLoad dictCell?
              match dictDeleteWithLoads (resolve := (← VM.cellResolver)) dictCell? keyBits with
              | .error (e, loaded0) =>
                  DictExt.registerLoaded (DictExt.loadedWithoutRoot dictCell? loaded0)
                  throw e
              | .ok (oldVal?, newRoot?, created, loaded) =>
                  let loaded := DictExt.loadedWithoutRoot dictCell? loaded
                  DictExt.registerLoaded loaded
                  VM.chargeDictDeleteCreates newRoot? created (dictKeyPath · keyBits)
                  DictExt.pushDictRoot newRoot?
                  DictExt.pushBool (oldVal?.isSome)

      | .getOptRef intKey unsigned =>
          VM.checkUnderflow 3
          let n ← VM.popNatUpTo 1023
          let dictCell? ← VM.popMaybeCell
          let keyBits? : Option BitString ←
            if intKey then
              let idx ← VM.popIntFinite
              pure (dictKeyBits? idx n unsigned)
            else
              let keySlice ← VM.popSlice
              if keySlice.haveBits n then
                pure (some (keySlice.readBits n))
              else
                throw .cellUnd
          match keyBits? with
          | none =>
              VM.push .null
          | some keyBits =>
              DictExt.prechargeRootLoad dictCell?
              match dictLookupWithCells (resolve := (← VM.cellResolver)) dictCell? keyBits with
              | .error e =>
                  let loaded := DictExt.loadedWithoutRoot dictCell? (dictLookupVisitedCells (resolve := (← VM.cellResolver)) dictCell? keyBits)
                  DictExt.registerLoaded loaded
                  throw e
              | .ok (none, loaded) =>
                  let loaded := DictExt.loadedWithoutRoot dictCell? loaded
                  DictExt.registerLoaded loaded
                  VM.push .null
              | .ok (some valueSlice, loaded) =>
                  let loaded := DictExt.loadedWithoutRoot dictCell? loaded
                  DictExt.registerLoaded loaded
                  let c ← DictExt.extractRefOrThrow valueSlice
                  VM.push (.cell c)

      | .setGetOptRef intKey unsigned =>
          VM.checkUnderflow 4
          let n ← VM.popNatUpTo 1023
          let dictCell? ← VM.popMaybeCell
          let keyBits? : Option BitString ←
            if intKey then
              let idxVal ← VM.popInt
              match idxVal with
              | .nan => throw .rangeChk
              | .num idx =>
                  match dictKeyBits? idx n unsigned with
                  | some bs => pure (some bs)
                  | none => throw .rangeChk
            else
              let keySlice ← VM.popSlice
              if keySlice.haveBits n then
                pure (some (keySlice.readBits n))
              else
                pure none
          let newValue? ← VM.popMaybeCell
          let keyBits : BitString ←
            match keyBits? with
            | some bs => pure bs
            | none => throw .cellUnd
          match newValue? with
          | some newValue =>
              DictExt.prechargeRootLoad dictCell?
              match dictLookupSetRefWithCells (resolve := (← VM.cellResolver)) dictCell? keyBits newValue .set with
              | .error e =>
                  let loaded := DictExt.loadedWithoutRoot dictCell? (dictLookupVisitedCells (resolve := (← VM.cellResolver)) dictCell? keyBits)
                  DictExt.registerLoaded loaded
                  throw e
              | .ok (oldVal?, newRoot?, _ok, created, loaded) =>
                  let loaded := DictExt.loadedWithoutRoot dictCell? loaded
                  DictExt.registerLoaded loaded
                  VM.chargeDictSetCreates newRoot? created (dictKeyPath · keyBits)
                  DictExt.pushDictRoot newRoot?
                  match oldVal? with
                  | none => VM.push .null
                  | some oldVal =>
                      let c ← DictExt.extractRefOrThrow oldVal
                      VM.push (.cell c)
          | none =>
              DictExt.prechargeRootLoad dictCell?
              match dictDeleteWithLoads (resolve := (← VM.cellResolver)) dictCell? keyBits with
              | .error (e, loaded0) =>
                  DictExt.registerLoaded (DictExt.loadedWithoutRoot dictCell? loaded0)
                  throw e
              | .ok (oldVal?, newRoot?, created, loaded) =>
                  let loaded := DictExt.loadedWithoutRoot dictCell? loaded
                  DictExt.registerLoaded loaded
                  VM.chargeDictDeleteCreates newRoot? created (dictKeyPath · keyBits)
                  DictExt.pushDictRoot newRoot?
                  match oldVal? with
                  | none => VM.push .null
                  | some oldVal =>
                      let c ← DictExt.extractRefOrThrow oldVal
                      VM.push (.cell c)

      | .subdictGet intKey unsigned rp =>
          VM.checkUnderflow 4
          let n ← VM.popNatUpTo 1023
          let dictCell? ← VM.popMaybeCell
          let mk : Nat := if intKey then (if unsigned then 256 else 257) else 1023
          let k ← VM.popNatUpTo (Nat.min mk n)
          let prefixBits : BitString ←
            if intKey then
              let idx ← VM.popIntFinite
              match dictKeyBits? idx k unsigned with
              | some bs => pure bs
              | none => throw .cellUnd
          else
            let keySlice ← VM.popSlice
            if keySlice.haveBits k then
              pure (keySlice.readBits k)
            else
              throw .cellUnd
          if k > 0 then
            DictExt.prechargeRootLoad dictCell?
          match dictExtractPrefixSubdictWithCells (resolve := (← VM.cellResolver)) dictCell? n prefixBits k rp with
          -- C++ `exec_subdict_get` (dictops.cpp, TON v2026.08) has no special case for
          -- signed-int RP keys: `cell_und` from label parsing propagates unchanged; `dict_err`
          -- only comes from `cut_prefix_subdict` returning false (handled in the extraction).
          | .error e =>
              -- Nodes loaded before the failure are charged (C++ `load_cell_slice` precedes
              -- `validate_ext`); the root was already precharged above.
              match dictCell? with
              | some root =>
                  if k > 0 && k ≤ n then
                    DictExt.registerLoaded (DictExt.loadedWithoutRoot dictCell?
                      (DictExt.dictExtractPrefixVisited (resolve := (← VM.cellResolver)) n prefixBits k root 0))
              | none => pure ()
              throw e
          | .ok (newRoot?, _changed, created, loaded) =>
              let loaded :=
                if k > 0 then
                  DictExt.loadedWithoutRoot dictCell? loaded
                else
                  loaded
              DictExt.registerLoaded loaded
              DictExt.consumeCreatedGas created
              DictExt.pushDictRoot newRoot?

      | .pfxSet mode =>
          -- C++ `exec_pfx_dict_set` (dictops.cpp:570): `check_underflow(4)` from version 9, 3 before
          VM.checkUnderflow (if (← get).globalVersion ≥ 9 then 4 else 3)
          let n ← VM.popNatUpTo 1023
          let dictCell? ← VM.popMaybeCell
          let keySlice ← VM.popSlice
          let newValue ← VM.popSlice
          let keyBits : BitString := keySlice.readBits keySlice.bitsRemaining
          if keyBits.size > n then
            DictExt.pushDictRoot dictCell?
            DictExt.pushBool false
          else
            DictExt.prechargeRootLoad dictCell?
            let storeVal : Builder → Except Excno Builder :=
              fun b => builderAppendCellChecked b newValue.toCellRemaining
            match DictExt.pfxSetGenAuxWithCells (resolve := (← VM.cellResolver)) dictCell? keyBits n storeVal mode with
            | .error (e, loaded0) =>
                -- the nodes loaded before the error are charged, then the error is raised (C++ order)
                DictExt.registerLoaded (DictExt.loadedWithoutRoot dictCell? loaded0)
                throw e
            | .ok (newRoot?, ok, created, loaded0) =>
                let loaded := DictExt.loadedWithoutRoot dictCell? loaded0
                DictExt.registerLoaded loaded
                VM.chargeDictSetCreates newRoot? created (pfxDictKeyPath · keyBits n)
                DictExt.pushDictRoot newRoot?
                DictExt.pushBool ok

      | .pfxDel =>
          -- C++ `exec_pfx_dict_delete` (dictops.cpp:584): `check_underflow(3)` from version 9, 2 before
          VM.checkUnderflow (if (← get).globalVersion ≥ 9 then 3 else 2)
          let n ← VM.popNatUpTo 1023
          let dictCell? ← VM.popMaybeCell
          let keySlice ← VM.popSlice
          let keyBits : BitString := keySlice.readBits keySlice.bitsRemaining
          if keyBits.size > n then
            DictExt.pushDictRoot dictCell?
            DictExt.pushBool false
          else
            DictExt.prechargeRootLoad dictCell?
            match DictExt.pfxLookupDeleteWithCells (resolve := (← VM.cellResolver)) dictCell? keyBits n with
            | .error (e, loaded0) =>
                -- the nodes loaded before the error are charged, then the error is raised (C++ order)
                DictExt.registerLoaded (DictExt.loadedWithoutRoot dictCell? loaded0)
                throw e
            | .ok (oldVal?, newRoot?, created, loaded0) =>
                let loaded := DictExt.loadedWithoutRoot dictCell? loaded0
                DictExt.registerLoaded loaded
                VM.chargeDictDeleteCreates newRoot? created (pfxDictKeyPath · keyBits n)
                let ok := oldVal?.isSome
                -- Update root only if deletion succeeded.
                let outRoot? := if ok then newRoot? else dictCell?
                DictExt.pushDictRoot outRoot?
                DictExt.pushBool ok

      | .pfxGet kind =>
          VM.checkUnderflow 3
          let n ← VM.popNatUpTo 1023
          let dictCell? ← VM.popMaybeCell
          let cs0 ← VM.popSlice
          DictExt.prechargeRootLoad dictCell?
          let keyBits : BitString := cs0.readBits cs0.bitsRemaining
          match DictExt.pfxLookupPrefixWithCells (resolve := (← VM.cellResolver)) dictCell? keyBits keyBits.size n with
          | .error (e, loaded0) =>
              -- the nodes loaded before the error are charged, then the error is raised (C++ order)
              let loaded :=
                match dictCell? with
                | none => loaded0
                | some root => loaded0.filter (fun c => c != root)
              DictExt.registerLoaded loaded
              throw e
          | .ok (none, _pos, loaded) =>
              -- Not found / cannot parse.
              let loaded :=
                match dictCell? with
                | none => loaded
                | some root => loaded.filter (fun c => c != root)
              DictExt.registerLoaded loaded
              match kind with
              | .get | .getExec =>
                  throw .cellUnd
              | .getQ =>
                  VM.push (.slice cs0)
                  DictExt.pushBool false
              | .getJmp =>
                  VM.push (.slice cs0)
          | .ok (some valueSlice, pfxLen, loaded0) =>
              let loaded :=
                match dictCell? with
                | none => loaded0
                | some root => loaded0.filter (fun c => c != root)
              DictExt.registerLoaded loaded
              let (pfxSlice, cs1) ←
                match DictExt.slicePrefix cs0 pfxLen 0 with
                | .ok x => pure x
                | .error e => throw e
              VM.push (.slice pfxSlice)
              match kind with
              | .getQ | .get =>
                  VM.push (.slice valueSlice)
              | .getJmp | .getExec =>
                  pure ()
              VM.push (.slice cs1)
              match kind with
              | .getQ =>
                  DictExt.pushBool true
              | .get =>
                  pure ()
              | .getJmp | .getExec =>
                  let cont : Continuation := .ordinary valueSlice (.quit 0) OrdCregs.empty OrdCdata.empty
                  modify fun st =>
                    match kind with
                    | .getExec => st.callTo cont
                    | _ => st.jumpTo cont

      | .pfxSwitch dictCell keyLen =>
          let cs0 ← VM.popSlice
          -- Precharge root load; keep it out of `loaded` to avoid double-charging.
          VM.registerCellLoad dictCell
          let keyBits : BitString := cs0.readBits cs0.bitsRemaining
          match DictExt.pfxLookupPrefixWithCells (resolve := (← VM.cellResolver)) (some dictCell) keyBits keyBits.size keyLen with
          | .error (e, loaded0) =>
              DictExt.registerLoaded (DictExt.loadedWithoutRoot (some dictCell) loaded0)
              throw e
          | .ok (none, _pos, loaded0) =>
              let loaded := DictExt.loadedWithoutRoot (some dictCell) loaded0
              DictExt.registerLoaded loaded
              VM.push (.slice cs0)
          | .ok (some valueSlice, pfxLen, loaded0) =>
              let loaded := DictExt.loadedWithoutRoot (some dictCell) loaded0
              DictExt.registerLoaded loaded
              let (pfxSlice, cs1) ←
                match DictExt.slicePrefix cs0 pfxLen 0 with
                | .ok x => pure x
                | .error e => throw e
              VM.push (.slice pfxSlice)
              VM.push (.slice cs1)
              let cont : Continuation := .ordinary valueSlice (.quit 0) OrdCregs.empty OrdCdata.empty
              modify fun st => st.jumpTo cont
  | _ => next

end TvmLean
