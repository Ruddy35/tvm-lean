import Tests.Tx.Replay

/-!
`tvm-lean-replay`: transactions of the TON mainnet through the model of whole transactions.

`tvm-lean-replay --data DIR [--check] [--shard i/n] [--limit k] [--filter s] FILE...` reads the cases that
`tools/replay/cpp.py` writes (one JSON object per line: the inputs of `emulate` or `emulateTickTock`; `config`, `libs` and
`prev_blocks` are hashes of cells in `DIR/cells/<hash>.boc`), runs the model and prints one JSON object per case:
`id`, `model` (`ok`, `not accepted`, `failed`, `unsupported`), `why`, the hashes `tx` and `new` of the transaction and the new
account, `boc` (the transaction, where it is not the one of the chain), `ms` (the run) and `ms_hash` (the hashes of the two
results). `tools/replay/report.py` compares them with the chain and with C++. With `--check` it prints only the cases whose
hashes are not those of the case (`tx_hash`, `new_hash`: the chain's) and a summary, and fails if there are any:

    tvm-lean-replay --check --data fixtures/replay fixtures/replay/cases.jsonl
-/

open TvmLean TvmLean.Tx Tests.Tx Tests.Tx.Replay

namespace Apps.Replay

def millis (a b : Nat) : Lean.Json := Lean.toJson ((b - a) / 1000000)

end Apps.Replay

open Apps.Replay

def main (args : List String) : IO UInt32 := do
  let rec opt : List String → (String × Nat × Nat × Nat × String × List String) → (String × Nat × Nat × Nat × String × List String)
    | "--data" :: d :: rest, (_, r) => opt rest (d, r)
    | "--shard" :: s :: rest, (d, _, _, l, f, fs) =>
        match s.splitOn "/" with
        | [i, n] => opt rest (d, i.toNat!, n.toNat!, l, f, fs)
        | _ => opt rest (d, 0, 1, l, f, fs)
    | "--limit" :: k :: rest, (d, i, n, _, f, fs) => opt rest (d, i, n, k.toNat!, f, fs)
    | "--filter" :: f :: rest, (d, i, n, l, _, fs) => opt rest (d, i, n, l, f, fs)
    | x :: rest, (d, i, n, l, f, fs) => opt rest (d, i, n, l, f, fs ++ [x])
    | [], acc => acc
  let check := args.contains "--check"
  let (data, shard, shards, limit, filter, files) := opt (args.filter (· != "--check")) (".", 0, 1, 0, "", [])
  let stdout ← IO.getStdout
  let mut cells : Std.HashMap String Cell := {}
  let mut count := 0
  let mut index := 0
  let mut failures := 0
  for file in files do
    let h ← IO.FS.Handle.mk file .read
    repeat
      let line ← h.getLine
      if line.isEmpty then break
      index := index + 1
      if (index - 1) % shards != shard then continue
      if limit != 0 && count ≥ limit then break
      let t0 ← IO.monoNanosNow
      let c ← Case.ofJson (← IO.ofExcept (Lean.Json.parse line))
      if !filter.isEmpty && (c.id.splitOn filter).length < 2 then continue
      count := count + 1
      let mut loaded : Std.HashMap String Cell := {}
      for name in c.config :: (c.libs.toList ++ c.prevBlocks.toList) do
        match cells[name]? with
        | some x => loaded := loaded.insert name x
        | none =>
            let x ← readCell name (← IO.FS.readBinFile s!"{data}/cells/{name}.boc")
            if cells.size > 60 then cells := {}
            cells := cells.insert name x
            loaded := loaded.insert name x
      let config := loaded[c.config]!
      let libs := c.libs.bind (loaded[·]?)
      let prevBlocks ← match c.prevBlocks.bind (loaded[·]?) with
        | none => pure Value.null
        | some x => match stackEntry 64 x with
          | some v => pure v
          | none => throw (IO.userError s!"{c.id}: the previous blocks")
      let t1 ← IO.monoNanosNow
      let out ← IO.lazyPure fun _ => c.run config libs prevBlocks
      let t2 ← IO.monoNanosNow
      let base := [("id", Lean.toJson c.id), ("ms", millis t1 t2), ("ms_read", millis t0 t1)]
      let res ← match out with
        | .ok tx acc => do
            let ht ← IO.lazyPure fun _ => hexBytes tx.hashBytes
            let ha ← IO.lazyPure fun _ => hexBytes acc.hashBytes
            let t3 ← IO.monoNanosNow
            pure ([("model", Lean.toJson "ok"), ("tx", Lean.toJson ht), ("new", Lean.toJson ha), ("ms_hash", millis t2 t3)] ++
              (if ht == c.txHash then [] else [("boc", Lean.toJson (cellB64 tx))]))
        | .externalNotAccepted e => pure [("model", Lean.toJson "not accepted"), ("why", Lean.toJson s!"exit code {e}")]
        | .failed e => pure [("model", Lean.toJson "failed"), ("why", Lean.toJson e)]
        | .unsupported e => pure [("model", Lean.toJson "unsupported"), ("why", Lean.toJson e)]
      let j := Lean.Json.mkObj (base ++ res)
      let hash (k : String) : Option String := (j.getObjValAs? String k).toOption
      let same := hash "tx" == some c.txHash && hash "new" == some c.newHash
      if !same then failures := failures + 1
      if !check || !same then
        stdout.putStrLn j.compress
        stdout.flush
  if check then
    IO.println s!"replay: cases={count} failures={failures}"
    return if failures = 0 && count > 0 then 0 else 1
  return 0
