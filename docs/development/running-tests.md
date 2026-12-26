# Running Tests

## Fast local gates

```sh
lake build
lake build TvmLeanModel TvmLeanSemantics TvmLeanValidation TvmLeanTests
lake exe tvm-lean-tests
lake exe tvm-lean-diff-test -- --dir diff-test/fixtures/ci --strict-exit
lake exe tvm-lean-coverage -- --format json --out build/coverage.json
```

## Instruction-focused loop

```sh
lake build TvmLeanSemantics
lake exe tvm-lean-tests -- --filter <InstrId>
lake exe tvm-lean-diff-test -- --dir diff-test/fixtures/ci --strict-exit
lake exe tvm-lean-progress -- --filter <InstrId>
```

## Slower periodic validation

Oracle parity:

```sh
lake exe tvm-lean-tests -- --oracle-only
tools/run_oracle_validate.sh
```

Fuzz sweeps:

```sh
lake exe tvm-lean-tests -- --fuzz-only
```

Programs joined from the oracle cases of all suites, and whole transactions with changed cells (the account, the message,
the code and the action lists in it, parameters of the configuration), each run by the model and by C++. `--splice-tx`:
such programs as the contracts of random transactions; `--wide`: random action lists, messages, accounts and configurations;
`--reversion`: the cases, or transactions of the mainnet (`--base`), under another global version. `TVMLEAN_DUMP=DIR` keeps
the requests of the differences, to run C++ on them again (`python3 tools/txoracle/txoracle.py < DIR/<case>.json`):

```sh
TVMLEAN_GLOBAL_VERSION=16 lake exe tvm-lean-tests -- --splice 100000/1          # count/seed
lake exe tvm-lean-tests -- --splice-tx 20000/1        # versions at random
TVMLEAN_GLOBAL_VERSION=16 lake exe tvm-lean-tests -- --shape 1000/1    # every DICT* instruction, dictionaries built for another n or damaged
TVMLEAN_GLOBAL_VERSION=16 lake exe tvm-lean-tests -- --digits 1000/1   # integers at the borders of C++'s 52-bit digits
lake exe tvm-lean-tx-test -- --wide 20000 --seed 1
lake exe tvm-lean-tx-test -- --reversion 20000 --seed 1 --base fixtures/replay fixtures/replay/cases.jsonl
lake exe tvm-lean-tx-test -- --mutate 20000 --seed 1 --versions 16
lake exe tvm-lean-tx-test -- --mutate 20000 --seed 1 --base fixtures/replay fixtures/replay/cases.jsonl
```

Extended diff tests:

```sh
lake exe tvm-lean-diff-test -- --dir diff-test/fixtures/curated --strict-exit
```

Coverage review:

```sh
lake exe tvm-lean-coverage -- --format md --out build/coverage.md
```
