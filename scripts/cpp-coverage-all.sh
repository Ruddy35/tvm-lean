#!/usr/bin/env bash
# What of the C++ of the VM and of a transaction no input of ours takes (docs/audit/coverage-cpp.md): every kind of comparison run
# against one coverage build of the reference (scripts/build-cpp-coverage.sh, targets fift and emulator), all into the same counters,
# then the report by tools/coverage/functions.py. tvm-lean-tests and tvm-lean-tx-test must be built.
#   WS, TON_SRC, BUILD, TON_FIFT_LIB as in build-cpp-coverage.sh and verify-all.sh
#   OUT       directory of the logs and the report                          [default: ./cpp-coverage-all]
#   PAR       processes at once                                             [default: nproc / 2]
#   VERSIONS  global versions of the oracle and the transactions            [default: 0 .. 16]
#   N         cases of each random generator, per seed                      [default: 6000]
#   FUZZ      1: also the fuzz category of the suites, version 16           [default: 1]
#   RESET     0: add to the counters that are there                         [default: 1]
#   REPLAY    DIR with DIR/cases/*.jsonl of tools/replay: transactions of the network, changed and under other versions   [optional]
# A process the C++ aborts leaves no counters: what only such an input takes is not in the report. 4 cores: three hours by estimate (it was run in parts).
set -u
WS=${WS:-$HOME/ws}; TON_SRC=${TON_SRC:-$WS/ton-src}; BUILD=${BUILD:-$WS/ton-build-cov}; : "${TON_FIFT_LIB:?}"
OUT=${OUT:-./cpp-coverage-all}; PAR=${PAR:-$(($(nproc) / 2))}; N=${N:-6000}
VERSIONS=${VERSIONS:-$(seq -s ' ' 0 16)}; mkdir -p "$OUT"; SUM="$OUT/run.txt"; : > "$SUM"
export TON_FIFT_LIB TON_FIFT_BIN=$BUILD/crypto/fift TVMLEAN_EMULATOR_LIB=$BUILD/emulator/libemulator.so TVMLEAN_COVERAGE=1 LEAN_NUM_THREADS=1
T=.lake/build/bin/tvm-lean-tests; X=.lake/build/bin/tvm-lean-tx-test
[ "${RESET:-1}" = 0 ] || find "$BUILD" -name '*.gcda' -delete
job() { # NAME VERSION CMD...
  while [ "$(jobs -rp | wc -l)" -ge "$PAR" ]; do wait -n; done
  local n=$1 v=$2; shift 2
  (TVMLEAN_GLOBAL_VERSION=$v "$@" > "$OUT/$n.log" 2>&1; rc=$?
   echo "$n: $(grep -E '^(tx|spliced|suites=)' "$OUT/$n.log" | paste -sd ';' -) exit=$rc" >> "$SUM") &
}
for v in $VERSIONS; do
  job "tx-v$v" "$v" $X --versions "$v"
  for k in 0 1 2 3; do job "oracle-v$v.$k" "$v" $T --oracle-only --no-progress --jobs 1 --shard $k/4; done
  job "shape-v$v" "$v" $T --shape 200/"${v}1"
  job "digits-v$v" "$v" $T --digits 50/"${v}1"
  job "splice-v$v" "$v" $T --splice "$N/${v}1"
done
for s in 1000 2000 3000 4000; do
  job "fuzz-tx-$s" 16 $X --fuzz "$N" --seed $s
  job "wide-$s" 16 $X --wide "$N" --seed $s
  job "mutate-$s" 16 $X --mutate "$N" --seed $s
  job "splice-tx-$s" 16 $T --splice-tx "$N/$s"
done
if [ -n "${REPLAY:-}" ]; then
  for f in "$REPLAY"/cases/*.jsonl; do
    n=$(basename "$f" .jsonl)
    job "mutate-$n" 16 $X --mutate 1000 --seed 5000 --base "$REPLAY" "$f"
    job "reversion-$n" 16 $X --reversion 1000 --seed 6000 --base "$REPLAY" "$f"
  done
fi
[ "${FUZZ:-1}" = 0 ] || for k in $(seq 0 15); do job "fuzz-v16.$k" 16 $T --fuzz-only --no-progress --jobs 1 --shard "$k/16"; done
wait
grep -v 'exit=0$' "$SUM"
X=(); for p in 'db/' 'boc[^/]*' 'large-boc-serializer[^/]*' 'cells/Merkle[^/]*' 'cells/ExtCell[^/]*' 'cells/PrunnedCell[^/]*' \
    'cells/UsageCell[^/]*' 'cells/CellUsageTree[^/]*' 'cells/CellString[^/]*' 'memo[^/]*' 'atom[^/]*' 'utils[.]cpp'; do
  X+=(--exclude "$TON_SRC/crypto/vm/$p"); done
G=$WS/tools/venv/bin/gcovr; [ -x "$G" ] || G=gcovr
(cd "$BUILD" && "$G" -r "$TON_SRC" --object-directory "$BUILD" "$BUILD/crypto/CMakeFiles" "$BUILD/emulator/CMakeFiles" \
  --gcov-ignore-errors=no_working_dir_found --filter "$TON_SRC/crypto/vm/" "${X[@]}" --filter "$TON_SRC/crypto/common/(refint|bigint).*" \
  --filter "$TON_SRC/crypto/block/(transaction|mc-config|block-parse|block|account-storage-stat)[.]cpp" --filter "$TON_SRC/emulator/.*[.]cpp" \
  --exclude-unreachable-branches --exclude-throw-branches --gcov-ignore-parse-errors=negative_hits.warn_once_per_file \
  --merge-mode-functions=separate --json coverage.json -j "$PAR") && mv "$BUILD/coverage.json" "$OUT/"
D=$(dirname "$0")/../tools/coverage
python3 "$D/functions.py" "$OUT/coverage.json" "$TON_SRC" --reasons "$D/reasons.tsv" --counts > "$OUT/points.txt"
python3 "$D/functions.py" "$OUT/coverage.json" "$TON_SRC" --reasons "$D/reasons.tsv" --counts --open > "$OUT/open.txt"
grep '^|\|^points\|^unused' "$OUT/points.txt"
