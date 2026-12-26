#!/bin/sh
# compile.sh [NAME.tolk ...]: every contract here (or those given) by the reference Tolk (v2026.08, 1.4)
# into NAME.boc (base64), assembled by the reference Fift.
#   TOLK, TOLK_STDLIB: the compiler and its crypto/smartcont/tolk-stdlib; FIFT, FIFTPATH: fift and its lib
set -eu
cd "$(dirname "$0")"
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
[ $# -gt 0 ] || set -- *.tolk
for f in "$@"; do
  n=$(basename "$f" .tolk)
  "$TOLK" -o "$t/$n.fif" "$f"
  (cd "$t" && printf '%s\n' "\"$t/$n.fif\" include 2 boc+>B \"$n.bin\" B>file" > run.fif && "$FIFT" -I "$FIFTPATH" -s run.fif > /dev/null)
  base64 -w 0 "$t/$n.bin" > "$n.boc"; echo >> "$n.boc"
  [ -z "${KEEP_FIF:-}" ] || cp "$t/$n.fif" "$KEEP_FIF/"
  echo "$n: $(wc -c < "$t/$n.bin") bytes"
done
