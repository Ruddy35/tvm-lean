#!/usr/bin/env bash
# Set up a fresh server for the checks in minutes, no root needed: Lean (elan), the repository at a
# commit, and the C++ reference as the official binaries of TON v2026.08, built from exactly the
# reference commit 3d478cb (nothing of C++ is compiled here: scripts/server/build-cpp-reference.sh does
# that). Run again, it only does what is missing.
#   usage: provision-spot.sh <commit>      needs curl, git, tar      WS [default: ~/ws]
# Result: $WS/tvm-lean, $WS/ton-bin/{fift,lib}, $WS/ton-build/emulator/libemulator.so (the layout of
# scripts/server/verify-split.sh), $WS/env.sh (to source before a check).
set -euo pipefail
C=${1:?commit}; WS=${WS:-$HOME/ws}; TAG=v2026.08; REF=3d478cbde854be03a18ab2a59f8fc3c565cf7d14
mkdir -p "$WS/runs" "$WS/q" "$WS/ton-bin" "$WS/ton-build/emulator" "$WS/dl"
if [ ! -x "$HOME/.elan/bin/lake" ]; then
  curl -sSfL https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz | tar -xz -C "$WS/dl"
  "$WS/dl/elan-init" -y --default-toolchain none --no-modify-path > /dev/null
fi
export PATH=$HOME/.elan/bin:$PATH
[ -d "$WS/tvm-lean/.git" ] || git clone -q https://github.com/Ruddy35/tvm-lean "$WS/tvm-lean"
cd "$WS/tvm-lean"; git cat-file -e "$C^{commit}" 2>/dev/null || git fetch -q origin; git checkout -q -f "$C"
elan toolchain install "$(cat lean-toolchain)" > /dev/null 2>&1 || true
if [ ! -x "$WS/ton-bin/fift" ]; then
  # the release's fift is an AppImage: extracted, it needs no FUSE and starts at once
  curl -sSfL "https://github.com/ton-blockchain/ton/releases/download/$TAG/fift-linux-x86_64" -o "$WS/dl/fift.AppImage"
  chmod +x "$WS/dl/fift.AppImage"; (cd "$WS/dl" && ./fift.AppImage --appimage-extract > /dev/null)
  cp "$WS/dl/squashfs-root/usr/bin/fift" "$WS/ton-bin/fift"
fi
[ -f "$WS/ton-build/emulator/libemulator.so" ] || curl -sSfL -o "$WS/ton-build/emulator/libemulator.so" \
  "https://github.com/ton-blockchain/ton/releases/download/$TAG/libemulator-linux-x86_64.so"
if [ ! -d "$WS/ton-bin/lib" ]; then
  git init -q "$WS/dl/ton"; cd "$WS/dl/ton"
  git fetch -q --depth 1 --filter=blob:none https://github.com/ton-blockchain/ton "$REF"
  git checkout -q FETCH_HEAD -- crypto/fift/lib; cp -r crypto/fift/lib "$WS/ton-bin/lib"
fi
cat > "$WS/env.sh" <<X
export PATH=\$HOME/.elan/bin:\$PATH WS=$WS TON_FIFT_BIN=$WS/ton-bin/fift TON_FIFT_LIB=$WS/ton-bin/lib
export TVMLEAN_EMULATOR_LIB=$WS/ton-build/emulator/libemulator.so
X
"$WS/ton-bin/fift" -V | grep -q "$REF" || { echo "provision: fift is not built from $REF"; exit 1; }
[ "$(echo '2 3 + . cr' > "$WS/dl/t.fif"; "$WS/ton-bin/fift" -I "$WS/ton-bin/lib" -s "$WS/dl/t.fif" 2>/dev/null | tr -d ' \n')" = 5 ] \
  || { echo "provision: fift does not run"; exit 1; }
echo "provision: OK, $(git -C "$WS/tvm-lean" rev-parse --short HEAD), $(nproc) processors, $(free -g | awk 'NR==2{print $2}') GB"
