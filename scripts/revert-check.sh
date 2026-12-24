#!/usr/bin/env bash
# Does a branch about to be merged take back work of others that its own base already has?
#   revert-check.sh BRANCH [INTO=HEAD] [MERGES=8]
# A delivery made from the tree of an older base, committed on a newer one, reverts what came in between; git merges
# that without a conflict. For the last merges before the base: how many of the lines each brought in BRANCH removes
# again. A few are ordinary editing, and a branch may rewrite its own subject; many lines of another subject are a revert.
set -euo pipefail
b=${1:?branch}; into=${2:-HEAD}; k=${3:-8}; t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
base=$(git merge-base "$into" "$b"); echo "$b: base $(git log -1 --format='%h %s' "$base")"
lines() { grep -E "^$1[^$1]" | cut -c2- | grep -v '^[[:space:]]*$' | sort -u || true; }
git diff "$base" "$b" | lines - > "$t/removed"
for m in $(git log --merges --first-parent -"$k" --format=%h "$base"); do
  git diff "$m^1" "$m" | lines '\+' > "$t/added"
  n=$(comm -12 "$t/removed" "$t/added" | wc -l)
  [ "$n" -eq 0 ] || echo "  takes back $n of $(wc -l < "$t/added") lines of $(git log -1 --format='%h %s' "$m")"
done
