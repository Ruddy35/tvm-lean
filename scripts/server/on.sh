#!/usr/bin/env bash
# Work of one worktree on one server: the sources are edited here, built and run there.
#   on.sh HOST CMD...            copy this worktree's sources to HOST and run CMD in its copy (foreground)
#   on.sh -d NAME HOST CMD...    the same, detached: survives a lost connection; NAME names the log
#   on.sh -s NAME HOST           state of a detached run: running or its exit status, and the end of its log
#   on.sh -k NAME HOST           kill a detached run
# Run from the root of a git worktree; its copy on HOST is ~/ws/wt/<name of the worktree>, with a build
# cache of its own, cloned the first time from ~/ws/tvm-lean/.lake (scripts/server/provision-spot.sh).
# HOST is an ssh alias. Files made there (logs, generated modules) stay there: fetch them with ssh or scp.
set -euo pipefail
mode=run; name=
case "${1:-}" in -d|-s|-k) mode=$1; name=${2:?name}; shift 2;; esac
host=${1:?host}; shift
root=$(git rev-parse --show-toplevel); w=$(basename "$root"); dir="ws/wt/$w"; log="ws/runs/$w.$name"
case $mode in
  -s) ssh "$host" "if [ -f ~/$log.rc ]; then echo \"exit \$(cat ~/$log.rc)\"; elif kill -0 \$(cat ~/$log.pid 2>/dev/null) 2>/dev/null; then echo running; else echo 'not running, no exit status'; fi; tail -n ${LINES_MAX:-15} ~/$log.log"; exit;;
  -k) ssh "$host" "kill -9 -- -\$(cat ~/$log.pid)"; exit;;
esac
ssh "$host" "mkdir -p ~/$dir ~/ws/runs; [ -d ~/$dir/.lake ] || cp -a ~/ws/tvm-lean/.lake ~/$dir/.lake"
rsync -a --delete --exclude=/.lake --exclude=/.git "$root/" "$host:$dir/"
if [ "$mode" = run ]; then
  ssh "$host" "cd ~/$dir && . ~/ws/env.sh && $*"
else
  q=$(printf '%q' ". ~/ws/env.sh; cd ~/$dir; ($*) > ~/$log.log 2>&1; echo \$? > ~/$log.rc")
  ssh "$host" "rm -f ~/$log.rc; setsid nohup bash -c $q > /dev/null 2>&1 < /dev/null & echo \$! > ~/$log.pid; echo started $w.$name"
fi
