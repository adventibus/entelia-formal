#!/bin/bash
# Semantic audit of the naming refactor: dump every Entelia constant before and after, map the
# names, compare. Usage, from anywhere in the repository:
#   reports/naming/audit/audit.sh [BEFORE_COMMIT]          (default: dc9a291, the approved proposal)
#   BEFORE_DUMP=/path/before.txt reports/naming/audit/audit.sh   (reuse a before dump)
# The before dump needs a build of BEFORE_COMMIT, made in a temporary git worktree.
set -euo pipefail
export PATH=$HOME/.elan/bin:$PATH
ROOT=$(git rev-parse --show-toplevel)
HERE=$ROOT/reports/naming/audit
OUT=${OUT:-$(mktemp -d)}; mkdir -p "$OUT"
BEFORE=${1:-dc9a291}
echo "work directory: $OUT"
if [ -z "${BEFORE_DUMP:-}" ]; then
  WT=$OUT/before-tree
  git -C "$ROOT" worktree add --detach "$WT" "$BEFORE" >/dev/null
  trap 'git -C "$ROOT" worktree remove --force "$WT"' EXIT
  (cd "$WT/lean" && lake build >/dev/null && lake env lean --run "$HERE/Dump.lean" "$OUT/before.txt")
  BEFORE_DUMP=$OUT/before.txt
fi
(cd "$ROOT/lean" && lake build >/dev/null && lake env lean --run "$HERE/Dump.lean" "$OUT/after.txt")
python3 "$HERE/compare.py" "$HERE/name-map.json" "$BEFORE_DUMP" "$OUT/after.txt" "$HERE/module-map.json" "$HERE/removed.json"
