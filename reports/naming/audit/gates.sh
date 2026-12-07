#!/bin/bash
# The four Lean gates of CLAUDE.md. Exits non-zero if any fails. Build artifacts of modules whose
# source is gone are removed first: stale .olean files of moved modules make leanchecker fail.
export PATH=$HOME/.elan/bin:$PATH
cd "$(git rev-parse --show-toplevel)/lean"
fail=0
find .lake/build/lib/lean/Entelia .lake/build/ir/Entelia -type f 2>/dev/null | while read -r f; do
  b=$(echo "$f" | sed -E 's#^\.lake/build/(lib/lean|ir)/##; s#\..*$##'); [ -f "$b.lean" ] || rm -f "$f"; done
out=$(lake build 2>&1 | tail -1); echo "$out"; [[ "$out" == *"Build completed successfully"* ]] || fail=1
ax=$(lake env lean Checks.lean 2>&1 | grep -E "axioms|error" | grep -vE "depends on axioms: \[(propext|Quot.sound)(, (propext|Quot.sound))?\]|does not depend on any axioms")
echo "axioms other than propext/Quot.sound: ${ax:-none}"; [ -z "$ax" ] || fail=1
gaps=$(grep -rnwE 'sorry|admit' Entelia Checks.lean; grep -rnE '^\s*axiom\s' Entelia)
echo "gaps: ${gaps:-none}"; [ -z "$gaps" ] || fail=1
log=$(mktemp)
# leanchecker needs much memory; cap it where systemd-run is available
if command -v systemd-run >/dev/null; then
  systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 lake env leanchecker Entelia >"$log" 2>&1; c=$?
else lake env leanchecker Entelia >"$log" 2>&1; c=$?; fi
echo "leanchecker exit=$c"; [ $c -eq 0 ] || { tail -3 "$log"; fail=1; }
[ $fail -eq 0 ] && echo "GATES PASS" || { echo "GATES FAIL"; exit 1; }
