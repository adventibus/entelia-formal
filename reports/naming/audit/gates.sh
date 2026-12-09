#!/bin/bash
# The four Lean gates of CLAUDE.md. Exits non-zero if any fails. Each command's exit status is
# checked on its own, separately from any filtering of its output: a failed command never passes.
# Build artifacts of modules whose source is gone are removed first: stale .olean files of moved
# modules make leanchecker fail.
export PATH=$HOME/.elan/bin:$PATH
cd "$(git rev-parse --show-toplevel)/lean" || exit 1
fail=0
log=$(mktemp -d)
find .lake/build/lib/lean/Entelia .lake/build/ir/Entelia -type f 2>/dev/null | while read -r f; do
  b=$(echo "$f" | sed -E 's#^\.lake/build/(lib/lean|ir)/##; s#\..*$##'); [ -f "$b.lean" ] || rm -f "$f"; done

# 1. Build: exit status 0.
lake build >"$log/build" 2>&1; c=$?
tail -1 "$log/build"
echo "build exit=$c"; [ $c -eq 0 ] || { tail -20 "$log/build"; fail=1; }

# 2. Axioms: Checks.lean elaborates (exit status 0), prints at least one axiom report, and every
#    report names only propext and Quot.sound.
lake env lean Checks.lean >"$log/checks.raw" 2>&1; c=$?
# Lean wraps a long report over several lines: join each report's continuation lines first.
awk '{ if (buf != "") sub(/^ +/, ""); buf = (buf == "") ? $0 : buf " " $0
       if (buf ~ /depends on axioms: \[/ && buf !~ /\]/) next
       print buf; buf = "" } END { if (buf != "") print buf }' "$log/checks.raw" >"$log/checks"
echo "Checks.lean exit=$c"; [ $c -eq 0 ] || { grep -m5 error "$log/checks"; fail=1; }
reports=$(grep -cE "depends on axioms|does not depend on any axioms" "$log/checks")
bad=$(grep -E "axioms|error" "$log/checks" | grep -vE "depends on axioms: \[(propext|Quot.sound)(, (propext|Quot.sound))?\]|does not depend on any axioms")
echo "axiom reports: $reports; other than propext/Quot.sound: ${bad:-none}"
[ "$reports" -gt 0 ] && [ -z "$bad" ] || fail=1

# 3. No gaps.
gaps=$(grep -rnwE 'sorry|admit' Entelia Checks.lean; grep -rnE '^\s*axiom\s' Entelia)
echo "gaps: ${gaps:-none}"; [ -z "$gaps" ] || fail=1

# 4. Kernel checker: exit status 0. It needs much memory; cap it where systemd-run is available.
if command -v systemd-run >/dev/null; then
  systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 lake env leanchecker Entelia >"$log/checker" 2>&1; c=$?
else lake env leanchecker Entelia >"$log/checker" 2>&1; c=$?; fi
echo "leanchecker exit=$c"; [ $c -eq 0 ] || { tail -3 "$log/checker"; fail=1; }

[ $fail -eq 0 ] && echo "GATES PASS" || { echo "GATES FAIL"; exit 1; }
