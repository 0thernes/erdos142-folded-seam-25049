#!/usr/bin/env bash
# Replay the v1.1.0 Family J proof and the statement-matching check.
# Needs Lean 4.35.0 with Lake on PATH (toolchain pinned in lean-toolchain).
set -uo pipefail
cd "$(dirname "$0")"
fail=0
echo "# replay-family-j.sh  $(date -u '+%Y-%m-%dT%H:%M:%SZ')"
lean --version

echo "## lake build"
if lake build > /tmp/fj-build.log 2>&1; then echo "lake build: OK"; else echo "lake build: FAILED"; cat /tmp/fj-build.log; exit 1; fi

echo "## statement match and axiom audit: lake env lean comparator/StatementMatch.lean"
lake env lean comparator/StatementMatch.lean > /tmp/fj-match.log 2>&1; rc=$?
cat /tmp/fj-match.log
if [ $rc -ne 0 ]; then echo "statement match: FAILED (exit $rc)"; fail=1; else echo "statement match: the three examples were accepted"; fi
for th in familyJ everyLength eventual; do
  line=$(grep -F "'$th' depends on axioms:" /tmp/fj-match.log || true)
  if [ -z "$line" ]; then
    if grep -F "'$th' does not depend on any axioms" /tmp/fj-match.log >/dev/null; then echo "$th: no axioms"; else echo "$th: axiom line missing"; fail=1; fi
    continue
  fi
  bad=$(echo "$line" | sed 's/.*\[//; s/\].*//' | tr ',' '\n' | sed 's/ //g' | grep -v -E '^(propext|Classical\.choice|Quot\.sound)$' || true)
  if [ -n "$bad" ]; then echo "$th: unexpected axiom(s): $bad"; fail=1; else echo "$th: axioms within {propext, Classical.choice, Quot.sound}"; fi
done
if grep -F "sorryAx" /tmp/fj-match.log >/dev/null; then echo "sorryAx present"; fail=1; fi

echo "## negative control: lake env lean comparator/StatementMatchNegative.lean (must fail with a type mismatch)"
lake env lean comparator/StatementMatchNegative.lean > /tmp/fj-neg.log 2>&1; rc=$?
if [ $rc -ne 0 ] && grep -F "Type mismatch" /tmp/fj-neg.log >/dev/null; then echo "negative control: rejected with a type mismatch, as expected"; else echo "negative control: NOT rejected as expected (exit $rc)"; cat /tmp/fj-neg.log; fail=1; fi

if [ $fail -eq 0 ]; then echo "RESULT: PASS"; else echo "RESULT: FAIL"; fi
exit $fail
