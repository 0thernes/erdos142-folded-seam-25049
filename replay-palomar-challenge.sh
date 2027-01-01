#!/usr/bin/env bash
# Replay the v1.1.1 Palomar Challenge checks.
# Needs Lean 4.35.0 with Lake on PATH (toolchain pinned in lean-toolchain) and bubblewrap.
# If bubblewrap cannot create /run/user because the host /run is read-only, set
# COMPARATOR_BWRAP_TMPFS_RUN=1 to run comparator through a shim that inserts
# '--tmpfs /run' right after comparator's leading '--ro-bind / /'. The sandbox is
# otherwise comparator's own.
set -uo pipefail
cd "$(dirname "$0")"
fail=0
echo "# replay-palomar-challenge.sh  $(date -u '+%Y-%m-%dT%H:%M:%SZ')"
lean --version

echo "## lake build"
if lake build > /tmp/pc-build.log 2>&1; then echo "lake build: OK"; else echo "lake build: FAILED"; cat /tmp/pc-build.log; exit 1; fi

echo "## Challenge import closure: lean --deps comparator/Challenge.lean (must be Lean core only)"
lake env lean --deps comparator/Challenge.lean
if lake env lean --deps comparator/Challenge.lean | grep -v "/lib/lean/Init" | grep -q .; then
  echo "import closure: FAILED, non-core import found"; fail=1
else echo "import closure: Lean core (Init) only"; fi
if grep -qE '^[[:space:]]*(public[[:space:]]+)?import' comparator/Challenge.lean; then echo "Challenge has an import line"; fail=1; else echo "Challenge.lean has no import line"; fi

echo "## copied definitions: Challenge, ChallengeNegative and the PalomarCopy block of PalomarBridge must be identical"
if python3 - <<'EOF'
def block(p):
    t = open(p).read()
    a = t.index('/-! Copied definitions.')
    b = t.index('end FoldChart\n', a) + len('end FoldChart\n')
    return t[a:b]
c = block('comparator/Challenge.lean')
ok = c == block('comparator/ChallengeNegative.lean') and c == block('comparator/PalomarBridge.lean')
print('copied definition blocks identical' if ok else 'copied definition blocks DIFFER')
raise SystemExit(0 if ok else 1)
EOF
then :; else fail=1; fi

echo "## definitional bridge: lake env lean comparator/PalomarBridge.lean"
lake env lean comparator/PalomarBridge.lean > /tmp/pc-bridge.log 2>&1; rc=$?
grep -E "depends on axioms|does not depend on any axioms|error" /tmp/pc-bridge.log
if [ $rc -ne 0 ]; then echo "bridge: FAILED (exit $rc)"; fail=1; else echo "bridge: accepted"; fi
if grep -F "sorryAx" /tmp/pc-bridge.log >/dev/null; then echo "bridge: sorryAx present"; fail=1; fi

if [ "${COMPARATOR_BWRAP_TMPFS_RUN:-0}" = 1 ]; then
  shim=$(mktemp -d)
  cat > "$shim/bwrap" <<'EOF'
#!/bin/bash
if [ "$1" = "--ro-bind" ] && [ "$2" = "/" ] && [ "$3" = "/" ]; then
  exec /usr/bin/bwrap --ro-bind / / --tmpfs /run "${@:4}"
else
  exec /usr/bin/bwrap "$@"
fi
EOF
  chmod +x "$shim/bwrap"
  export PATH="$shim:$PATH"
  echo "## comparator sandbox: bwrap shim with tmpfs /run enabled"
fi

echo "## comparator, Palomar config: lake comparator --config comparator.json"
echo "# config:"; cat comparator.json
lake comparator --config comparator.json > /tmp/pc-cmp.log 2>&1; rc=$?
tail -4 /tmp/pc-cmp.log
if [ $rc -eq 0 ] && grep -F "Your solution is okay!" /tmp/pc-cmp.log >/dev/null && ! grep -F "Sandbox disabled" /tmp/pc-cmp.log >/dev/null; then
  echo "comparator: accepted (exit 0), sandboxed"
else echo "comparator: NOT accepted as expected (exit $rc)"; fail=1; fi

echo "## negative control: lake comparator --config comparator-negative.json (must reject 'eventual')"
echo "# config:"; cat comparator-negative.json
lake comparator --config comparator-negative.json > /tmp/pc-neg.log 2>&1; rc=$?
tail -3 /tmp/pc-neg.log
if [ $rc -ne 0 ] && grep -F "theorem statement do not match: 'eventual'" /tmp/pc-neg.log >/dev/null; then
  echo "negative control: rejected with a statement mismatch on eventual, as expected"
else echo "negative control: NOT rejected as expected (exit $rc)"; fail=1; fi

echo "## v1.1.0 statement-matching replay: replay-family-j.sh"
if bash replay-family-j.sh > /tmp/pc-fj.log 2>&1; then tail -1 /tmp/pc-fj.log; else echo "replay-family-j.sh: FAILED"; cat /tmp/pc-fj.log; fail=1; fi

if [ $fail -eq 0 ]; then echo "RESULT: PASS"; else echo "RESULT: FAIL"; fi
exit $fail
