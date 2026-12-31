#!/usr/bin/env bash
# Execute only on a disposable working directory from a reviewed distribution.
set -euo pipefail
: "${MESH_DIST:?MESH_DIST must be the absolute path of the Lean 4.35.0 distribution}"
case "$MESH_DIST" in /*) ;; *) echo "Need absolute path" >&2; exit 1;; esac
export MESH_DIST
umask 077
cd "$(dirname "$0")"
src=$PWD
root=$(mktemp -d /tmp/fold-audit.XXXXXXXX)
echo "Replay in: $root"
cp "$src"/lean/*.lean "$src"/{endpoints.txt,named-config.json,negative-config.json} "$root/"
cd "$root"
source "$src/env.sh"
mkdir -p tmp home/cache out
lean --version |tee toolchain.log
grep -F 'version 4.35.0,' toolchain.log >/dev/null
mods='Cut HeightBins LeastColumn Transfer FoldAll FoldScale FoldAverage OddTransfer FoldScore FoldGrid FoldGate FoldSigned FoldMixed FoldShear FoldPrimitive CheckFold CheckOdd CheckInteger CheckPrimitive Envelope CheckRelease BinaryBound'
for m in $mods; do
    timeout 360 lean -j1 -o "out/$m.olean" "$m.lean" > "out/$m.log" 2>&1 || { cat "out/$m.log"; exit 1; }
    if grep -E 'sorryAx|error:|warning:' "out/$m.log"; then exit 1; fi
    echo "$m passed"
done
timeout 300 leanexport CheckRelease -- $(cat endpoints.txt) > bundle.ndjson
python3 -I -B "$src/audit-export.py" . 116 > export.log
head -2 export.log; tail -1 export.log
touch named-term.txt
timeout 300 nanoda_bin named-config.json > named.log 2>&1
cat named.log
grep -F 'declarations with no errors' named.log >/dev/null
rc=0
timeout 300 nanoda_bin negative-config.json > negative.log 2>&1 || rc=$?
test "$rc" = 1
grep -F 'unpermitted axiom "Classical.choice"' negative.log >/dev/null
echo 'Negative control rejected as expected'
timeout 360 leanchecker --from-export bundle.ndjson > from-export.log 2>&1
cat from-export.log
timeout 360 leanchecker --verbose $mods > modules.log 2>&1
echo 'Per-module replay passed'
date -u >fresh.log
timeout 1200 leanchecker --verbose --fresh CheckRelease >>fresh.log 2>&1
echo 'exit 0' >>fresh.log
date -u >>fresh.log
cat fresh.log

mkdir binary; cd binary
cp "$src/binary"/{endpoints.txt,named-config.json,negative-config.json} .
timeout 300 leanexport BinaryBound -- $(cat endpoints.txt) > bundle.ndjson
python3 -I -B "$src/audit-export.py" . 5 > export.log
head -2 export.log; tail -1 export.log
touch named-term.txt
timeout 300 nanoda_bin named-config.json > named.log 2>&1
cat named.log
grep -F 'declarations with no errors' named.log >/dev/null
rc=0
timeout 300 nanoda_bin negative-config.json > negative.log 2>&1 || rc=$?
test "$rc" = 1
grep -F 'unpermitted axiom "Classical.choice"' negative.log >/dev/null
echo 'Negative control rejected as expected'
timeout 360 leanchecker --from-export bundle.ndjson > from-export.log 2>&1
cat from-export.log
timeout 360 leanchecker --verbose BinaryBound > modules.log 2>&1
date -u >fresh.log
timeout 1200 leanchecker --verbose --fresh BinaryBound >>fresh.log 2>&1
echo 'exit 0' >>fresh.log
date -u >>fresh.log
cat fresh.log
