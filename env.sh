# Isolated work copy created by replay-lean.sh. MESH_DIST is required.
set -eu
umask 077
ROOT="$PWD"
export ROOT
export DIST="${MESH_DIST:-$ROOT/lean-4.35.0-linux}"
export PATH="$DIST/bin:/usr/bin:/bin"
export LD_LIBRARY_PATH="$DIST/lib/lean:$DIST/lib"
export LEAN_PATH="$ROOT/out:$DIST/lib/lean"
export TMPDIR="$ROOT/tmp" HOME="$ROOT/home" XDG_CACHE_HOME="$ROOT/home/cache" LEAN_NUM_THREADS=1
unset LEAN_SRC_PATH LEAN_SYSROOT ELAN_HOME LEAN_ABORT_ON_PANIC || true
