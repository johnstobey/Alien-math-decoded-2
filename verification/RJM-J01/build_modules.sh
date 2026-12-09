#!/bin/bash
# Build the RJM-J01 modules in dependency order with Lean 4.14.0 core (no Mathlib).
export PATH=/root/.elan/toolchains/leanprover--lean4---v4.14.0/bin:$PATH
SRC=$(cd "$(dirname "$0")/../.." && pwd)
OUT=${OUT:-/tmp/rjm-j01-olean}
rm -rf "$OUT"; mkdir -p "$OUT/IndependentDuodenary"
for m in "$@"; do
  echo "== $m"
  LEAN_PATH="$OUT" timeout 900 lean -o "$OUT/IndependentDuodenary/$m.olean" "$SRC/IndependentDuodenary/$m.lean" 2>&1
  rc=$?; echo "rc=$rc"; [ $rc -ne 0 ] && exit $rc
done
echo ALL-OK
