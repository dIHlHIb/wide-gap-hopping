#!/bin/sh
# Checks the whole development with Lean 4.19.0 (no other library). Takes a few minutes.
# Usage: sh build.sh        (LEAN=/path/to/lean sh build.sh to choose the program)
set -e
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
mkdir -p build/WideGap
LEAN_PATH="$PWD/build"
export LEAN_PATH
if grep -n -w -E 'sorry|admit|axiom|unsafe|native_decide|implemented_by|extern' WideGap/*.lean; then
  echo "forbidden word found"; exit 1
fi
for m in Defs Sums Walk Repeat Budget Final Link Insert Short Main Extras Audit; do
  echo "$m"
  "$LEAN" -o "build/WideGap/$m.olean" "WideGap/$m.lean"
done
# The kernel's own report: no theorem may use anything beyond the three standard axioms.
if "$LEAN" WideGap/Audit.lean | grep "depends on axioms" | sed 's/.*\[//; s/\]//; s/, */ /g' | tr ' ' '\n' \
    | grep -v -x -E 'propext|Classical\.choice|Quot\.sound'; then
  echo "unexpected axiom"; exit 1
fi
echo "all files checked"
