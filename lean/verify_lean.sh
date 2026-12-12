#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "$0")" && pwd)"
MATHLIB_PROJECT="${MATHLIB_PROJECT:-$DIR}"

run_lean() {
  local target="$1"
  echo
  echo "Checking $(basename "$target")"
  (cd "$MATHLIB_PROJECT" && LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}" lake env lean "$target")
}

run_lean "$DIR/CubicSharp.lean"
run_lean "$DIR/Witnesses.lean"
run_lean "$DIR/GeneralUpperBound.lean"

TMP_EXACT="$(mktemp "$DIR/ExactCountsCheck.XXXXXX.lean")"
trap 'rm -f "$TMP_EXACT"' EXIT
{
  echo "import Mathlib"
  echo ""
  sed '/^import Mathlib$/d' "$DIR/GeneralUpperBound.lean"
  echo ""
  sed '/^import Mathlib$/d' "$DIR/Witnesses.lean"
  echo ""
  sed '/^import Mathlib$/d' "$DIR/CubicSharp.lean"
  echo ""
  cat "$DIR/ExactCounts.lean.in"
} > "$TMP_EXACT"

run_lean "$TMP_EXACT"
echo
echo "All Lean 4 proofs and #print axioms checks passed."
