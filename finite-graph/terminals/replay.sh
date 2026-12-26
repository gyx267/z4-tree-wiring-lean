#!/usr/bin/env bash
set -euo pipefail
if [ "$#" -ne 3 ]; then
  echo "usage: bash replay.sh /absolute/bin/lean /absolute/mathlib NEW_OUTPUT_DIR" >&2
  exit 2
fi
here="$(cd "$(dirname "$0")" && pwd)"
base="$here/../../triangle-gap"
args=()
sources=()
while read -r hash file; do
  sources+=("$base/sources/$file")
done < "$base/SHA256SUMS"
for name in collapse_price direct_allowed direct_price collapse_tensor direct_tensor lower within_iff optimum_iff log_price_eq log_exact separation no_rank_formula; do
  args+=(--theorem "TriangleGap.Terminals.$name")
done
python3 "$base/replay.py" --lean "$1" --mathlib "$2" --out "$3" \
  --sha256 "$here/SHA256SUMS" "${args[@]}" "${sources[@]}" "$base/ordinary/TriangleOrdinary.lean" "$here/TerminalHost.lean"
python3 "$here/check_small.py"
