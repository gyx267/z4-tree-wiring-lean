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
for name in route_factor straight identity_value distribute compress reduce extend_paths balanced star long_bound copy_bound short_bound copy_best epr_best sharp_threshold no_rank_formula; do
  args+=(--theorem "TriangleGap.Cycle.$name")
done
python3 "$base/replay.py" --lean "$1" --mathlib "$2" --out "$3" \
  --sha256 "$here/SHA256SUMS" "${args[@]}" "${sources[@]}" "$here/CycleThreshold.lean"
python3 "$here/check_small.py"
