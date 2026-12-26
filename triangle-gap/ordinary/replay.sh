#!/usr/bin/env bash
set -euo pipefail
if [ "$#" -ne 3 ]; then
  echo "usage: bash replay.sh /absolute/bin/lean /absolute/mathlib NEW_OUTPUT_DIR" >&2
  exit 2
fi
here="$(cd "$(dirname "$0")" && pwd)"
base="$here/.."
args=()
sources=()
while read -r hash file; do
  sources+=("$base/sources/$file")
done < "$base/SHA256SUMS"
for name in port_card width_pos cost_eq logCost_eq normalize cut_ranks lift_arrays fixed_layout attainable transfer opt_iff cost_pos log_transfer zero_exception separation no_rank_formula; do
  args+=(--theorem "TriangleGap.Ordinary.$name")
done
python3 "$base/replay.py" --lean "$1" --mathlib "$2" --out "$3" \
  --sha256 "$here/SHA256SUMS" "${args[@]}" "${sources[@]}" "$here/TriangleOrdinary.lean"
python3 "$here/check_small.py"
