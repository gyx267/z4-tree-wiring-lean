#!/usr/bin/env bash
set -euo pipefail
if [ "$#" -ne 3 ]; then
  echo "usage: bash replay.sh /absolute/bin/lean /absolute/mathlib NEW_OUTPUT_DIR" >&2
  exit 2
fi
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
mapfile -t modules < "$here/module-paths.txt"
sources=()
for path in "${modules[@]}"; do sources+=("$root/$path"); done
python3 "$root/triangle-gap/replay.py" --lean "$1" --mathlib "$2" --out "$3" \
  --sha256 "$here/SHA256SUMS" \
  --theorem TriangleGap.Branch.Placement.formula_attained \
  --theorem TriangleGap.Branch.Placement.formula_upper \
  --theorem TriangleGap.Branch.Placement.Witness.lower \
  --theorem TriangleGap.Branch.Lower.round_priced \
  --theorem TriangleGap.Branch.Placement.project_witness \
  --theorem TriangleGap.Branch.Placement.ConnectedReduction.trim_cuts \
  --theorem TriangleGap.Branch.Placement.exact_of_connected_witness \
  --theorem TriangleGap.Branch.Placement.cut_relaxations_exact_of_connected_witness \
  "${sources[@]}"
