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
  --theorem TriangleGap.Branch.Placement.EdgeFlow.two_directed_trails \
  --theorem TriangleGap.Branch.Placement.EdgeFlow.pair_or_double \
  --theorem TriangleGap.Branch.Placement.EdgeFlow.anchored_two_or_cut \
  --theorem TriangleGap.Branch.Placement.EdgeFlow.good_or_coloring \
  --theorem TriangleGap.Branch.Placement.connected_unit_witness \
  --theorem TriangleGap.Branch.Placement.weighted_D4_exact \
  --theorem TriangleGap.Branch.Placement.weighted_D4_cut_relaxations_exact \
  --theorem TriangleGap.Branch.Placement.fits_binary_iff \
  --theorem TriangleGap.Branch.Placement.fits_no3_iff \
  "${sources[@]}"
