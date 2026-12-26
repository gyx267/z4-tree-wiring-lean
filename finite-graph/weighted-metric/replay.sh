#!/usr/bin/env bash
set -euo pipefail
if [ "$#" -ne 3 ]; then
  echo "usage: bash replay.sh /absolute/bin/lean /absolute/mathlib NEW_OUTPUT_DIR" >&2
  exit 2
fi
here="$(cd "$(dirname "$0")" && pwd)"
root="$here/../.."
base="$root/triangle-gap"
fg="$root/finite-graph"
butterfly="$fg/butterfly"
sources=()
for name in TriangleModel TriangleCuts TriangleFieldLower TriangleExact TriangleModuli TriangleEPR TriangleEPRBound TriangleSeparation; do
  sources+=("$base/sources/$name.lean")
done
sources+=("$fg/cycles/CycleThreshold.lean" "$fg/FiniteWire.lean"
          "$fg/bridge/PathTransfer.lean" "$fg/bridge/PathExpansion.lean"
          "$fg/bridge/CycleBridge.lean" "$fg/attachments/Attachments.lean"
          "$fg/branches/Branches.lean" "$fg/branches/Certificates.lean"
          "$fg/branches/PairRoutes.lean" "$fg/branches/Distance.lean"
          "$butterfly/WireMetric.lean" "$butterfly/Partitions.lean"
          "$butterfly/Weighted.lean" "$butterfly/MetricLower.lean"
          "$here/WeightedEPR.lean" "$here/WeightedSteiner.lean")
for f in "${sources[@]}"; do
  if [ ! -r "$f" ]; then
    echo "Missing companion source: $f" >&2
    echo "Integrate the companion butterfly branch first; shared modules are not duplicated." >&2
    exit 2
  fi
done
args=()
for name in RealDistance.minimum_exists RealDistance.dist_tri weighted_lane_exists fits_epr priced_epr_routes weighted_perimeter_bound weighted_epr_exact weighted_steiner_iff weighted_steiner_exists route_from_spans steiner_priced_upper weighted_median_exact; do
  args+=(--theorem "TriangleGap.Branch.$name")
done
python3 "$base/replay.py" --lean "$1" --mathlib "$2" --out "$3" \
  --sha256 "$here/SHA256SUMS" "${args[@]}" "${sources[@]}"
