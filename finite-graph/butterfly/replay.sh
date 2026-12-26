#!/usr/bin/env bash
set -euo pipefail
if [ "$#" -ne 3 ]; then
  echo "usage: bash replay.sh /absolute/bin/lean /absolute/mathlib NEW_OUTPUT_DIR" >&2
  exit 2
fi
here="$(cd "$(dirname "$0")" && pwd)"
base="$here/../../triangle-gap"
cone="$here/../cone"
args=()
sources=()
while read -r hash file; do
  sources+=("$base/sources/$file")
done < "$base/SHA256SUMS"
for name in Butterfly.UnitGraph.strict Butterfly.UnitGraph.not_universal Butterfly.Core.all_weights Butterfly.Core.all_weights_steiner Butterfly.Core.steinerPrice_exact Cone9.complete_chain Cone9.lower Branch.weighted_perimeter_bound; do
  args+=(--theorem "TriangleGap.$name")
done
python3 "$base/replay.py" --lean "$1" --mathlib "$2" --out "$3" \
  --sha256 "$here/SHA256SUMS" "${args[@]}" "${sources[@]}" \
  "$here/../cycles/CycleThreshold.lean" "$here/../FiniteWire.lean" \
  "$here/../bridge/PathTransfer.lean" "$here/../bridge/PathExpansion.lean" \
  "$here/../bridge/CycleBridge.lean" "$here/../attachments/Attachments.lean" \
  "$here/../branches/Branches.lean" "$here/../branches/Certificates.lean" \
  "$here/../branches/PairRoutes.lean" "$here/../branches/Distance.lean" \
  "$here/WireMetric.lean" "$here/ButterflyCore.lean" "$here/ButterflyUnit.lean" \
  "$here/Partitions.lean" "$here/Weighted.lean" "$here/UnitExact.lean" \
  "$here/MetricLower.lean" \
  "$cone/ConeMasks.lean" "$cone/ConeCheck.lean" "$cone/ConeDual.lean" \
  "$cone/ConePart0.lean" "$cone/ConePart1.lean" "$cone/ConePart2.lean" \
  "$cone/ConePart3.lean" "$cone/ConePart4.lean" "$cone/ConePart5.lean" \
  "$cone/ConePart6.lean" "$cone/ConePart7.lean" "$cone/ConeBound.lean" \
  "$here/CutRoutes.lean" "$here/SteinerWeight.lean" "$here/AllWeights.lean"
