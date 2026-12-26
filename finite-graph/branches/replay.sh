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
for name in form separate fold_eval upper bond lower step paths ring_iff branched_threshold tripod decorated cut_bound packing routing matched double_pack multiply signal lane_real epr_routes epr_exact radii total at_most_two perimeter_bound distance_exact median_exact; do
  args+=(--theorem "TriangleGap.Branch.$name")
done
python3 "$base/replay.py" --lean "$1" --mathlib "$2" --out "$3" \
  --sha256 "$here/SHA256SUMS" "${args[@]}" "${sources[@]}" \
  "$here/../cycles/CycleThreshold.lean" "$here/../FiniteWire.lean" \
  "$here/../bridge/PathTransfer.lean" "$here/../bridge/PathExpansion.lean" \
  "$here/../bridge/CycleBridge.lean" "$here/../attachments/Attachments.lean" \
  "$here/Branches.lean" "$here/Certificates.lean" "$here/PairRoutes.lean" "$here/Distance.lean"
