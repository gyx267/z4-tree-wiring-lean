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
for name in not_root root_sum absorb_eval pad_eval rep_iff insert remove budget_iff optimum_iff cycle_rep decorated_cycle decorated_threshold TwoPoint.impossible TwoPoint.possible; do
  args+=(--theorem "TriangleGap.Attach.$name")
done
python3 "$base/replay.py" --lean "$1" --mathlib "$2" --out "$3" \
  --sha256 "$here/SHA256SUMS" "${args[@]}" "${sources[@]}" \
  "$here/../cycles/CycleThreshold.lean" "$here/../FiniteWire.lean" \
  "$here/../bridge/PathTransfer.lean" "$here/../bridge/PathExpansion.lean" \
  "$here/../bridge/CycleBridge.lean" "$here/Attachments.lean"
python3 "$here/check_small.py"
