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
for name in sum_cons single_transfer step_transfer compress_route expand_route expand_value different input_eta tab_loc loc_tab dims_surj assemble_eta sum_split price_split assemble_eval ordinary_grouped to_paths from_paths exact_bridge best_iff balanced_raw unit_log raw_threshold no_raw_rank_formula; do
  args+=(--theorem "TriangleGap.Bridge.$name")
done
python3 "$base/replay.py" --lean "$1" --mathlib "$2" --out "$3" \
  --sha256 "$here/SHA256SUMS" "${args[@]}" "${sources[@]}" \
  "$here/../cycles/CycleThreshold.lean" "$here/../FiniteWire.lean" \
  "$here/PathTransfer.lean" "$here/PathExpansion.lean" "$here/CycleBridge.lean"
python3 "$here/check_small.py"
