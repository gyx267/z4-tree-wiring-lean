#!/usr/bin/env bash
set -euo pipefail
if [ "$#" -ne 3 ]; then
  echo "usage: bash replay.sh /absolute/bin/lean /absolute/mathlib NEW_OUTPUT_DIR" >&2
  exit 2
fi
here="$(cd "$(dirname "$0")" && pwd)"
args=()
for name in width_pos bundle_card normalize lift_arrays fixed_layout product_eq log_eq single_width attainable cut_rank; do
  args+=(--theorem "WireGraph.$name")
done
python3 "$here/../triangle-gap/replay.py" --lean "$1" --mathlib "$2" --out "$3" \
  --sha256 "$here/SHA256SUMS" "${args[@]}" "$here/FiniteWire.lean"
python3 "$here/check_small.py"
