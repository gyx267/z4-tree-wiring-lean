#!/usr/bin/env bash
set -euo pipefail
if [ "$#" -ne 3 ]; then
  echo "usage: bash replay.sh /absolute/bin/lean /absolute/mathlib NEW_OUTPUT_DIR" >&2
  exit 2
fi
here="$(cd "$(dirname "$0")" && pwd)"
args=()
for name in decompose extra_nonneg fixed_price_iff single_price loop_price universal_price budget_iff; do
  args+=(--theorem "WireGraph.LoopCost.$name")
done
python3 "$here/../../triangle-gap/replay.py" --lean "$1" --mathlib "$2" --out "$3" \
  --sha256 "$here/SHA256SUMS" "${args[@]}" "$here/../FiniteWire.lean" "$here/LoopBoundary.lean"
python3 "$here/check_small.py"
