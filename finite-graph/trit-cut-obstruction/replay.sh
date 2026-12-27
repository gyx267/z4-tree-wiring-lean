#!/usr/bin/env bash
set -euo pipefail
if [ "$#" -ne 3 ]; then
  echo "usage: bash replay.sh /absolute/bin/lean /absolute/mathlib NEW_OUTPUT_DIR" >&2
  exit 2
fi
here="$(cd "$(dirname "$0")" && pwd)"
base="$here/../../triangle-gap"
graph="$here/.."
src="$base/sources"
python3 "$base/replay.py" --lean "$1" --mathlib "$2" --out "$3" \
  --sha256 "$here/SHA256SUMS" \
  --theorem Mixed.Five.field_impossible \
  --theorem Mixed.Five.impossible \
  --theorem Mixed.Five.ordinary_impossible \
  --theorem Mixed.Five.obstruction \
  --theorem Mixed.rank_false \
  --theorem Mixed.Five.unfold_contraction \
  --theorem Mixed.Factor.extract_dual \
  "$src"/{TriangleModel,TriangleCuts,TriangleFieldLower,TriangleExact,TriangleModuli,TriangleEPR,TriangleEPRBound,TriangleSeparation}.lean \
  "$graph/cycles/CycleThreshold.lean" "$graph/FiniteWire.lean" \
  "$graph/bridge"/{PathTransfer,PathExpansion,CycleBridge}.lean \
  "$graph/attachments/Attachments.lean" \
  "$graph/branches"/{Branches,Certificates,PairRoutes,Distance}.lean \
  "$graph/butterfly"/{WireMetric,Partitions,Weighted}.lean \
  "$here"/{CutCertificate,TritCore,TritFactor,RankCases,TritContraction,TritObstruction}.lean
