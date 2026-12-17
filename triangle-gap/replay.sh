#!/usr/bin/env bash
set -euo pipefail
if [ "$#" -ne 3 ]; then
    echo 'Usage: bash replay.sh /absolute/path/to/bin/lean /absolute/path/to/mathlib NEW_OUTPUT_DIRECTORY' >&2
    exit 2
fi
here="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
python3 "$here/replay.py" --lean "$1" --mathlib "$2" --sha256 "$here/SHA256SUMS" --out "$3" \
    --theorem TriangleGap.rank_obstruction \
    --theorem TriangleGap.diagonal_cut_bounds \
    --theorem TriangleGap.diagonal_upper_witness \
    --theorem TriangleGap.cut_only_product_min \
    --theorem TriangleGap.diagonal_exact_product_min \
    --theorem TriangleGap.diagonal_zmod_exact_product_min \
    --theorem TriangleGap.diagonal_commRing_exact_product_min \
    --theorem TriangleGap.epr_witness \
    --theorem TriangleGap.equal_cuts \
    --theorem TriangleGap.generator_count_of_rank_four \
    --theorem TriangleGap.reverse_generator_count_of_rank_four \
    --theorem TriangleGap.epr_optimum \
    --theorem TriangleGap.diagonal_optimum \
    --theorem TriangleGap.triangle_separation \
    --theorem TriangleGap.no_cut_rank_formula \
    "$here/sources/TriangleModel.lean" \
    "$here/sources/TriangleCuts.lean" \
    "$here/sources/TriangleFieldLower.lean" \
    "$here/sources/TriangleExact.lean" \
    "$here/sources/TriangleModuli.lean" \
    "$here/sources/TriangleEPR.lean" \
    "$here/sources/TriangleEPRBound.lean" \
    "$here/sources/TriangleSeparation.lean"
