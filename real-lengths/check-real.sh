#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
mathlib="$(cd "${1:?Usage: bash check-real.sh MATHLIB_CHECKOUT [BASE_PROOF_SOURCE]}" && pwd)"
base="$(cd "${2:-$src}" && pwd)"
lock="$src/toolchain-versions.lock"
lock_value() { awk -v key="$1" '$1 == key { print $2; exit }' "$lock"; }
die() { printf '%s\n' "$*" >&2; exit 1; }
git -C "$mathlib" diff --quiet HEAD || die 'The mathlib checkout has tracked changes.'
[[ "$(git -C "$mathlib" rev-parse HEAD)" = "$(lock_value mathlib_commit)" ]] || die 'Use the mathlib commit in toolchain-versions.lock.'
[[ "$(git -C "$mathlib" hash-object lake-manifest.json)" = "$(lock_value mathlib_lake_manifest_git_blob)" ]] ||
  die 'The mathlib manifest differs from the lock.'
command_path() {
  local path
  path="$(command -v "$1")" || die "Missing executable: $1"
  (cd "$(dirname "$path")" && printf '%s/%s\n' "$PWD" "$(basename "$path")")
}
lean="$(command_path "${LEAN_BIN:-lean}")"
lake="$(command_path "${LAKE_BIN:-lake}")"
lean_version="$(lock_value lean_version)"
lean_commit="$(lock_value lean_commit)"
[[ "$("$lean" --version)" = *"version $lean_version"*"$lean_commit"* ]] || die 'Use the Lean compiler in toolchain-versions.lock.'
if command -v sha256sum >/dev/null; then
  (cd "$base" && sha256sum -c "$src/base-source.sha256")
elif command -v shasum >/dev/null; then
  (cd "$base" && shasum -a 256 -c "$src/base-source.sha256")
else
  die 'Install sha256sum or shasum to verify the base proof sources.'
fi
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
for f in ExactWireLower ArithmeticAssembly ArithmeticStar ArithmeticRecursiveTree ArithmeticTreeCoordinates ArithmeticMatrixCoordinates ArithmeticLinearMatrix ArithmeticResidue4Smith ArithmeticResidue4TreeUpper ArithmeticResidue4PositiveTree ArithmeticResidue4TypedExact ArithmeticTreeCoherentRoutes ArithmeticAddressTree ArithmeticTreeFlatBlocks ArithmeticTreeWireLabels ArithmeticTreePhysicalPorts ArithmeticShapeAddresses ArithmeticAddressCuts ArithmeticAddressParentBridge ArithmeticTypedRegistry ArithmeticWireCatalog ArithmeticCanonicalRegistration ArithmeticAddressOrdered ArithmeticCatalogCost ArithmeticCanonicalRoutedLower ArithmeticTreeFocus ArithmeticFocusPositions ArithmeticFocusPhysicalAgreement ArithmeticFocusDimensions ArithmeticFocusRowTransport ArithmeticFocusRank ArithmeticRoutedZ4Optimum ArithmeticStaticCoefficients ArithmeticUniformRegistration ArithmeticStaticRegistry ArithmeticUniformRegistryCorrect ArithmeticUniformRoutedOptimum ArithmeticSingletonSubdivision ArithmeticSubdivisionAddresses ArithmeticSubdivisionMetric ArithmeticSubdivisionRoutedLower ArithmeticSubdivisionRegistry ArithmeticSubdivisionOptimum ArithmeticSubdivisionRank ArithmeticRationalScaling ArithmeticRationalSubdivision; do
  LEAN_PATH="$out" "$lean" "--root=$base" -DwarningAsError=true -o "$out/$f.olean" "$base/$f.lean"
done
LEAN_PATH="$out" "$lean" "--root=$src" -DwarningAsError=true -o "$out/ArithmeticPointwiseSubdivision.olean" "$src/ArithmeticPointwiseSubdivision.lean"
cd "$mathlib"
"$lake" env bash -c '
  set -euo pipefail
  export LEAN_PATH="$1:$LEAN_PATH"
  "$3" "--root=$2" -DwarningAsError=true -o "$1/ArithmeticRealSubdivision.olean" "$2/ArithmeticRealSubdivision.lean"
' _ "$out" "$src" "$lean"
