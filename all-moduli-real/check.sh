#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
die() { printf '%s\n' "$*" >&2; exit 1; }
check_sha() {
  if command -v sha256sum >/dev/null; then sha256sum -c "$1"
  elif command -v shasum >/dev/null; then shasum -a 256 -c "$1"
  else die 'Install sha256sum or shasum.'
  fi
}
(cd "$src" && check_sha PACKAGE-SHA256SUMS && check_sha PROOF-SOURCE-SHA256SUMS)
(cd "$src/audit/lean" && check_sha SHA256SUMS)
if [[ "${1:-}" = --inspect ]]; then
  printf '%s\n' 'Source/evidence hashes checked. No Lean build was run.'
  exit 0
fi
[[ $# -eq 1 ]] || die 'Usage: bash check.sh /absolute/path/to/pinned-mathlib4 [or --inspect]'
mathlib="$(cd "$1" && pwd)"
mathrev=c44e0c8ee63ca166450922a373c7409c5d26b00b
lean="${LEAN_BIN:-lean}"
lake="${LAKE_BIN:-lake}"
command -v "$lean" >/dev/null || die 'Set LEAN_BIN to official Lean 4.19.0.'
command -v "$lake" >/dev/null || die 'Set LAKE_BIN to Lake from the same toolchain.'
lean="$(command -v "$lean")"
lake="$(command -v "$lake")"
[[ "$("$lean" --version)" = *'version 4.19.0'*'6caaee842e94'* ]] ||
  die 'Use official Lean 4.19.0 (compiler commit 6caaee842e94).'
[[ "$(git -C "$mathlib" rev-parse HEAD)" = "$mathrev" ]] ||
  die 'Mathlib checkout is not the pinned v4.19.0 commit.'
[[ -z "$(git -C "$mathlib" status --porcelain --untracked-files=no)" ]] ||
  die 'Tracked Mathlib sources or manifests are modified.'
cmp "$src/pins/mathlib-lake-manifest.json" "$mathlib/lake-manifest.json" ||
  die 'Mathlib lake manifest changed.'
python3 - "$mathlib" <<'PY'
from pathlib import Path
import json, subprocess, sys
root=Path(sys.argv[1])
lock=json.loads((root/"lake-manifest.json").read_text())
for node in lock["packages"]:
    dep=root/lock["packagesDir"]/node["name"]
    rev=subprocess.check_output(["git","-C",str(dep),"rev-parse","HEAD"],text=True).strip()
    dirty=subprocess.check_output(["git","-C",str(dep),"status","--porcelain","--untracked-files=no"],text=True)
    if rev != node["rev"] or dirty:
        raise SystemExit("Wrong checkout or dirty tracked files: "+node["name"])
PY
[[ "$(cd "$mathlib"; unset LEAN_PATH LEAN_SRC_PATH; "$lake" env lean --version)" = *'version 4.19.0'*'6caaee842e94'* ]] ||
  die 'Lake selected a different Lean toolchain.'
dep_path="$(cd "$mathlib"; unset LEAN_PATH LEAN_SRC_PATH; "$lake" env printenv LEAN_PATH)"
# Lake may return relative paths. Subsequent Lean invocations stay in mathlib.
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
cd "$mathlib"
unset LEAN_SRC_PATH
export LEAN_PATH="$out:$dep_path"
"$lean" --version
i=0
while IFS= read -r m; do
  i=$((i+1))
  printf '\n[%02d/66] %s\n' "$i" "$m"
  "$lean" "--root=$src/project-src" -DwarningAsError=true -o "$out/$m.olean" "$src/project-src/$m.lean"
done < "$src/MODULES"
[[ "$i" -eq 66 ]] || die 'Unexpected project-module count.'
"$lean" "--root=$src/audit/lean" -DwarningAsError=true "$src/audit/lean/Probe.lean"
