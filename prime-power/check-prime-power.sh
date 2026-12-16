#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
base="$(cd "${1:-$src}" && pwd)"
lean="${LEAN_BIN:-lean}"
die() { printf '%s\n' "$*" >&2; exit 1; }
command -v "$lean" >/dev/null || die 'Set LEAN_BIN to Lean 4.19.0 or place it on PATH.'
[[ "$("$lean" --version)" = *'version 4.19.0'*'6caaee842e94'* ]] ||
  die 'Use Lean 4.19.0, official compiler commit 6caaee842e94.'
check_sha() {
  if command -v sha256sum >/dev/null; then sha256sum -c "$1"
  elif command -v shasum >/dev/null; then shasum -a 256 -c "$1"
  else die 'Install sha256sum or shasum.'
  fi
}
(cd "$src" && check_sha SHA256SUMS.prime-power)
(cd "$base" && check_sha "$src/base-source.sha256")
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
"$lean" --version
while IFS= read -r m; do
  "$lean" "--root=$base" -DwarningAsError=true -o "$out/$m.olean" "$base/$m.lean"
done < "$src/base-modules.txt"
while IFS= read -r m; do
  "$lean" "--root=$src" -DwarningAsError=true -o "$out/$m.olean" "$src/$m.lean"
done < "$src/modules.txt"
