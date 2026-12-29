#!/usr/bin/env bash
# AI-developed clean build and kernel replay. Supply an absolute Lean binary and
# a fresh absolute output path. The checker in the parent tree is unchanged.
set -euo pipefail
if [[ $# != 2 || "$1" != /* || "$2" != /* || -e "$2" ]]; then
    echo "Usage: bash replay.sh /absolute/path/to/lean /absolute/fresh-output" >&2
    exit 2
fi
lean=$1
out=$2
cd "$(dirname "$0")"
mkdir "$out"
export PATH="$(dirname "$lean"):$PATH" LEAN_PATH="$out"
mods=(Critical Frame Ports Inner FiveFold Table)
checker=../../triangle-gap/Replay.lean
[[ "$(sha256sum "$checker" | cut -d' ' -f1)" == 1c0fa6abf54b13bd804fe923b01764308964938ac3e8e6dbb655d32458241543 ]]
"$lean" --version
"$lean" --githash
sha256sum "$checker"
for m in "${mods[@]}"; do
    sha256sum "$m.lean"
    "$lean" -t 0 -DwarningAsError=true -o "$out/$m.olean" "$m.lean" >"$out/$m.log" 2>&1 || {
        cat "$out/$m.log" >&2
        exit 1
    }
    echo "BUILT $m"
    cat "$out/$m.log"
done
"$lean" -t 0 -DwarningAsError=true --run "$checker" "${mods[@]}" >"$out/kernel.log" 2>&1 || {
    tail -8 "$out/kernel.log" >&2
    exit 1
}
grep -E '^(BASE|REPLAY|VERIFIED)' "$out/kernel.log"
grep -q '^VERIFIED modules=6 ' "$out/kernel.log"
cat >"$out/Public.lean" <<'LEAN'
import FiveFold
import Table
#check TwoTrits.raw_alternative
#check TwoTrits.fold_of_bad
#check TwoTrits.reduction
#check TwoTrits.Table.unique_rows
#check TwoTrits.Table.contract_all
#print axioms TwoTrits.reduction
#print axioms TwoTrits.Table.contract_all
LEAN
"$lean" -t 0 -DwarningAsError=true "$out/Public.lean" | tee "$out/Public.log"
echo 'PASS. Fresh project build, kernel replay and public endpoint checks.'
