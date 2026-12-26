#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
src=examples/permissions
work=$(mktemp -d "$PWD/$src/run_XXXXXXXX")
trap 'rm -rf "$work"' EXIT
export TMPDIR="$work" BEND_NO_TELEMETRY=1

compiler=$(timeout 10s bun -e 'import { defaultLock, resolveCompilerCache } from "./src/loader.ts";
  console.log(resolveCompilerCache(defaultLock).compilerDir)')
bend() {
  timeout 15s bun "$compiler/bend2/main.ts" "$@"
}
demo() {
  local result
  result=$(bend "$1/demo.bend")
  echo "$result"
  [[ $result == "$2" ]]
}
translate() {
  timeout 30s bun src/cli.ts --structural --read-back --laws-module \
    --crate-name permissions --kernel "$1/kernel.bend" \
    --laws "$1/LAWS.bend" --proof "$1/PROOF.bend" --out "$2"
}

echo "SuggestSend, first pending and then approved:"
demo "$src" '(kernel.Hold{}, kernel.PermitSend{})'
echo "Checking the original proof:"
bend "$src/PROOF.bend" --check-only
translate "$src" "$work/good"
echo "Checking the read-back proof:"
bend "$work/good/roundtrip/Back.bend" --check-only

# Change only the pending branch. Keep the same laws and proof.
mkdir "$work/broken"
cp "$src"/{LAWS,PROOF,demo}.bend "$work/broken/"
sed '/case Pending{}:/ { n; s/Hold{}/PermitSend{}/; }' "$src/kernel.bend" > "$work/broken/kernel.bend"
echo "Broken rule, same inputs:"
demo "$work/broken" '(kernel.PermitSend{}, kernel.PermitSend{})'
if translate "$work/broken" "$work/bad" 2>"$work/error"; then
  echo "The translator accepted an unapproved send." >&2
  exit 1
else
  status=$?
fi
cat "$work/error"
[[ $status == 1 && ! -e "$work/bad" ]]
grep -Fq 'Bend checker rejected input:' "$work/error"
grep -Fq 'Location: L.no_send_without_approval' "$work/error"
grep -Fq 'case K.SuggestSend{}:' "$work/error"
grep -Fq 'expected : K.PermitSend{}' "$work/error"
grep -Fq 'observed : K.Hold{}' "$work/error"
echo "Rejected the unapproved send. No output was written for the broken rule."
