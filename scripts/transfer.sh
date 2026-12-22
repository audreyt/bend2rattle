#!/usr/bin/env bash
# The example at the top of the README.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:---rust}
case "$mode" in
  --rust) work=$(mktemp -d "${TMPDIR:-/tmp}/b2r_transfer_XXXXXXXX") ;;
  --rattle)
    : "${RATTLE_ROOT:?Set RATTLE_ROOT to the bootstrapped rattle directory}"
    [[ "$RATTLE_ROOT" == /* && -x "$RATTLE_ROOT/build/rattle" ]] || exit 2
    work=$(mktemp -d "$RATTLE_ROOT/b2r_XXXXXXXX")
    ;;
  *) exit 2 ;;
esac
echo "Artifacts: $work"
src=examples/transfer
translate() {
  bun src/cli.ts --structural --laws-module --compiler-lock bend-compiler.lock.json --crate-name transfer \
    --kernel "$1/kernel.bend" --laws "$1/LAWS.bend" --proof "$1/PROOF.bend" --out "$2"
}
translate "$src" "$work/transfer"
bun checker/roundtrip.ts --kernel "$src/kernel.bend" --out "$work/transfer"
bun scripts/readme.ts transfer "$work/transfer"
if [[ $mode == --rattle ]]; then bash scripts/prove.sh "${work##*/}/transfer" transfer; fi

# Pay without looking at the balance. The law is false now, so nothing comes out.
mkdir "$work/careless"
cp "$src"/{LAWS,PROOF}.bend "$work/careless"
sed 's/Nat\.is_le(amount, payer)/True{}/' "$src/kernel.bend" > "$work/careless/kernel.bend"
if cmp -s "$src/kernel.bend" "$work/careless/kernel.bend"; then exit 1; fi
if translate "$work/careless" "$work/out" 2> "$work/error"; then
  echo "a false law was accepted" >&2
  exit 1
fi
grep -q 'expected' "$work/error"
echo "TRANSFER mode=$mode rejected=no_balance_check"
