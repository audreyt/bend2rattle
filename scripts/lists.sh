#!/usr/bin/env bash
# Laws that have no proof in Bend. Rattle has to find each proof.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:---rust}
case "$mode" in
  --rust) work=$(mktemp -d "${TMPDIR:-/tmp}/b2r_lists_XXXXXXXX") ;;
  --rattle)
    : "${RATTLE_ROOT:?Set RATTLE_ROOT to the bootstrapped rattle directory}"
    [[ "$RATTLE_ROOT" == /* && -x "$RATTLE_ROOT/build/rattle" ]] || exit 2
    work=$(mktemp -d "$RATTLE_ROOT/b2r_XXXXXXXX")
    ;;
  *) exit 2 ;;
esac
echo "Artifacts: $work"
src=examples/lists
translate() {
  bun src/cli.ts --structural --laws-module --allow-unproved-laws --compiler-lock bend-compiler.lock.json \
    --crate-name "$2" --kernel "$1/kernel.bend" --laws "$1/LAWS.bend" --out "$work/$2"
}
translate "$src" lists
bun checker/roundtrip.ts --kernel "$src/kernel.bend" --out "$work/lists"
bun scripts/readme.ts lists "$work/lists"
if [[ $mode == --rattle ]]; then
  bash scripts/prove.sh "${work##*/}/lists" lists
  # Say that n is in the sorted list as often as the list has numbers.
  cp "$src/kernel.bend" "$work"
  sed 's/== K.times(n, xs) : Nat/== K.count(xs) : Nat/' "$src/LAWS.bend" > "$work/LAWS.bend"
  if cmp -s "$src/LAWS.bend" "$work/LAWS.bend"; then exit 1; fi
  translate "$work" wrong
  if bash scripts/prove.sh "${work##*/}/wrong" wrong; then
    echo "a false law was proved" >&2
    exit 1
  fi
fi
echo "LISTS mode=$mode laws=$(grep -c '^law ' "$src/LAWS.bend")"
