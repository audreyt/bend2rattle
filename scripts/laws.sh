#!/usr/bin/env bash
# Read laws back into Bend. Those of lists and laws have no proof there, so
# Rattle has to find each one.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:---rust}
case "$mode" in
  --rust) work=$(mktemp -d "${TMPDIR:-/tmp}/b2r_laws_XXXXXXXX") ;;
  --rattle)
    : "${RATTLE_ROOT:?Set RATTLE_ROOT to the bootstrapped rattle directory}"
    [[ "$RATTLE_ROOT" == /* && -x "$RATTLE_ROOT/build/rattle" ]] || exit 2
    work=$(mktemp -d "$RATTLE_ROOT/b2r_XXXXXXXX")
    ;;
  *) exit 2 ;;
esac
echo "Artifacts: $work"
translate() {
  bun src/cli.ts --structural --read-back --laws-module --allow-unproved-laws --compiler-lock bend-compiler.lock.json \
    --crate-name "$2" --kernel "$1/${3:-kernel.bend}" --laws "$1/LAWS.bend" --out "$work/$2"
}
# Change one law so that it is false. Rattle must not prove it.
refute() {
  mkdir "$work/$1"
  cp "examples/$1/kernel.bend" "$work/$1"
  sed "$2" "examples/$1/LAWS.bend" > "$work/$1/LAWS.bend"
  if cmp -s "examples/$1/LAWS.bend" "$work/$1/LAWS.bend"; then exit 1; fi
  translate "$work/$1" "wrong_$1"
  if bash scripts/prove.sh "${work##*/}/wrong_$1" "wrong_$1"; then
    echo "a false law was proved" >&2
    exit 1
  fi
}
for example in lists laws; do
  translate "examples/$example" "true_$example"
done
translate examples/checkin checkin
translate examples/press press press_kernel.bend
bun scripts/readme.ts lists "$work/true_lists"
if [[ $mode == --rattle ]]; then
  for example in lists laws; do
    bash scripts/prove.sh "${work##*/}/true_$example" "true_$example"
  done
  # Say that n is in the sorted list as often as the list has numbers.
  refute lists 's/== K.times(n, xs) : Nat/== K.count(xs) : Nat/'
  # Forget that a booking has at least one hour.
  refute laws '/for real: Real(slot)/d'
fi
echo "LAWS mode=$mode laws=$(cat examples/{lists,laws,checkin,press}/LAWS.bend | grep -c '^law ')"
