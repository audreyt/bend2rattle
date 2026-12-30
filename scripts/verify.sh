#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LC_ALL=C
mode=${1:---rattle}
case "$mode" in
  --rust) work=$(mktemp -d "${TMPDIR:-/tmp}/b2r_XXXXXXXX") ;;
  --rattle)
    : "${RATTLE_ROOT:?Set RATTLE_ROOT to the bootstrapped rattle directory}"
    [[ "$RATTLE_ROOT" == /* && -x "$RATTLE_ROOT/build/rattle" ]] || exit 2
    work=$(mktemp -d "$RATTLE_ROOT/b2r_XXXXXXXX")
    ;;
  *) echo 'usage: bash scripts/verify.sh [--rust|--rattle]' >&2; exit 2 ;;
esac
pkg=${work##*/}
echo "Artifacts: $work"

# Bun stops a test after 5 seconds by default. On a CI runner, a few that start
# Bend take longer. A limit in the test itself still counts.
bun run test --timeout 30000
bun run prove:example
bash examples/schedule/check.sh
emit() {
  local name=$1
  shift
  local args=(--compiler-lock bend-compiler.lock.json --crate-name "$name" --out "$work/$name" "$@")
  bun src/cli.ts "${args[@]}"
  bun src/cli.ts "${args[@]}" --check
}
emit press_gen --kernel examples/press/press_kernel.bend --laws examples/press/LAWS.bend \
  --proof examples/press/PROOF.bend --wire examples/press/wire.rt
awk '/^law / {sub(/:$/, "", $2); print $2}' examples/press/LAWS.bend | sort > "$work/laws"
awk '$1=="ensures" && $2!="def_eq" && $3=="{" {print $2}' "$work/press_gen/src/kernel.rt" | sort > "$work/clauses"
test "$(wc -l < "$work/laws")" -eq 98
diff -u "$work/laws" "$work/clauses"
if [[ $mode == --rust ]]; then
  native="$work/press"
  bun scripts/rust-view.ts "$work/press_gen" "$work/press-rs"
  rustc --edition=2021 "$work/press-rs/main.rs" -o "$native"
else
  bash scripts/prove.sh "$pkg/press_gen" press_gen
  native="$RATTLE_ROOT/bazel-bin/$pkg/press_gen/press_gen"
fi
bash examples/press/compare.sh "$native"
bash examples/press/negative.sh "$native"
emit probe --kernel examples/probe.bend
if [[ $mode == --rattle ]]; then bash scripts/prove.sh "$pkg/probe" probe; fi
bash scripts/transfer.sh "$mode"
bash scripts/laws.sh "$mode"
bash scripts/prefix.sh "$mode"
bash scripts/checkin.sh "$mode"
bun scripts/trusted-lines.ts --check
bun scripts/coverage.ts --check
bun test --timeout 30000 ./checker
bun test --timeout 30000 ./scripts/bendhub.test.ts ./scripts/closureloop.test.ts \
  ./scripts/law-limits-survey.test.ts ./scripts/proof-boundaries.test.ts ./scripts/receipt.test.ts
bun scripts/readback.ts --sample --mutate
bash scripts/higher.sh "$mode"
bash scripts/recursive.sh "$mode"
bash scripts/closures.sh "$mode"
bash scripts/dependent.sh "$mode"
bash scripts/certificates.sh
bash scripts/bootstrap.sh "$mode"
bun scripts/guards-verify.ts --if-available
bun scripts/build-policy.ts --check
bun scripts/antt-eval.ts --if-available
