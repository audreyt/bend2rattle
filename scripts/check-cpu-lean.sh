#!/usr/bin/env bash
# not Bend: drive the pinned Lean checker over a fresh b2r-generated module.
set -euo pipefail
cd "$(dirname "$0")/.."
policy=src/policy/cpu
work="$(mktemp -d "${TMPDIR:-/tmp}/b2r-cpu-lean-XXXXXXXX")"
trap 'rm -rf "$work"' EXIT
bun src/cli.ts lean --kernel "$policy/kernel.bend" --out "$work/generated"
cp "$policy/Partition.lean" "$work/generated/"
cd "$work/generated"
lean -o B2R.olean B2R.lean
LEAN_PATH=. lean -DwarningAsError=true Partition.lean | tee axioms.log
for name in automatic budget partition balanced fits; do
  grep -Fqx "'CPU.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" axioms.log
done
