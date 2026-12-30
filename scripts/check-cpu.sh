#!/usr/bin/env bash
# not Bend: run both b2r release checks and keep each run's receipts separately.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p out
evidence=$(mktemp -d out/cpu-check-XXXXXXXX)
for path in src/policy/cpu examples/cpu; do
  name=${path%/cpu}
  bun src/cli.ts --structural --kernel "$path/kernel.bend" --laws "$path/LAWS.bend" \
    --proof "$path/PROOF.bend" --read-back --out "$evidence/${name##*/}-source"
  bun src/cli.ts verify "$path/kernel.bend" --proof antt --require-core --workers 4 \
    --mutations "$path" --compare native,wasm,rust,python --release \
    --receipt "$evidence/${name##*/}.json"
done
