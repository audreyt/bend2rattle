#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
work=$(mktemp -d "${TMPDIR:-/tmp}/b2r-schedule-XXXXXXXX")
trap 'rm -rf "$work"' EXIT
args=(--structural --read-back --require-core --laws-module --crate-name schedule
  --kernel examples/schedule/kernel.bend --laws examples/schedule/LAWS.bend
  --proof examples/schedule/PROOF.bend --out "$work/crate")
bun src/cli.ts "${args[@]}"
bun src/cli.ts "${args[@]}" --check
