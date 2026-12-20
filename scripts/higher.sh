#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:---rust}
case "$mode" in
  --rust) work=$(mktemp -d "${TMPDIR:-/tmp}/b2r_XXXXXXXX") ;;
  --rattle)
    : "${RATTLE_ROOT:?Set RATTLE_ROOT to the bootstrapped rattle directory}"
    [[ "$RATTLE_ROOT" == /* && -x "$RATTLE_ROOT/build/rattle" ]] || exit 2
    work=$(mktemp -d "$RATTLE_ROOT/b2r_XXXXXXXX")
    ;;
  *) exit 2 ;;
esac
echo "Artifacts: $work"
src=examples/higher
args=(--compiler-lock bend-compiler.lock.json --kernel "$src/kernel.bend" --laws "$src/LAWS.bend"
      --proof "$src/PROOF.bend" --wire "$src/wire.rt" --validate-scalars --crate-name higher --out "$work/higher")
bun src/cli.ts "${args[@]}"
bun src/cli.ts "${args[@]}" --check
compiler=$(bun -e 'import {resolveCompilerCache} from "./src/loader.ts";
  console.log(resolveCompilerCache("bend-compiler.lock.json").compilerDir)')
bun --preload "$compiler/bend2/main.ts" "$src/oracle.mjs" > "$work/bend"
test -s "$work/bend"
if [[ $mode == --rust ]]; then
  bun scripts/rust-view.ts "$work/higher" "$work/rs"
  native="$work/run"
  rustc --edition=2021 "$work/rs/main.rs" -o "$native"
else
  pkg=${work##*/}/higher
  bash scripts/prove.sh "$pkg" higher
  native="$RATTLE_ROOT/bazel-bin/$pkg/higher"
fi
timeout 30 "$native" > "$work/native"
diff -u "$work/bend" "$work/native"
printf 'HIGHER mode=%s answers=%s\n' "$mode" "$(awk '{n+=NF} END{print n}' "$work/native")"
