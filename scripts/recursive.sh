#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:---rust}
[[ $# -le 1 ]] || exit 2
case "$mode" in
  --rust) work=$(mktemp -d "${TMPDIR:-/tmp}/b2r_recursive_XXXXXXXX") ;;
  --rattle)
    : "${RATTLE_ROOT:?Set RATTLE_ROOT to the bootstrapped rattle directory}"
    [[ "$RATTLE_ROOT" == /* && -x "$RATTLE_ROOT/build/rattle" ]] || exit 2
    work=$(mktemp -d "$RATTLE_ROOT/b2r_XXXXXXXX")
    ;;
  *) exit 2 ;;
esac
echo "Artifacts: $work"
src=examples/recursive
cli=(bun src/cli.ts --compiler-lock bend-compiler.lock.json --crate-name recursive)
args=(--recursive --kernel "$src/kernel.bend" --laws "$src/LAWS.bend"
      --proof "$src/PROOF.bend" --wire "$src/wire.rt" --out "$work/recursive")
"${cli[@]}" "${args[@]}"
"${cli[@]}" "${args[@]}" --check

reject() {
  local name=$1 reason=$2
  shift 2
  if "${cli[@]}" --kernel "$src/$name.bend" --out "$work/reject-$name" "$@" \
      > "$work/$name.log" 2>&1; then
    echo "unexpected acceptance: $name" >&2
    exit 1
  fi
  local msg
  msg=$(<"$work/$name.log")
  if [[ $msg != "[Bend2Rattle unsupported]"*"$reason"* || -e "$work/reject-$name" ]]; then
    printf 'wrong rejection: %s\n%s\n' "$name" "$msg" >&2
    exit 1
  fi
}
reject kernel 'recursive user ADT is unsupported'
reject no-base 'base constructor' --recursive
reject container 'List of tree values' --recursive
reject wrong-root 'first tree parameter' --recursive
reject descent 'descend to a child field' --recursive

compiler=$(bun -e 'import {resolveCompilerCache} from "./src/loader.ts";
  console.log(resolveCompilerCache("bend-compiler.lock.json").compilerDir)')
bun --preload "$compiler/bend2/main.ts" "$src/oracle.mjs" > "$work/bend"
test "$(wc -l < "$work/bend")" -eq 656
if [[ $mode == --rust ]]; then
  bun scripts/rust-view.ts "$work/recursive" "$work/rs"
  rustc --edition=2021 "$work/rs/main.rs" -o "$work/run"
  native=$work/run
else
  pkg=${work##*/}/recursive
  bash scripts/prove.sh "$pkg" recursive
  native=$RATTLE_ROOT/bazel-bin/$pkg/recursive
fi
timeout 30 "$native" > "$work/native"
diff -u "$work/bend" "$work/native"
printf 'RECURSIVE mode=%s trees=656 answers=%s rejected=5\n' "$mode" "$(awk '{n+=NF} END{print n}' "$work/native")"
