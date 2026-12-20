#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:---rust}
[[ $# -le 1 ]] || exit 2
case "$mode" in
  --rust) work=$(mktemp -d "${TMPDIR:-/tmp}/b2r_dependent_XXXXXXXX") ;;
  --rattle)
    : "${RATTLE_ROOT:?Set RATTLE_ROOT to the bootstrapped rattle directory}"
    [[ "$RATTLE_ROOT" == /* && -x "$RATTLE_ROOT/build/rattle" ]] || exit 2
    work=$(mktemp -d "$RATTLE_ROOT/b2r_XXXXXXXX")
    ;;
  *) exit 2 ;;
esac
echo "Artifacts: $work"
src=examples/dependent
cli=(bun src/cli.ts --compiler-lock bend-compiler.lock.json --dependent --implementation lookup --crate-name dependent)
args=(--kernel "$src/kernel.bend" --wire "$src/wire.rt" --out "$work/dependent")
"${cli[@]}" "${args[@]}"
"${cli[@]}" "${args[@]}" --check

reject() {
  local name=$1 reason=$2 msg
  if "${cli[@]}" --kernel "$src/$name.bend" --out "$work/reject-$name" > "$work/$name.log" 2>&1; then
    echo "unexpected acceptance: $name" >&2
    exit 1
  fi
  msg=$(<"$work/$name.log")
  if [[ $msg != *"$reason"* || -e "$work/reject-$name" ]]; then
    printf 'wrong rejection: %s\n%s\n' "$name" "$msg" >&2
    exit 1
  fi
}
reject bad-length 'expected : 2n'
reject bad-bound 'expected : False{}'
reject bad-quantity 'consumed more than once'
reject ambiguous 'erased value required by runtime boundary'

compiler=$(bun -e 'import {resolveCompilerCache} from "./src/loader.ts";
  console.log(resolveCompilerCache("bend-compiler.lock.json").compilerDir)')
bun --preload "$compiler/bend2/main.ts" "$src/oracle.mjs" > "$work/bend"
test -s "$work/bend"
project() {
  bun scripts/rust-view.ts "$work/$1" "$work/$1-rs"
  rustc --edition=2021 "$work/$1-rs/main.rs" -o "$work/$1-run"
}
if [[ $mode == --rust ]]; then
  project dependent
  native=$work/dependent-run
else
  pkg=${work##*/}/dependent
  bash scripts/prove.sh "$pkg" dependent
  native=$RATTLE_ROOT/bazel-bin/$pkg/dependent
fi
timeout 30 "$native" > "$work/native"
diff -u "$work/bend" "$work/native"

# Mutate the *source predicate*, not a generated identifier. This still
# checks in Bend; only the independent boundary test should reject it.
awk '{n += gsub(/Nat[.]is_lt\(/, "Nat.is_le("); print} END {if (n != 1) exit 1}' \
  "$src/kernel.bend" > "$work/inclusive.bend"
"${cli[@]}" --kernel "$work/inclusive.bend" --wire "$src/wire.rt" --out "$work/inclusive"
project inclusive
status=0
timeout 30 "$work/inclusive-run" > "$work/inclusive.out" || status=$?
if [[ $status -ne 41 ]]; then
  echo "expected lookup(n, xs, n) mutation to fail with 41, got $status" >&2
  exit 1
fi
printf 'DEPENDENT mode=%s answers=%s rejected=4 mutant=inclusive:41\n' \
  "$mode" "$(awk '{n+=NF} END{print n}' "$work/native")"
