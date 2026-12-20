#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:---rust}
[[ $# -le 1 ]] || exit 2
case "$mode" in
  --rust) work=$(mktemp -d "${TMPDIR:-/tmp}/b2r_XXXXXXXX") ;;
  --rattle)
    : "${RATTLE_ROOT:?Set RATTLE_ROOT to the bootstrapped rattle directory}"
    [[ "$RATTLE_ROOT" == /* && -x "$RATTLE_ROOT/build/rattle" ]] || exit 2
    work=$(mktemp -d "$RATTLE_ROOT/b2r_XXXXXXXX")
    ;;
  *) echo 'usage: bash scripts/closures.sh [--rust|--rattle]' >&2; exit 2 ;;
esac
echo "Artifacts: $work"
src=examples/closures
crate=$work/closures
cli=(bun src/cli.ts --compiler-lock bend-compiler.lock.json --closures --crate-name closures)
args=(--kernel "$src/kernel.bend" --wire "$src/wire.rt" --out "$crate")
"${cli[@]}" "${args[@]}"
"${cli[@]}" "${args[@]}" --check

reject() {
  local name=$1 reason=$2
  if "${cli[@]}" --kernel "$src/$name.bend" --out "$work/rejected-$name" > "$work/$name.log" 2>&1; then
    echo "unexpected acceptance: $name" >&2
    exit 1
  fi
  local msg
  msg=$(<"$work/$name.log")
  if [[ $msg != *"$reason"* || -e "$work/rejected-$name" ]]; then
    printf 'wrong rejection for %s:\n%s\n' "$name" "$msg" >&2
    exit 1
  fi
}
reject reuse 'consumed more than once'
reject no-contract 'requires_missing: callback contract requires'
reject bad-contract 'ensures_wrong: callback contract requires'
reject escapes 'callback must be invoked once in tail position'
reject cycle 'recursive closure environment'
reject unbounded 'Nat.add: unsupported operation'

compiler=$(bun -e 'import {resolveCompilerCache} from "./src/loader.ts";
  console.log(resolveCompilerCache("bend-compiler.lock.json").compilerDir)')
bun --preload "$compiler/bend2/main.ts" "$src/oracle.mjs" > "$work/bend"
test "$(wc -l < "$work/bend")" -eq 45

if [[ $mode == --rust ]]; then
  rs=$work/rs
  bun scripts/rust-view.ts "$crate" "$rs"
  native=$work/run
  rustc --edition=2021 -O "$rs/main.rs" -o "$native"
  rustc --edition=2021 --crate-name closures --crate-type lib "$rs/kernel.rs" -o "$rs/libclosures.rlib"
  reject_rust() {
    local name=$1 code=$2
    if rustc --edition=2021 --extern "closures=$rs/libclosures.rlib" "$src/$name.rs" \
        -o "$rs/$name" > "$rs/$name.log" 2>&1; then
      echo "unexpected acceptance: $name.rs" >&2
      exit 1
    fi
    local msg
    msg=$(<"$rs/$name.log")
    if [[ $msg != *"error[$code]"* ]]; then
      printf 'wrong rejection for %s.rs:\n%s\n' "$name" "$msg" >&2
      exit 1
    fi
  }
  reject_rust reuse E0382
  reject_rust wrong-domain E0308
else
  pkg=${work##*/}/closures
  bash scripts/prove.sh "$pkg" closures
  native=$RATTLE_ROOT/bazel-bin/$pkg/closures
fi
timeout 30 "$native" > "$work/native"
diff -u "$work/bend" "$work/native"
printf 'CLOSURES mode=%s answers=%s rejected=6\n' "$mode" "$(awk '{n+=NF} END{print n}' "$work/native")"
