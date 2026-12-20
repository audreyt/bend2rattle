#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:---rust}
case "$mode" in
  --rust) work=$(mktemp -d "${TMPDIR:-/tmp}/b2r_prefix_XXXXXXXX") ;;
  --rattle)
    : "${RATTLE_ROOT:?Set RATTLE_ROOT to the bootstrapped rattle directory}"
    [[ "$RATTLE_ROOT" == /* && -x "$RATTLE_ROOT/build/rattle" ]] || exit 2
    work=$(mktemp -d "$RATTLE_ROOT/b2r_XXXXXXXX")
    ;;
  *) exit 2 ;;
esac
echo "Artifacts: $work"
src=examples/prefix
cli=(bun src/cli.ts --compiler-lock bend-compiler.lock.json --crate-name prefix)
args=(--kernel "$src/kernel.bend" --laws "$src/LAWS.bend" --proof "$src/PROOF.bend"
      --validate-scalars --wire "$src/wire.rt" --out "$work/prefix")
"${cli[@]}" "${args[@]}"
"${cli[@]}" "${args[@]}" --check

# rust-view erases contracts. Check the generated AnTT boundary separately;
# only --rattle below checks the target proof obligations.
spec=$work/prefix/specs/Lib.antt
grep -Fxq 'from Rattle.core.specs.Sequences.Search use starts_with as bytes-starts-with' "$spec"
grep -Fxq 'str-starts-with s p = bytes-starts-with eqb s p' "$spec"
grep -Fxq 'begins s p = (str-starts-with (s) (p))' "$spec"
grep -Fq ' = [ 230, 176, 180, 240, 159, 166, 128, 10, 0 ]' "$spec"
grep -Fq 'ensures prefix_result { (result ≡ (specs.str-starts-with (s.now) (p.now))) }' \
  "$work/prefix/src/kernel.rt"

compiler=$(bun -e 'import {resolveCompilerCache} from "./src/loader.ts";
  console.log(resolveCompilerCache("bend-compiler.lock.json").compilerDir)')
bun --preload "$compiler/bend2/main.ts" "$src/oracle.mjs" "$work/texts" > "$work/bend"
test -s "$work/bend"
bun scripts/rust-view.ts "$work/prefix" "$work/rs"
if [[ $mode == --rust ]]; then
  native="$work/run"
  rustc --edition=2021 "$work/rs/main.rs" -o "$native"
else
  pkg=${work##*/}/prefix
  bash scripts/prove.sh "$pkg" prefix
  native="$RATTLE_ROOT/bazel-bin/$pkg/prefix"
fi
timeout 30 "$native" < "$work/texts" > "$work/native"
diff -u "$work/bend" "$work/native"

reject() {
  local name=$1 reason=$2
  shift 2
  if "${cli[@]}" "$@" --out "$work/reject-$name" > "$work/$name.log" 2>&1; then
    echo "unexpected acceptance: $name" >&2
    exit 1
  fi
  if [[ $(<"$work/$name.log") != *"$reason"* || -e "$work/reject-$name" ]]; then
    printf 'wrong rejection: %s\n%s\n' "$name" "$(<"$work/$name.log")" >&2
    exit 1
  fi
}
reject type 'expected : String' --kernel "$src/bad-type.bend"
reject scalar 'not a Unicode scalar' --kernel "$src/bad-scalar.bend"

# Swapping the arguments is well typed but invalidates the original proof.
cp "$src/LAWS.bend" "$src/PROOF.bend" "$work/"
awk '{n += sub(/^  String[.]starts_with\(s, p\)$/, "  String.starts_with(p, s)"); print}
     END {if (n != 1) exit 1}' "$src/kernel.bend" > "$work/kernel.bend"
reject swapped 'Location: LAWS.prefix_result' --kernel "$work/kernel.bend" \
  --laws "$work/LAWS.bend" --proof "$work/PROOF.bend"

# The Rust projection is outside Bend's proof. Check that a runnable suffix
# mutant, not a compilation error or a crash, is distinguished by the oracle.
mkdir "$work/mutant"
cp "$work/rs/main.rs" "$work/rs/wire.rs" "$work/mutant/"
awk '{n += gsub(/[.]starts_with\(/, ".ends_with("); print}
     END {if (!n) exit 1}' "$work/rs/kernel.rs" > "$work/mutant/kernel.rs"
rustc --edition=2021 "$work/mutant/main.rs" -o "$work/suffix"
timeout 30 "$work/suffix" < "$work/texts" > "$work/suffix.out"
status=0
diff -u "$work/bend" "$work/suffix.out" > "$work/suffix.diff" || status=$?
test "$status" -eq 1
printf 'PREFIX mode=%s answers=%s rejected=type,scalar,swapped mutant=suffix\n' \
  "$mode" "$(awk '{n+=NF} END{print n}' "$work/native")"
