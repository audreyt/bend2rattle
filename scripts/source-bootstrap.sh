#!/usr/bin/env bash
# A second fixed point: a source-to-source compiler reading its own .bend,
# not the postorder instructions of the verified emitter experiment.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:---rust}
case "$mode" in
  --rust) work=$(mktemp -d "${TMPDIR:-/tmp}/b2r_src_XXXXXXXX") ;;
  --rattle)
    : "${RATTLE_ROOT:?Set RATTLE_ROOT to the bootstrapped rattle directory}"
    [[ "$RATTLE_ROOT" == /* && -x "$RATTLE_ROOT/build/rattle" ]] || exit 2
    work=$(mktemp -d "$RATTLE_ROOT/b2r_XXXXXXXX")
    ;;
  *) exit 2 ;;
esac
echo "Artifacts: $work"
src=boot/source
if [[ -n ${2:-} ]]; then
  checked=$2
else
  checked=$work/checked
  bun scripts/seed.ts "$checked"
fi
options=(--kernel "$src/compiler.bend" --compiler-lock bend-compiler.lock.json
         --wire "$src/wire.rt" --crate-name compiler --out "$work/seed")
bun src/cli.ts "${options[@]}"
bun src/cli.ts "${options[@]}" --check
compiler=$(bun -e 'import {resolveCompilerCache} from "./src/loader.ts";
  console.log(resolveCompilerCache("bend-compiler.lock.json").compilerDir)')
for unit in compiler sample; do
  bun --preload "$compiler/bend2/main.ts" "$src/reference.mjs" \
    < "$src/$unit.bend" > "$work/$unit.reference.rt"
done
bun --preload "$compiler/bend2/main.ts" "$src/reference.mjs" \
  < boot/backend.bend > "$work/emitter.reference.rt"
# Check the challenge source itself before feeding it to the new compiler.
bun scripts/dump-ir.ts "$src/sample.bend" > "$work/sample.ir"
build() {
  local stage=$1
  if [[ $mode == --rust ]]; then
    bun scripts/rust-view.ts "$work/$stage" "$work/$stage-rs"
    (cd "$work/$stage-rs" && rustc --edition=2021 --crate-name compiler main.rs -o native)
    exe="$work/$stage-rs/native"
  else
    local pkg="${work##*/}/$stage"
    bash scripts/prove.sh "$pkg" compiler
    exe="$RATTLE_ROOT/bazel-bin/$pkg/compiler"
  fi
  test -x "$exe"
}
prepare() {
  mkdir -p "$work/$1"/{src,proofs,specs}
  cp "$work/seed/BUILD.bazel" "$work/$1/"
  cp "$work/seed/src/"{main,wire}.rt "$work/$1/src/"
}
build seed
for stage in stage1 stage2 stage3; do
  prepare "$stage"
  "$exe" < "$src/compiler.bend" > "$work/$stage/src/kernel.rt"
  "$exe" < "$src/sample.bend" > "$work/$stage.sample.rt"
  "$exe" < boot/backend.bend > "$work/$stage.emitter.rt"
  cmp "$work/compiler.reference.rt" "$work/$stage/src/kernel.rt"
  cmp "$work/sample.reference.rt" "$work/$stage.sample.rt"
  cmp "$work/emitter.reference.rt" "$work/$stage.emitter.rt"
  build "$stage"
  echo "SOURCE_MATCH $stage compiler+sample+emitter"
done
if [[ $mode == --rust ]]; then
  cmp "$work/stage2-rs/native" "$work/stage3-rs/native"
  echo 'SOURCE_BINARY_MATCH stage2=stage3'
fi
native_compiler=$exe
# Only this handoff uses FIR. The source compiler above gets no template
# input, AST, pretranslated definitions or copies of its own target code.
prepare emitter
"$exe" < boot/backend.bend > "$work/emitter/src/kernel.rt"
cmp "$work/emitter.reference.rt" "$work/emitter/src/kernel.rt"
cp "$checked/wire.rt" "$work/emitter/src/wire.rt"
build emitter
"$exe" < "$checked/kernel.fir" > "$work/rebuilt.rt"
"$exe" < "$checked/specs.fir" > "$work/rebuilt.antt"
cmp "$checked/stage0/src/kernel.rt" "$work/rebuilt.rt"
cmp "$checked/stage0/specs/Lib.antt" "$work/rebuilt.antt"
echo 'SOURCE_CROSS_MATCH kernel.rt+Lib.antt'
mkdir -p "$work/certificate/src" "$work/certificate/specs"
cp "$work/rebuilt.rt" "$work/certificate/src/kernel.rt"
cp "$work/rebuilt.antt" "$work/certificate/specs/Lib.antt"
cp -R "$checked/validation" "$work/certificate/"
bun checker/check.ts --kernel boot/backend.bend --out "$work/certificate" \
  --trusted-sha256 a81ec66386f4900476e074d994650643a6a931fc556dbc95ad83422ea183385d
exe=$native_compiler
if printf 'def dangling() -> String:\n  "open\n' | "$exe" > "$work/rejected"; then
  exit 1
else
  test "$?" -eq 3 && test ! -s "$work/rejected" || exit 1
fi
prepare sample
"$exe" < "$src/sample.bend" > "$work/sample/src/kernel.rt"
cmp "$work/sample.reference.rt" "$work/sample/src/kernel.rt"
# Swap two operands without changing types. A canned output or an emitter
# ignoring its input would fail this check.
awk '/String[.]append[(]a, String[.]append[(]/ {
  sub(/append[(]a,/, "append(b,"); sub(/, b[)][)]$/, ", a))"); found++
} {print} END {if (found != 1) exit 1}' "$src/sample.bend" > "$work/mutated.bend"
bun scripts/dump-ir.ts "$work/mutated.bend" > "$work/mutated.ir"
prepare mutant
"$exe" < "$work/mutated.bend" > "$work/mutant/src/kernel.rt"
if cmp -s "$work/mutant/src/kernel.rt" "$work/sample.reference.rt"; then exit 1; else test "$?" -eq 1; fi
build mutant
printf 'lambda\n' | "$exe" > "$work/mutant.actual"
printf '%s' 'lambda : case, def(+): "臺灣" : case, def(+): "臺灣"' > "$work/mutant.expected"
cmp "$work/mutant.expected" "$work/mutant.actual"
echo 'SOURCE_MUTATION reordered=1'
build sample
printf 'lambda\n' | "$exe" > "$work/actual"
printf '%s' 'case, def(+): "臺灣" : lambdacase, def(+): "臺灣" : ' > "$work/expected"
cmp "$work/expected" "$work/actual"
echo "SOURCE_BOOTSTRAP PASS mode=$mode stages=3 malformed=1 native_challenge=1"
