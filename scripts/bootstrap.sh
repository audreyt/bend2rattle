#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:---rust}
case "$mode" in
  --rust) work=$(mktemp -d "${TMPDIR:-/tmp}/b2r.XXXXXXXX") ;;
  --rattle)
    : "${RATTLE_ROOT:?Set RATTLE_ROOT to the bootstrapped rattle directory}"
    [[ "$RATTLE_ROOT" == /* && -x "$RATTLE_ROOT/build/rattle" ]] || exit 2
    work=$(mktemp -d "$RATTLE_ROOT/b2r_XXXXXXXX")
    ;;
  *) echo 'usage: bash scripts/bootstrap.sh [--rust|--rattle]' >&2; exit 2 ;;
esac
echo "Artifacts: $work"
bun scripts/seed.ts "$work/seed"
seed=$work/seed
build() {
  local label=$1 target=$2
  if [[ $mode == --rust ]]; then
    bun scripts/rust-view.ts "$seed/$label" "$work/$label"
    rustc --edition=2021 "$work/$label/main.rs" -o "$work/$label/$target"
    exe=$work/$label/$target
  else
    local pkg="${work##*/}/seed/$label"
    bash scripts/prove.sh "$pkg" "$target"
    exe="$RATTLE_ROOT/bazel-bin/$pkg/$target"
  fi
  test -x "$exe"
}
rebuild() {
  local reference=$1 tapes=$2 out=$3
  mkdir -p "$out/src" "$out/specs"
  cp -R "$reference/proofs" "$reference/BUILD.bazel" "$reference/bend2rattle.manifest.json" "$out/"
  cp "$reference/src/"{main,wire}.rt "$out/src/"
  if [[ -d "$reference/validation" ]]; then cp -R "$reference/validation" "$out/"; fi
  "$exe" < "$tapes/kernel.fir" > "$out/src/kernel.rt"
  "$exe" < "$tapes/specs.fir" > "$out/specs/Lib.antt"
  diff -ru "$reference" "$out"
}
build stage0 backend
bun scripts/challenge.ts "$work/challenge"
for next in stage1 stage2; do
  rebuild "$seed/stage0" "$seed" "$seed/$next"
  rebuild "$work/challenge/reference" "$work/challenge" "$seed/check_$next"
  echo "FIXED_POINT stage0=$next mode=$mode"
  if [[ $next == stage1 ]]; then build stage1 backend; fi
done
for invalid in 'atom\tx\n' 'LogicAnd\t\nend\n' 'unknown\t\nend\n' 'atom\tx\natom\ty\nend\n' 'atom\tx\nend\nend\n'; do
  if printf '%b' "$invalid" | "$exe" > "$work/invalid"; then exit 1; else status=$?; fi
  [[ $status == 3 || $status == 4 ]] && [[ ! -s $work/invalid ]] || exit 1
done
mutate() {
  awk -v old="$1" -v new="$2" 'BEGIN{FS=OFS="\t"} $1==old && !changed {$1=new; changed=1}
    {print} END{if(!changed) exit 1}' "$seed/kernel.fir" | "$exe" > "$work/$1.rt"
  if cmp -s "$work/$1.rt" "$seed/stage0/src/kernel.rt"; then exit 1; else test "$?" -eq 1; fi
}
mutate LogicAnd LogicOr
mutate EqualTo SArrow
echo 'REJECTED malformed=5 operator_mutation=1 contract_mutation=1'
build check_stage2 brackets
printf '%s\n' '' 'Bend' '臺灣' 'x「y」' > "$work/input"
printf '%s\n' '<[]>' '「『』」' '<[Bend]>' '「『Bend』」' '<[臺灣]>' '「『臺灣』」' '<[x「y」]>' '「『x「y」』」' > "$work/expected"
"$exe" < "$work/input" > "$work/actual"
diff -u "$work/expected" "$work/actual"
echo 'CHALLENGE stages=2 contracts=2 answers=8'
bash scripts/source-bootstrap.sh "$mode" "$seed"
