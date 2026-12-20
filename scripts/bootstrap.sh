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
  local label=$1
  if [[ $mode == --rust ]]; then
    bun scripts/rust-view.ts "$seed/$label" "$work/$label"
    rustc --edition=2021 "$work/$label/main.rs" -o "$work/$label/backend"
    exe=$work/$label/backend
  else
    local pkg="${work##*/}/seed/$label"
    bash scripts/prove.sh "$pkg" backend
    exe="$RATTLE_ROOT/bazel-bin/$pkg/backend"
  fi
  test -x "$exe"
}
build stage0
for next in stage1 stage2; do
  stage="$seed/$next"
  mkdir -p "$stage/src" "$stage/specs"
  cp -R "$seed/stage0/proofs" "$seed/stage0/BUILD.bazel" "$seed/stage0/bend2rattle.manifest.json" "$stage/"
  cp "$seed/stage0/src/"{main,wire}.rt "$stage/src/"
  "$exe" < "$seed/kernel.fir" > "$stage/src/kernel.rt"
  "$exe" < "$seed/specs.fir" > "$stage/specs/Lib.antt"
  diff -ru "$seed/stage0" "$stage"
  echo "FIXED_POINT stage0=$next mode=$mode"
  if [[ $next == stage1 ]]; then build stage1; fi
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
