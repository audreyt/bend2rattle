#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:---rust}
case "$mode" in
  --rust) work=$(mktemp -d "${TMPDIR:-/tmp}/b2r_checkin_XXXXXXXX") ;;
  --rattle)
    : "${RATTLE_ROOT:?Set RATTLE_ROOT to the bootstrapped rattle directory}"
    [[ "$RATTLE_ROOT" == /* && -x "$RATTLE_ROOT/build/rattle" ]] || exit 2
    work=$(mktemp -d "$RATTLE_ROOT/b2r_XXXXXXXX")
    ;;
  *) exit 2 ;;
esac
echo "Artifacts: $work"
src=examples/checkin
cli=(bun src/cli.ts --compiler-lock bend-compiler.lock.json --crate-name checkin)
args=(--kernel "$src/kernel.bend" --laws "$src/LAWS.bend" --proof "$src/PROOF.bend"
      --wire "$src/wire.rt" --laws-module --out "$work/checkin")
"${cli[@]}" "${args[@]}"
"${cli[@]}" "${args[@]}" --check

# All laws must reach the target, in one file and in the same order.
awk '/^law / {sub(/:$/, "", $2); print $2}' "$src/LAWS.bend" > "$work/laws"
awk '/^pub fn / {sub(/\(\)$/, "", $3); print $3}' "$work/checkin/src/laws.rt" > "$work/targets"
diff -u "$work/laws" "$work/targets"

compiler=$(bun -e 'import {resolveCompilerCache} from "./src/loader.ts";
  console.log(resolveCompilerCache("bend-compiler.lock.json").compilerDir)')
bun --preload "$compiler/bend2/main.ts" "$src/oracle.mjs" "$work/cases" > "$work/bend"
bun scripts/rust-view.ts "$work/checkin" "$work/rs"
if [[ $mode == --rust ]]; then
  native="$work/run"
  rustc --edition=2021 "$work/rs/main.rs" -o "$native"
else
  pkg=${work##*/}/checkin
  bash scripts/prove.sh "$pkg" checkin
  native="$RATTLE_ROOT/bazel-bin/$pkg/checkin"
fi
timeout 60 "$native" < "$work/cases" > "$work/native"
diff -u "$work/bend" "$work/native"

# Mistakes a reviewer could miss: two accept too much, two ignore a real answer.
# Each still type-checks; a law rejects it.
reject() {
  local name=$1 law=$2 from=$3 to=$4
  mkdir "$work/$name"
  cp "$src/LAWS.bend" "$src/PROOF.bend" "$work/$name/"
  FROM=$from TO=$to bun -e 'const s = await Bun.file(process.argv[1]).text();
    const { FROM, TO } = process.env;
    if (s.split(FROM).length !== 2) throw new Error("mutation site not unique");
    await Bun.write(process.argv[2], s.replace(FROM, TO));' "$src/kernel.bend" "$work/$name/kernel.bend"
  if "${cli[@]}" --kernel "$work/$name/kernel.bend" --laws "$work/$name/LAWS.bend" \
      --proof "$work/$name/PROOF.bend" --out "$work/$name/out" > "$work/$name.log" 2>&1; then
    echo "unexpected acceptance: $name" >&2
    exit 1
  fi
  grep -Fq "LAWS.$law" "$work/$name.log" || { cat "$work/$name.log" >&2; exit 1; }
}
reject any_slot one_report_one_slot 'same_slot(slot_of(minute), slot)' 'True{}'
reject helper_for_all helper_cannot_answer_for_second $'case ByHelper{}:\n      match person:\n        case First{}:\n          True{}\n        case Second{}:\n          False{}' \
  $'case ByHelper{}:\n      match person:\n        case First{}:\n          True{}\n        case Second{}:\n          True{}'
reject helper_ignored helper_can_answer_for_first $'case ByHelper{}:\n      match person:\n        case First{}:\n          True{}' \
  $'case ByHelper{}:\n      match person:\n        case First{}:\n          False{}'
reject noon_ignored noon_report_counts 'Nat.is_lt(minute, 960n), Noon{},' 'Nat.is_lt(minute, 960n), Outside{},'
printf 'CHECKIN mode=%s laws=%s answers=%s rejected=any_slot,helper_for_all,helper_ignored,noon_ignored\n' \
  "$mode" "$(wc -l < "$work/laws" | tr -d ' ')" "$(wc -l < "$work/native" | tr -d ' ')"
