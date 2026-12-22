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
# The README quotes one law as it is generated.
bun -e 'const [readme, laws] = await Promise.all(process.argv.slice(1).map((f) => Bun.file(f).text()));
  const quoted = [...readme.matchAll(/```rust\n([\s\S]*?)```/g)].map((m) => m[1]).filter((q) => q.includes("#[total]"));
  if (quoted.length !== 1 || !laws.includes(quoted[0])) throw new Error("README quotes a law that is no longer generated");' \
  README.md "$work/checkin/src/laws.rt"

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

# Mistakes a reviewer could miss: five accept too much, three ignore a real answer.
# Each still type-checks. Check it against one law at a time, so that the law
# named here is the one that rejects it.
reject() {
  local name=$1 law=$2 from=$3 to=$4
  mkdir "$work/$name"
  FROM=$from TO=$to LAW=$law bun -e '
    const [src, out] = process.argv.slice(1);
    const { FROM, TO, LAW } = process.env;
    const read = (f) => Bun.file(`${src}/${f}`).text();
    const only = (text, start) => {
      const [head, ...blocks] = text.split(new RegExp(`\\n(?=${start})`));
      const kept = blocks.filter((b) => new RegExp(`^${start}${LAW}\\b`).test(b));
      if (kept.length !== 1) throw new Error(`no single ${start}${LAW}`);
      return [head, ...kept].join("\n");
    };
    const kernel = await read("kernel.bend");
    if (kernel.split(FROM).length !== 2) throw new Error("mutation site not unique");
    await Bun.write(`${out}/kernel.bend`, kernel);
    await Bun.write(`${out}/mutant.bend`, kernel.replace(FROM, TO));
    await Bun.write(`${out}/LAWS.bend`, only(await read("LAWS.bend"), "law "));
    await Bun.write(`${out}/PROOF.bend`, only(await read("PROOF.bend"), "def L\\."));
  ' "$src" "$work/$name"
  local one=(--kernel "$work/$name/kernel.bend" --laws "$work/$name/LAWS.bend" --proof "$work/$name/PROOF.bend")
  "${cli[@]}" "${one[@]}" --out "$work/$name/control" > /dev/null
  cp "$work/$name/mutant.bend" "$work/$name/kernel.bend"
  if "${cli[@]}" "${one[@]}" --out "$work/$name/out" > "$work/$name.log" 2>&1; then
    echo "unexpected acceptance: $name" >&2
    exit 1
  fi
  grep -Fxq "Location: L.$law" "$work/$name.log" || { cat "$work/$name.log" >&2; exit 1; }
}
reject any_slot one_report_one_slot 'same_slot(slot_of(minute), slot)' 'True{}'
reject any_day report_from_another_day_never_counts 'Nat.is_eq(sent, today)' 'True{}'
reject above_one impossible_probability_is_unclear 'Nat.is_le(thousandths, 1000n)' 'True{}'
reject night_as_evening after_midnight_has_no_slot 'Nat.is_lt(minute, 60n), Outside{},' 'Nat.is_lt(minute, 60n), Evening{},'
reject gap_in_morning morning_is_0100_to_0859 'Nat.is_lt(minute, 540n), Morning{},' \
  'Nat.is_lt(minute, 540n), Bool.pick(Slot, Nat.is_eq(minute, 300n), Outside{}, Morning{}),'
reject helper_for_all helper_cannot_answer_for_second $'case ByHelper{}:\n      match person:\n        case First{}:\n          True{}\n        case Second{}:\n          False{}' \
  $'case ByHelper{}:\n      match person:\n        case First{}:\n          True{}\n        case Second{}:\n          True{}'
reject helper_ignored helper_can_answer_for_first $'case ByHelper{}:\n      match person:\n        case First{}:\n          True{}' \
  $'case ByHelper{}:\n      match person:\n        case First{}:\n          False{}'
reject noon_ignored noon_report_counts 'Nat.is_lt(minute, 960n), Noon{},' 'Nat.is_lt(minute, 960n), Outside{},'
printf 'CHECKIN mode=%s laws=%s answers=%s rejected=any_slot,any_day,above_one,night_as_evening,gap_in_morning,helper_for_all,helper_ignored,noon_ignored\n' \
  "$mode" "$(wc -l < "$work/laws" | tr -d ' ')" "$(wc -l < "$work/native" | tr -d ' ')"
