#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d "${TMPDIR:-/tmp}/b2r-certificates.XXXXXXXX")
trap 'rm -rf "$work"' EXIT

# Regression anchors for these particular inputs and targets. Do not derive
# the expected values from the candidate the checker is about to inspect.
boot=a81ec66386f4900476e074d994650643a6a931fc556dbc95ad83422ea183385d
higher=43e766faced1cb21a0f5e405c7a1a260a9114884868503bd931bb3d24ef98d97
example=examples/higher
for crate in backend higher; do
  if [[ $crate == backend ]]; then
    dir=boot kernel=boot/backend.bend anchor=$boot
    expected='scalar=7 projections=7 lower,source,target,compiled,render,gate,emit'
  else
    dir=$example kernel=$example/kernel.bend anchor=$higher
    expected='scalar=13 projections=14 conditioned,nested,partial,select,shadow,branch,choose,adder,plus,poly,poly_number,implies,roundtrip'
  fi
  bun src/cli.ts --compiler-lock bend-compiler.lock.json --kernel "$kernel" \
    --laws "$dir/LAWS.bend" --proof "$dir/PROOF.bend" --wire "$dir/wire.rt" \
    --crate-name "$crate" --out "$work/$crate" --validate-scalars
  report=$(bun checker/check.ts --kernel "$kernel" --out "$work/$crate" --trusted-sha256 "$anchor")
  printf '%s\n' "$report"
  [[ ${report%%$'\n'*} == "CHECKED $expected" ]]
done

reject() {
  local label=$1 expected=$2 output status
  shift 2
  if output=$(bun checker/check.ts --kernel "$example/kernel.bend" "$@" 2>&1); then
    echo "FAIL: accepted $label" >&2
    exit 1
  else
    status=$?
  fi
  if [[ $status != 1 || $output != *"$expected"* ]]; then
    printf 'FAIL: %s: %s\n' "$label" "$output" >&2
    exit 1
  fi
  printf 'REJECTED %s: %s\n' "$label" "$expected"
}

reject no-anchor 'usage:' --out "$work/higher"
mkdir -p "$work/cache/bend2"
printf 'throw new Error("must not import");\n' > "$work/cache/bend2/bend.ts"
reject unpinned 'Bend pin mismatch: bend.ts' --out "$work/higher" --trusted-sha256 "$higher" \
  --compiler-cache "$work/cache"

for attack in swapped tautology missing runtime specs collection coherent omitted-entry; do
  out="$work/$attack"
  cp -R "$work/higher" "$out"
  # Rewrite the manifest too. The original v1 only hashes inputs, so add
  # matching file hashes and a new commitment as an untrusted producer might.
  forged=$(bun -e '
    import { createHash } from "node:crypto";
    import { readFileSync, writeFileSync } from "node:fs";
    const [dir, attack] = process.argv.slice(1);
    const get = file => readFileSync(dir + "/" + file, "utf8");
    const hash = text => createHash("sha256").update(text).digest("hex");
    const src = "validation/kernel.bend", cert = "validation/equivalence.bend";
    const rt = "src/kernel.rt", spec = "specs/Lib.antt", manifest = "bend2rattle.manifest.json";
    const data = JSON.parse(get(manifest));
    function edit(file, before, after) {
      const text = get(file);
      const changed = text.replace(before, after);
      if (text === changed) throw new Error("missing mutation " + attack + ": " + file);
      writeFileSync(dir + "/" + file, changed);
    }
    switch (attack) {
      case "swapped": edit(src, "Nat.is_lt(2n), x", "Nat.is_lt(3n), x"); break;
      case "tautology": edit(cert, "K.poly_number(p0) == ir10(p0)", "K.poly_number(p0) == K.poly_number(p0)"); break;
      case "missing": edit(cert, /\nlaw check_ir13:[\s\S]*$/, ""); break;
      case "runtime": edit(rt, "(2u64 < x)", "(x < 2u64)"); break;
      case "specs": edit(spec, "poly_number x = (ltb (2) (x))", "poly_number x = (ltb (x) (2))"); break;
      case "collection": edit(rt, "0u64 == b2r_local40", "1u64 == b2r_local40"); break;
      case "coherent":
        edit(rt, "(2u64 < x)", "(x < 2u64)");
        edit(spec, "poly_number x = (ltb (2) (x))", "poly_number x = (ltb (x) (2))");
        edit(cert, "Nat.is_lt(2n, p0)", "Nat.is_lt(p0, 2n)");
        break;
      case "omitted-entry":
        edit(rt, /#\[total\]\npub fn roundtrip\([^]*?\n\}\n\n/, "");
        edit(spec, /abbrev pub roundtrip [^\n]+\nroundtrip [^\n]+\n\n/, "");
        edit(cert, /def ir13\([^]*?\n\n/, "");
        edit(cert, /\nlaw check_ir13:[\s\S]*$/, "");
        data.runtime_defs = data.runtime_defs.filter(d => d.bend_name !== "roundtrip");
        break;
      default: throw new Error(attack);
    }
    data.files = Object.fromEntries([src, rt, spec, cert].map(f => [f, hash(get(f))]));
    data.inputs["kernel.bend"] = data.files[src];
    data.commitment = hash(["bend2rattle-scalar-v1", data.files[src], data.files[rt], data.files[spec], ""].join("\n"));
    writeFileSync(dir + "/" + manifest, JSON.stringify(data));
    console.log(data.commitment);
  ' "$out" "$attack")
  case "$attack" in
    swapped) reason='source copy mismatch' ;;
    tautology|missing) reason='certificate differs from reconstructed obligations' ;;
    *) reason='trusted commitment mismatch' ;;
  esac
  reject "$attack" "$reason" --out "$out" --trusted-sha256 "$higher"
  # Test deeper guards even if a reviewer explicitly authorized bad targets.
  case "$attack" in
    runtime|specs) deeper='AnTT equation mismatch: poly_number' ;;
    coherent) deeper='Location: check_ir10' ;;
    omitted-entry) deeper='missing runtime scalar roundtrip' ;;
    *) continue ;;
  esac
  reject "$attack/reanchored" "$deeper" --out "$out" --trusted-sha256 "$forged"
done
echo 'PASS independent scalar certificates'
