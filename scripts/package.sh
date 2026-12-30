#!/usr/bin/env bash
# not Bend: drive the package manager and check the installed CLI artifacts.
# Pack the commit that is checked out, and try the package in an empty directory.
# With the Bun of package.json, a commit gives the same bytes on macOS and Linux.
set -euo pipefail
cd "$(dirname "$0")/.."
out=${1:?usage: bash scripts/package.sh OUT}
[[ "bun@$(bun --version)" == "$(bun -p 'require("./package.json").packageManager')" ]] || { echo 'use the Bun version of package.json' >&2; exit 2; }
mkdir -p "$out"
out=$(cd "$out" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/source" "$work/packed" "$work/app" "$work/home"
# The package keeps the mode of each file, and a checkout takes it from the umask.
umask 022
git -c tar.umask=022 archive HEAD | tar -x -C "$work/source"
(cd "$work/source" && bun pm pack --destination "$work/packed" > /dev/null)
package=$(ls "$work/packed")
tar -tzf "$work/packed/$package" > "$work/contents"
if grep -E '(^|/)AGENTS\.md$|\.test\.ts$|(^|/)\.senpi/' "$work/contents"; then
  echo "Development files must not be shipped" >&2
  exit 1
fi

# rustup keeps its default toolchain under HOME, so say where it is before HOME changes.
export RUSTUP_HOME="${RUSTUP_HOME:-$HOME/.rustup}"
export HOME="$work/home" XDG_CACHE_HOME="$work/home/cache"
example=$work/source/examples/transfer
args=(--structural --read-back --laws-module --crate-name transfer
  --kernel "$example/kernel.bend" --laws "$example/LAWS.bend" --proof "$example/PROOF.bend")
cd "$work/app"
echo '{ "private": true }' > package.json
bun add "$work/packed/$package" > /dev/null 2>&1
for cmd in b2r bend2rattle; do
  test -x "node_modules/.bin/$cmd"
  "node_modules/.bin/$cmd" --help > "$cmd.help"
done
cmp b2r.help bend2rattle.help
head -1 b2r.help | grep -q '^usage: b2r setup '
bun run b2r setup
bun run b2r "${args[@]}" --out installed
bun run bend2rattle "${args[@]}" --out compatibility
bun "$work/source/src/cli.ts" "${args[@]}" --out checkout
diff -r checkout installed
diff -r installed compatibility

# The release runners do not need a Rust toolchain. CI also builds the
# Wasm binary; check its installed runtime assets on every platform.
cpu=(--structural --kernel "$work/source/examples/cpu/kernel.bend" --python --out cpu)
if [[ ${B2R_PACKAGE_WASM:-0} == 1 ]]; then cpu+=(--wasm); fi
bun run b2r "${cpu[@]}"
bun run bend2rattle "${cpu[@]}" --check
test -s cpu/python/kernel.py
for asset in policy/cpu/policy.{mjs,py} wasm-{pool,fork,worker,batch}.js; do
  cmp "$work/source/src/$asset" "node_modules/bend2rattle/src/$asset"
done

cp "$work/packed/$package" "$out/"
cd "$out"
bun -e 'const [f] = process.argv.slice(1); console.log(new Bun.CryptoHasher("sha256").update(await Bun.file(f).bytes()).digest("hex") + "  " + f)' "$package" | tee SHA256SUMS
