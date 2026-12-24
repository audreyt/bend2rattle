#!/usr/bin/env bash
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

export HOME="$work/home" XDG_CACHE_HOME="$work/home/cache"
example=$work/source/examples/transfer
args=(--structural --read-back --laws-module --crate-name transfer
  --kernel "$example/kernel.bend" --laws "$example/LAWS.bend" --proof "$example/PROOF.bend")
cd "$work/app"
echo '{ "private": true }' > package.json
bun add "$work/packed/$package" > /dev/null 2>&1
bun run bend2rattle setup
bun run bend2rattle "${args[@]}" --out installed
bun "$work/source/src/cli.ts" "${args[@]}" --out checkout
diff -r checkout installed

cp "$work/packed/$package" "$out/"
cd "$out"
bun -e 'const [f] = process.argv.slice(1); console.log(`${new Bun.CryptoHasher("sha256").update(await Bun.file(f).bytes()).digest("hex")}  ${f}`)' "$package" | tee SHA256SUMS
