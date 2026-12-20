#!/usr/bin/env bash
set -euo pipefail
: "${RATTLE_ROOT:?Set RATTLE_ROOT to the bootstrapped rattle directory}"
pkg=${1:?missing package}
name=${2:?missing target}
[[ "$pkg" =~ ^b2r_[[:alnum:]]+/(seed/)?[a-z0-9_]+$ && "$name" =~ ^[a-z][a-z0-9_]*$ ]] || exit 2
cd "$RATTLE_ROOT"
test -x build/rattle
if grep -rnE '\b(unsafe|extern|axiom|axioms|unproved|proved|proves_on_build|rust_deps|cc_deps)\b' \
    "$pkg/BUILD.bazel" "$pkg/src" "$pkg/specs" "$pkg/proofs"; then
  echo "Refusing nonstandard proof inputs" >&2
  exit 1
else
  test "$?" -eq 1
fi
bazel --output_user_root="${BAZEL_USER_ROOT:-$HOME/.cache/bazel}" --batch --host_jvm_args=-Xmx2g build \
  --define checked=off --jobs=4 --local_resources=cpu=4 --local_resources=memory=12000 \
  --color=no --curses=no --noshow_progress "//$pkg:$name"
base="bazel-bin/$pkg/$name"
test -s "$base.theorem"
test ! -e "$base.verdict.axioms"
if [[ -f $pkg/src/main.rt ]]; then
  test -x "$base"
  cmp "$base" "$base.verdict"
  sha256sum "$base"
else
  test -s "$base.typing"
fi
echo "PROVED //$pkg:$name"
