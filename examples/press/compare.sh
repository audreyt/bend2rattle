#!/usr/bin/env bash
# Nonzero on any disagreement or failure. Equality is not permission to ship.
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
test "$#" -eq 1 && test -x "$1" || { echo 'usage: compare.sh PATH_TO_NATIVE_PRESS' >&2; exit 2; }
native=$1
scratch=$(mktemp -d "${TMPDIR:-/tmp}/rattle-compare.XXXXXXXX")
trap 'rm -f -- "$scratch/input" "$scratch/bend" "$scratch/native"; rmdir -- "$scratch"' EXIT
bun vectors.ts input > "$scratch/input"
bun vectors.ts expected > "$scratch/bend"
test -s "$scratch/input" && test -s "$scratch/bend" || exit 2
count=$(wc -l < "$scratch/input")
test "$count" -eq 60438 || exit 2
test "$count" -eq "$(wc -l < "$scratch/bend")" || exit 2
timeout 90 "$native" < "$scratch/input" > "$scratch/native"
if ! cmp -s "$scratch/bend" "$scratch/native"; then
  echo 'REJECT: missing, invalid, extra, reordered, or divergent native reply' >&2
  awk 'NR==FNR { oracle[NR]=$0; next } $0!=oracle[FNR] {print "first mismatch at row",FNR; exit}' \
      "$scratch/bend" "$scratch/native" >&2
  exit 1
fi
printf 'AGREE rows=%d send_eligible=false\n' "$count"
