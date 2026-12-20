#!/usr/bin/env bash
# Exercise the real comparator and native process; corrupt the reply in transit.
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
if [[ $# == 0 ]]; then
  case "${FAULT:?}" in
    flip) "$NATIVE" | awk 'BEGIN { OFS="\t" } NR==1 {$2=1-$2} {print}' ;;
    truncate) "$NATIVE" | tail -n +2 ;;
    duplicate) "$NATIVE" | awk 'NR==1 { print } { print }' ;;
    reorder) "$NATIVE" | awk 'NR==1 {a=$0; next} {print} NR==2 {print a}' ;;
    error) "$NATIVE"; exit 42 ;;
    *) exit 2 ;;
  esac
  exit 0
fi
export NATIVE
NATIVE=$(realpath "$1")
test -x "$NATIVE"
test -x ./negative.sh
for fault in flip truncate duplicate reorder error; do
  if result=$(FAULT=$fault bash compare.sh ./negative.sh 2>&1); then
    echo "Unexpected agreement after $fault" >&2
    exit 1
  else
    code=$?
  fi
  if [[ "$fault" == error ]]; then
    test "$code" -eq 42
  else
    test "$code" -eq 1 && [[ "$result" == *REJECT:* ]] || { echo "$result" >&2; exit 1; }
  fi
  echo "REFUSED $fault"
done

for frame in $'valid\t-1' $'valid\t9007199254740992' $'hard\t2\t0' $'finalize\t256\tA\tA' \
  $'review\tpass' $'not-an-op\t1'; do
  if timeout 5 "$NATIVE" <<< "$frame"; then
    echo "Malformed input was accepted: $frame" >&2
    exit 1
  else
    test "$?" -eq 3
  fi
done
echo 'REFUSED malformed frames'
