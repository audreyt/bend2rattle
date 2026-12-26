#!/usr/bin/env bash
set -euo pipefail

dir="$(cd "$(dirname "$0")" && pwd)"
cd "$dir"

work="$(mktemp -d "$dir/.check_XXXXXXXX")"
trap 'rm -rf "$work"' EXIT

echo "=== Toolchain ==="
lean_ver="$(timeout 15s lean --version)"
lake_ver="$(timeout 15s lake --version)"
echo "$lean_ver"
echo "$lake_ver"
grep -Fq 'version 4.37.1' <<< "$lean_ver"

echo "=== Dependency check (no external packages / no Mathlib) ==="
grep -Fq '"packages": []' lake-manifest.json
if grep -Eq '^\s*\[\[require\]\]|^\s*require\b' lakefile.toml; then
  echo "Unexpected external dependency in lakefile.toml" >&2
  exit 1
fi

echo "=== Source hygiene check (no holes, custom axioms, native_decide, unsafe, partial) ==="
lean_files=(
  Lifetime.lean
  Lifetime/FiniteProb.lean
  Lifetime/Schedule.lean
  Lifetime/Counterexample.lean
  NegativeControl.lean
)
if grep -En '\b(sorry|sorryAx|admit|native_decide)\b|^[[:space:]]*(axiom|unsafe|partial)\b' "${lean_files[@]}"; then
  echo "Forbidden construct found in Lean sources" >&2
  exit 1
fi

echo "=== Clean dependency-free build ==="
timeout 60s lake clean
timeout 120s lake build >"$work/build.out" 2>"$work/build.err"
cat "$work/build.out"
if [[ -s "$work/build.err" ]]; then
  cat "$work/build.err" >&2
  echo "Unexpected stderr output during lake build" >&2
  exit 1
fi
if grep -Eiq '\bwarning:' "$work/build.out"; then
  echo "Unexpected warning during lake build" >&2
  exit 1
fi

echo "=== Axiom audit (#print axioms) ==="
timeout 60s lake env lean Lifetime.lean >"$work/axioms.out" 2>"$work/axioms.err"
cat "$work/axioms.out"
if [[ -s "$work/axioms.err" ]]; then
  cat "$work/axioms.err" >&2
  echo "Unexpected stderr output during Lifetime.lean check" >&2
  exit 1
fi

expected_theorems=(
  Lifetime.eventWeight_singleton
  Lifetime.eventWeight_union_add_inter
  Lifetime.eventWeight_unionFin_le
  Lifetime.eventWeight_unionFin_disjoint
  Lifetime.probLe_union
  Lifetime.probLe_unionFin
  Lifetime.probLt_unionFin
  Lifetime.probLt_ofIntWeights
  Lifetime.bell1_strict_lifetime
  Lifetime.bell2_strict_lifetime
  Lifetime.bell1_two_stage_strict_lifetime
  Lifetime.bell2_two_stage_strict_lifetime
  Lifetime.bell1_cap12_sum_not_lt_oneTenth
  Lifetime.cap12Exact_union_eq_sum
  Lifetime.not_bell1_strict_lifetime_cap12
  Lifetime.not_bell1_strict_lifetime_cap12_strict
)

for thm in "${expected_theorems[@]}"; do
  line="$(grep -F "'$thm'" "$work/axioms.out" || true)"
  if [[ -z "$line" ]]; then
    echo "Missing #print axioms output for $thm" >&2
    exit 1
  fi
  # Every axiom line must either report no axioms or only standard Lean core axioms.
  if grep -Eq 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' <<< "$line"; then
    echo "Disallowed axiom in $line" >&2
    exit 1
  fi
  if ! grep -Eq "does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$" <<< "$line"; then
    echo "Unexpected axiom set in: $line" >&2
    exit 1
  fi
done

echo "=== Negative control 1: NegativeControl.lean (11 -> 12 must fail on the bound) ==="
if timeout 60s lake env lean NegativeControl.lean >"$work/neg.out" 2>"$work/neg.err"; then
  echo "ERROR: NegativeControl.lean unexpectedly succeeded!" >&2
  exit 1
else
  neg_status=$?
fi
cat "$work/neg.out" "$work/neg.err"
[[ "$neg_status" -eq 1 ]]
grep -Fq 'Tactic `decide` proved that the proposition' "$work/neg.out" "$work/neg.err"
grep -Fq '(8 * 12 * (100 * 2 ^ 8) + (2 ^ 8 - 1) * 1001) * 10 < 1 * (1001 * (100 * 2 ^ 8))' "$work/neg.out" "$work/neg.err"
grep -Fq 'is false' "$work/neg.out" "$work/neg.err"

echo "=== Negative control 2: Mutating 11 -> 12 across a copy of Lifetime/Schedule.lean ==="
sed 's/ 11 / 12 /g' Lifetime/Schedule.lean >"$work/Schedule_cap12.lean"
if diff -q Lifetime/Schedule.lean "$work/Schedule_cap12.lean" >/dev/null; then
  echo "ERROR: Mutation did not change Lifetime/Schedule.lean!" >&2
  exit 1
fi
if timeout 60s lake env lean "$work/Schedule_cap12.lean" >"$work/mut.out" 2>"$work/mut.err"; then
  echo "ERROR: Mutated Schedule_cap12.lean unexpectedly succeeded!" >&2
  exit 1
else
  mut_status=$?
fi
cat "$work/mut.out" "$work/mut.err"
[[ "$mut_status" -eq 1 ]]
grep -Fq 'Tactic `decide` proved that the proposition' "$work/mut.out" "$work/mut.err"
grep -Fq '(8 * 12 * (100 * 2 ^ 8) + (2 ^ 8 - 1) * 1001) * 10 < 1 * (1001 * (100 * 2 ^ 8))' "$work/mut.out" "$work/mut.err"
grep -Fq 'is false' "$work/mut.out" "$work/mut.err"
if grep -Eq 'maximum recursion depth|type mismatch|unknown identifier' "$work/mut.out" "$work/mut.err"; then
  echo "ERROR: Unexpected non-bound error in mutated Schedule_cap12.lean!" >&2
  exit 1
fi

echo "=== All checks passed ==="
