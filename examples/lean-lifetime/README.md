# 16-Check Lifetime Arithmetic in Dependency-Free Lean 4.37.1

This directory is an independent Lean 4.37.1 companion formalization of the
16-check lifetime union-bound arithmetic for two bells. It depends only on
Lean's built-in `Std` library (no Mathlib, no external Lake packages, and no
network downloads).

## What is proved

1. **General finite weighted probability model** (`Lifetime/FiniteProb.lean`):
   - `FiniteProbSpace α` models an arbitrary finite duplicate-free sample space
     `outcomes : List α` (`outcomes.Nodup`) with nonnegative integer weights
     `weight : α → Nat` and strictly positive total weight
     `0 < totalWeight`.
   - `FiniteProbSpace.ofIntWeights` and `probLt_ofIntWeights` bridge directly
     from `Int`-valued weights proved nonnegative on `outcomes`.
   - `eventWeight_singleton` proves that `S.nodup` gives exact singleton weight
     `S.eventWeight (· = ω₀) = S.weight ω₀`.
   - `eventWeight_union_add_inter` proves exact inclusion-exclusion
     `w(A ∪ B) + w(A ∩ B) = w(A) + w(B)`.
   - `eventWeight_unionFin_le`, `probLe_union`, `probLe_unionFin`, and
     `probLt_unionFin` prove finite weighted union bounds for arbitrary event
     families `E : Fin n → α → Prop` and exact cross-multiplied rational caps
     `RatBound` (`num / den`, `0 < den`), **without** any independence or
     disjointness assumption.
   - `sumRatFin_const` and `sumRatFin_dyadic` prove general closed forms for
     constant and dyadic (`1 / (base * 2^r)`, `r = 1..k`) cap sums.

2. **Two-bell 16-check strict lifetime theorems** (`Lifetime/Schedule.lean`):
   - **First bell (`bell1_strict_lifetime`, `bell1_two_stage_strict_lifetime`)**:
     8 fixed looks with cap `11 / 1001` each plus 8 looks with cap
     `1 / (100 * 2^r)` for `r = 1..8` give an exact cap sum
     `88/1001 + 255/25600 = 2508055/25625600 < 1/10`
     (`25080550 < 25625600`), proving strict lifetime probability `< 1/10`
     (`S.eventWeight (union) * 10 < S.totalWeight`) on every finite weighted
     probability space without assuming independence.
   - **Second bell (`bell2_strict_lifetime`, `bell2_two_stage_strict_lifetime`)**:
     8 fixed looks with cap `1 / 1001` each plus 8 looks with cap
     `1 / (500 * 2^r)` for `r = 1..8` give an exact cap sum
     `8/1001 + 255/128000 = 1279255/128128000 < 1/100`
     (`127925500 < 128128000`), proving strict lifetime probability `< 1/100`
     (`S.eventWeight (union) * 100 < S.totalWeight`) on every finite weighted
     probability space without assuming independence.

3. **Negative control: increasing `11` to `12`** (`Lifetime/Counterexample.lean`
   and `NegativeControl.lean`):
   - With `12 / 1001` instead of `11 / 1001`, the cap sum becomes
     `96/1001 + 255/25600 = 2712855/25625600 > 1/10` (`27128550 > 25625600`).
   - `NegativeControl.lean` keeps the proof structure of `bell1_strict_lifetime`
     unchanged except `11 -> 12`; Lean rejects it specifically because
     `decide` proves `(8 * 12 * (100 * 2 ^ 8) + (2 ^ 8 - 1) * 1001) * 10 < 1 * (1001 * (100 * 2 ^ 8))`
     is `false`.
   - `Lifetime/Counterexample.lean` also proves mathematically that no proof of
     `< 1/10` can exist for `12/1001`: it constructs concrete `FiniteProbSpace (Fin 17)`
     witnesses (`cap12ExactSpace` and `cap12StrictSpace`, total weight
     `25,625,600`) satisfying every per-look cap — even strictly (`<`) — whose
     weighted union strictly exceeds `1/10` (`2712855/25625600` and
     `2712839/25625600`), proving `not_bell1_strict_lifetime_cap12` and
     `not_bell1_strict_lifetime_cap12_strict`.

4. **Axiom audit** (`Lifetime.lean`):
   - Runs `#print axioms` on all 16 core and companion theorems.
   - No `sorry`, custom `axiom`, `unsafe`, `partial`, or `native_decide` is used.
     All theorems depend only on Lean's standard core axioms (`propext`,
     `Classical.choice`, `Quot.sound`).

## Scope and honest limitations

- This is a **companion theorem** for the 16-check finite union-bound
  arithmetic, not the `b2r lean` emitter (`src/lean.ts`).
- It does **not** import AnTT proofs, Bend programs, Rattle specs, or Mathlib,
  and makes no claim of equivalence to Bend, Rust, WebAssembly, or machine code.
- It proves the implication **given** per-look probability caps in a finite
  nonnegative-integer weighted probability model. It does not prove that any
  specific application, statistical test, host runtime, or real-world data
  generating process satisfies those per-look caps.
- Continuous (uncountable) probability spaces and real-valued measures are out
  of scope here; only finite sample spaces with nonnegative integer weights
  (equivalently, finite rational-weighted distributions) are formalized.
- No simulated evidence or private data is included.

## Exact reproduction

Prerequisites: local Lean 4.37.1 (`lean-toolchain` pins
`leanprover/lean4:v4.37.1`) and Bash with `timeout`. No internet access or
downloads are required.

Run the full check script from the repository root:

```sh
timeout 180s bash examples/lean-lifetime/check.sh
```

Or run each step manually from `examples/lean-lifetime/`:

```sh
cd examples/lean-lifetime

# 1. Confirm local toolchain (4.37.1)
lean --version

# 2. Clean dependency-free build
timeout 60s lake clean
timeout 120s lake build

# 3. Inspect #print axioms for every main theorem
timeout 60s lake env lean Lifetime.lean

# 4. Run the compile-time negative control (must exit 1 on the 12/1001 bound)
timeout 60s lake env lean NegativeControl.lean
```

Expected output for step 4: exit code `1` with

```text
NegativeControl.lean:24:4: error: Tactic `decide` proved that the proposition
  (8 * 12 * (100 * 2 ^ 8) + (2 ^ 8 - 1) * 1001) * 10 < 1 * (1001 * (100 * 2 ^ 8))
is false
```
