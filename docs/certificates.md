# Checking a scalar translation independently

`checker/check.ts` is a separate Bun entry point. It consumes the existing
`--validate-scalars` output, not the translator or its IR. It does not run
the crate, read the producer's manifest, or rely on a `VALIDATED` message.
It needs **both** a trusted original Bend file and a trusted commitment to
that source and the two target files. No verify-and-accept-new-hash mode exists.

## Reproduce the checks

Use the repository's Bun version and an already populated Bend cache (see
[setup](../README.md#run-locally)). From the trusted repository root:

```sh
bun check --no-script checker
bash scripts/certificates.sh
```

The script invokes the current CLI on `boot/backend.bend` and
`examples/higher/kernel.bend` with their laws, proofs and wire. It checks
the resulting directories against fixed regression commitments, then
mutates private copies, including the manifest. It tests missing trust,
an impostor checker, substituted source, a reflexive law, a missing proof,
changed runtime and spec equations, a changed list function, and a removed
entry. One control deliberately authorizes targets with the operands of
`poly_number` reversed in both languages and in the Bend projection.
The reconstructed script now matches but Bend rejects `check_ir10`.
The script deletes its own temporary directory on exit.

For example, to retain a crate and check it separately:

```sh
out=$(mktemp -d)
bun src/cli.ts --compiler-lock bend-compiler.lock.json \
  --kernel examples/higher/kernel.bend --laws examples/higher/LAWS.bend \
  --proof examples/higher/PROOF.bend --wire examples/higher/wire.rt \
  --crate-name higher --validate-scalars --out "$out"
bun checker/check.ts --kernel examples/higher/kernel.bend --out "$out" \
  --trusted-sha256 c59c5f949f9eec0f32e97dffb13cd9264dc17c07fd499706a7228aa1daac99bf
```

Success exits zero and names the checked source entries, number of runtime
projections, excluded local definitions and commitment. `higher` has 13
pointwise proofs and 14 projections: `twice~0` is a specialized helper used
by `roundtrip`, not a separate source theorem. `boot` has seven proofs and
seven projections. `translate` is a higher-order helper, not a runtime entry.
Failures exit nonzero. Use fresh output directories. The checker expects
`validation/` directly in `--out`, not a separate bootstrap seed directory.

## Trust and commitments

Use an independently reviewed reference or an authenticated approval from
someone you trust. **Do not hash an untrusted candidate and pass that value
back as its authorization.** A producer can update every digest in its own
manifest. A commitment records identity, not correctness or authorship.
The example anchors are regression baselines, not Rattle proof verdicts.

For a new reference the reviewer can calculate the commitment as follows
on the trusted machine. `original` names the original source, never the
producer's `validation/kernel.bend`. `reference` is the approved crate.

```sh
bun -e '
  import { createHash } from "node:crypto";
  import { readFileSync } from "node:fs";
  const hash = bytes => createHash("sha256").update(bytes).digest("hex");
  const digests = process.argv.slice(1).map(path => hash(readFileSync(path)));
  console.log(hash(["bend2rattle-scalar-v1", ...digests, ""].join("\n")));
' "$original" "$reference/src/kernel.rt" "$reference/specs/Lib.antt"
```

The outer SHA-256 covers the domain line and the three lowercase hex
digests in that order, each terminated by LF. All inner hashes cover raw
bytes. Communicate this value outside the candidate. Pass it as
`--trusted-sha256 HEX` along with `--kernel ORIGINAL --out CANDIDATE`.
Even whitespace or a contract change needs a new approval. The proof is
not part of the commitment: it must match an independently reconstructed
script byte for byte and pass the pinned checker.

The trusted computing base includes this checker, Bun and its environment,
the original source, the review of the targets, and Bend 2.0.41 at
`4196f030447ad669a56a6fefa061203d8d0c1d5b`. The checker pins the bytes of
`bend2/bend.ts` and `bend2/base.bend` directly and stages only those
verified bytes in a fresh directory before import. By default it looks
under `${XDG_CACHE_HOME:-$HOME/.cache}/bend2rattle/<lock-sha256>`; pass
`--compiler-cache DIR` to select another directory containing `bend2/`.
It does not download missing files. Start from a trusted working directory
with trusted runtime configuration and private temporary storage. Keep
inputs stable and protect the checked bytes through use. This is not a
sandbox for hostile source code, concurrent writers or resource exhaustion.

## What is independently reconstructed

1. Compare `validation/kernel.bend` with the user's original bytes.
   Check the original alone with Base, then enumerate scalar signatures
   from Bend's checked module. Follow curried result arrows and distinguish
   concrete template instances from source obligations. No inventory or
   count from the output determines which source obligations are required.
2. Locate each required function in `src/kernel.rt`, check its signature
   and `def_eq` link, and parse its body in target order. Each expression
   yields both a Bend operand and an expected `specs/Lib.antt` equation.
   String literals are linked by their UTF-8 byte lists. Require the AnTT
   scalar signatures and equations to match.
3. Rebuild the canonical projections, quantified equalities, enumerated
   Boolean and enum proof cases (up to 256 combinations), and reflexivity
   steps. Calls must use reconstructed functions, not the original as a
   shortcut. Compare the entire `validation/equivalence.bend`, then load
   it with the original in a fresh book. Require exactly the intended
   imports, completed definitions, no unsafe or foreign definitions outside
   Base, no holes or open laws, and successful Bend checking.

## Limits

This is a conservative decoder of the generated syntax, not a general
Rattle or AnTT parser. It targets simple lowercase scalar names, `Bool`,
`Nat`, `String`, payload-free enums, generated calls, branches and matches,
Boolean operators, natural addition/comparisons and the generated string
append pattern. Valid translations outside this fragment (including other
primitives, renamings or changed formatting) may be rejected. Use a
self-contained kernel importing only Base. Lists, options, payloads,
open callbacks and type-level helpers have no pointwise proof here.

The checker relies on the trusted commitment for surrounding syntax,
binding context, prelude, model declarations, non-scalar code, contracts
other than the checked links, and any target details it does not derive.
It does not establish runtime typing, overflow or termination bounds,
string representation correctness, or the semantics of Rust, Rattle,
AnTT or their tools. It does not verify separate source laws or authenticate
`wire.rt`, other crate files, build rules, the manifest or binaries. Never
execute a submitted crate solely because this check succeeded.
