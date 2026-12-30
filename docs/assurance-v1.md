# `b2r verify` JSON contract

Use this interface to consume a verification run from another program. For
the command-line options and runnable examples, see [Verify one rule](verify.md).
[`src/verify_report.ts`](../src/verify_report.ts) exports the wire types
`AssuranceV1` and `AssuranceRefusalV1`. They describe JSON, not a runtime
validator for files from third parties.

## Streams and exit codes

| Exit | stdout | stderr |
| --- | --- | --- |
| `0` | One `b2r-assurance-v1` JSON object, or a human summary if `--receipt` was used | No refusal |
| `1` | No success record | One `b2r-assurance-refusal-v1` JSON line for a failed check or output operation |
| `2` | No success record | One `b2r-assurance-refusal-v1` JSON line for a usage refusal |

`--help` alone prints human help and exits `0`. With `--receipt NEW.json`,
read JSON from that file **only after exit `0`**. The command does not
overwrite an existing file. An already occupied destination is a usage
refusal; if another writer takes the path during verification, it is an
output failure. Both use `kind: "receipt-exists"` but have different stages.
An older file at that path never certifies the current run.

## Success (`AssuranceV1`)

Require `format: "b2r-assurance-v1"` and `status: "passed"`. The sections
answer different questions:

| Fields | Meaning |
| --- | --- |
| `version`, `locks` | Producer version and SHA-256 of the Bend and AnTT lockfiles. |
| `reuse` | Absent on fresh runs. A hit in an explicitly trusted local cache adds `{ "reused": true, "verifiedAt": "<original UTC timestamp>", "key": "<SHA-256>" }`. This is prior evidence, not a fresh proof. Reject this field when a fresh run is required. |
| `translation` | Kernel label and crate name, the Bend input graph (`bendInputs`), explicit kernel and optional laws identities (`sourceInputs`), and the hashes of generated files that matched a fresh translation (`files`). The latter does not contain `wasm/index.wasm`. With Wasm, the manifest has the digest of that file, so the hash of `bend2rattle.manifest.json` depends on `rustc` since 0.8.0. |
| `requireCore`, `readBack`, `omittedGenerics` | Policy, equation counts, function/law attribution (`core` or `reader`), fallback and expansion records, and templates not instantiated. |
| `sourceProof`, `antt`, `coverage` | Bend source-proof status, standalone AnTT results and trust, and one row per Bend law. A coverage row identifies a generated proof or an explicit client binding; do not add the separate client theorem count to measure law coverage. |
| `clients`, `clientsManifestSha256` | Listed modules, their file hashes and declaration inventories, plus the hash of the exact `clients.json` bytes. Without `--clients` these are `[]` and `null`. |
| `mutations` | `null` if not requested; otherwise the mutation-plan digest and results. A `rejection` and its concrete `witness` are distinct from `refuted` declarations. Optional `rejected`, `notFound` and `blocked` arrays describe collateral outcomes, not extra refutations. A `blockedBy` reference identifies the file and theorem of a rejected binding. |
| `comparison` | `null` if not requested; otherwise the cases-file digest and the ordered cases with expected and observed answers and backend labels. `argTypes` and `resultType` identify the scalar types on new runs. With the optional [Python backend](python.md), expect `python` and `pythonBackend` (implementation and version) on each row. Preserve [F32 bit objects](typed-comparison.md) including negative zero. Do not coerce strings, numbers or Booleans. |
| `wasm`, `rattle`, `binaryEquivalence` | `wasm` is `{ "binary": "not-requested" }` or has the SHA-256 of the tested binary and its export boundary. `gpuExecution` is `not-tested` when Wasm is present. `rattle` is `not-run`; `binaryEquivalence` is `not-proved`. |

With `--compare-harness`, `comparison.harness` contains the supplied
`path`, its `sha256`, the tested `kernelSha256`, the probe's `bendInputs`,
the generated text `files` and `wasmSha256`. The top-level `wasm` describes
that tested binary; `translation`, `coverage` and `antt` still describe
the original kernel and laws. A mutation's `witness.harness` records the
same probe digest and the changed kernel and build digests. Without a
harness these optional objects are absent.

Digests are lowercase hexadecimal SHA-256 of file bytes. `sourceInputs`
labels preserve the spelling supplied to the command (or the selected
sibling laws path); they are not portable absolute identities. `bendInputs`
uses source-graph keys rather than command-line path spellings. Compare
digests, not path text, when matching bytes. Generated file keys are
crate-relative paths with `/` separators. Example comparison excerpt
(illustrative digest, other receipt fields omitted):

```json
{
  "comparison": {
    "casesSha256": "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
    "results": [
      {
        "fn": "keep", "args": [7], "expected": 7,
        "native": 7, "rust": 7, "wasm": 7,
        "nativeBackend": "bend-c", "rustBackend": "rustc-projection",
        "wasmBackend": "wasm/index.wasm"
      }
    ]
  }
}
```

This is a local record, not a signed attestation or a guarantee against a
hostile host. AnTT proves the generated mathematical definitions in its
recorded trust context. Agreement on cases is finite execution evidence,
not proof about a deployed binary, all inputs, or GPU execution.

## Refusals (`AssuranceRefusalV1`)

Route on `stage` and `kind`, not `reason`. The latter remains human text.
For example, `b2r verify rule.bend` returns exit `2` and a line like:

```json
{"format":"b2r-assurance-refusal-v1","status":"refused","stage":"usage","kind":"missing-proof","reason":"verify requires --proof antt."}
```

| Stage | What a consumer can use |
| --- | --- |
| `usage` | Option-specific kinds such as `missing-proof`, `invalid-targets`, `missing-value`, or `receipt-exists`. |
| `workspace`, `translation`, `receipt` | Workspace/translation/output failure kinds, including the exclusive-write `receipt-exists`. |
| `read-back` | `read-back-refused` includes typed `readBack` counts and attribution, and the legacy `unread`, `outside`, `fallback`, `readerFunctions` and `readerLaws` fields. |
| `antt` | When the prover returned a result, `antt` contains `exitCode`, `spec`, `source`, `trust`, `laws` and `theorems`. Declaration rows retain `status` and any `detail` or structured `diagnostic` from the prover. Each row adds a human `reason` (`null` for proved declarations). A file-level failure can have `declName: ""`; an early stop may have no declaration rows. `antt-error` means the prover threw without a result. |
| `clients` | `clients-invalid` means the client inputs could not be prepared. `client-inventory-mismatch` includes the AnTT result that failed the exact inventory audit. |
| `comparison` | `comparison-mismatch` includes the one-based `caseNumber` and `result` with the input and four values. `comparison-target-error` includes `target`. Other errors use `comparison-failed`. |
| `mutations` | `mutation-witness-mismatch` and `mutation-target-error` are the corresponding witness failures; `mutation-read-back-refused` includes the read-back fields. Other trial or plan errors use `mutation-failed`. |
| `integrity` | `artifact-changed` identifies the category in `artifact` and, when available, the affected `path`; `recheck-failed` means the final recheck could not complete. |

A comparison mismatch might look like:

```json
{"format":"b2r-assurance-refusal-v1","status":"refused","stage":"comparison","kind":"comparison-mismatch","reason":"Case 1 mismatch","caseNumber":1,"result":{"fn":"keep","args":[7],"expected":8,"native":7,"rust":7,"wasm":7}}
```

Do not treat refusal evidence as a partial assurance. The nested AnTT exit
code is the prover's, not the `b2r verify` process exit code.

## Compatibility policy

The `format` discriminator, documented field names and meanings, existing
tags, and exit semantics are stable within v1. Additive fields and new
diagnostic kinds may appear within v1: ignore fields you do not use, and
handle an unknown kind as a refusal using the process exit code. A
breaking change to shape or meaning needs a different format identifier.
Messages (`reason`, `detail`, `summary`, and spec errors) and object-member
order are not part of the machine contract. Older 0.5 development builds
may have used the provisional success tag without `sourceInputs` or
`clientsManifestSha256`, or emitted only `status` and `reason` on refusal.
Missing evidence in those outputs is not evidence of a match.
