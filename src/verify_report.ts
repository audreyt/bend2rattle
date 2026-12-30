// not Bend: b2r wire types for execution evidence.
/** Wire contract for `b2r verify`, independent of the checkers' internal result types. */
export interface AssuranceV1 {
  readonly format: "b2r-assurance-v1";
  readonly reuse?: { readonly reused: true; readonly verifiedAt: string; readonly key: string };
  readonly status: "passed";
  readonly version: string;
  readonly locks: { readonly bend: string; readonly antt: string };
  readonly translation: {
    readonly kernel: string;
    readonly crateName: string;
    readonly status: "matches-fresh-translation";
    readonly bendInputs: Readonly<Record<string, string>>;
    readonly sourceInputs: {
      readonly kernel: AssuranceSourceInput;
      readonly laws: AssuranceSourceInput | null;
    };
    readonly files: Readonly<Record<string, string>>;
  };
  readonly requireCore: boolean;
  readonly readBack: AssuranceReadBack;
  readonly sourceProof: {
    readonly status: "checked-proof-file" | "proved-in-source" | "unproved-allowed" | "no-laws";
    readonly laws: string | null;
    readonly proof: string | null;
    readonly allowUnprovedLaws: boolean;
  };
  readonly omittedGenerics: readonly string[];
  readonly antt: AssuranceAnTT;
  readonly coverage: readonly {
    readonly law: string;
    readonly declaration: string;
    readonly readBack: AssuranceAttribution;
    readonly proof: "generated" | { readonly file: string; readonly theorem: string; readonly law: string };
  }[];
  readonly clients: readonly {
    readonly file: string;
    readonly sha256: string;
    readonly theorems: readonly string[];
  }[];
  readonly clientsManifestSha256: string | null;
  readonly mutations: {
    readonly planSha256: string;
    readonly results: readonly AssuranceMutation[];
  } | null;
  readonly comparison: {
    readonly casesSha256: string;
    readonly harness?: AssuranceHarness;
    readonly results: readonly AssuranceCase[];
  } | null;
  readonly wasm: { readonly binary: "not-requested" } | {
    readonly sha256: string;
    readonly exported: readonly string[];
    readonly leftOut: readonly AssuranceProblem[];
    readonly gpuExecution: "not-tested";
  };
  readonly rattle: "not-run";
  readonly binaryEquivalence: "not-proved";
}

export interface AssuranceHarness extends AssuranceSourceInput {
  readonly kernelSha256: string;
  readonly bendInputs: Readonly<Record<string, string>>;
  readonly files: Readonly<Record<string, string>>;
  readonly wasmSha256: string;
}

export interface AssuranceSourceInput {
  readonly path: string;
  readonly sha256: string;
}

export type AssuranceAttribution = "core" | "reader";

export interface AssuranceProblem {
  readonly name: string;
  readonly reason: string;
}

export interface AssuranceReadBack {
  readonly functions: number;
  readonly equations: number;
  readonly confirmed: number;
  readonly laws: number;
  readonly unread: readonly AssuranceProblem[];
  readonly outside: readonly AssuranceProblem[];
  readonly skippedLaws?: readonly AssuranceProblem[];
  readonly fallback: readonly AssuranceProblem[];
  readonly expanded: readonly AssuranceProblem[];
  readonly checkedBy: Readonly<Record<string, AssuranceAttribution>>;
  readonly lawsCheckedBy: Readonly<Record<string, AssuranceAttribution>>;
}

export interface AssuranceAnTT {
  readonly spec: {
    readonly ok: boolean;
    readonly declarations: number;
    readonly verdict: string;
    readonly error?: string;
  };
  readonly source: {
    readonly kernel?: string;
    readonly laws?: string;
    readonly checkedSpec: boolean;
    readonly checkedLaws: boolean;
    readonly summary: string;
  };
  readonly trust: {
    readonly nativeExtensions: readonly ("nat" | "char" | "string")[];
    readonly nativeUsed: readonly string[];
    readonly cacheUsed: boolean;
    readonly axioms: readonly string[];
    readonly holes: number;
  };
  readonly laws: readonly AssuranceLawOutcome[];
  readonly theorems: readonly AssuranceTheoremOutcome[];
}

export interface AssuranceLawOutcome {
  readonly name: string;
  readonly declName: string;
  readonly status: "proved" | "refuted" | "not found" | "unproved" | "limit";
  readonly detail?: string;
  readonly blockedBy?: { readonly file: string; readonly theorem: string };
  readonly diagnostic?:
    | { readonly kind: "missing-declaration" }
    | { readonly kind: "declaration-rejected"; readonly anttKind: string }
    | { readonly kind: "proof-not-found" };
}

export interface AssuranceTheoremOutcome extends AssuranceLawOutcome {
  readonly file: string;
}

export type AssuranceScalar = string | number | boolean | null | { readonly f32: `0x${string}` };
export type AssuranceScalarType = "Nat" | "U32" | "Bool" | "F32";

export interface AssuranceCaseValues {
  readonly fn: string;
  readonly args: readonly AssuranceScalar[];
  readonly argTypes?: readonly AssuranceScalarType[];
  readonly resultType?: AssuranceScalarType;
  readonly expected: AssuranceScalar;
  readonly native: AssuranceScalar;
  readonly rust: AssuranceScalar;
  readonly wasm: AssuranceScalar;
  readonly python?: AssuranceScalar;
}

export interface AssuranceCase extends AssuranceCaseValues {
  readonly nativeBackend: string;
  readonly rustBackend: string;
  readonly wasmBackend: string;
  readonly pythonBackend?: string;
}

export interface AssuranceMutation {
  readonly name: string;
  readonly target:
    | { readonly kind: "law"; readonly law: string }
    | { readonly kind: "theorem"; readonly file: string; readonly theorem: string }
    | { readonly kind: "rejection"; readonly file: string; readonly theorem: string;
        readonly rejection: "TypeMismatch"; readonly case: number; readonly changed: AssuranceScalar };
  readonly kernelSha256: string;
  readonly specSha256: string;
  readonly refuted: readonly (AssuranceLawOutcome | AssuranceTheoremOutcome)[];
  readonly rejected?: readonly (AssuranceLawOutcome | AssuranceTheoremOutcome)[];
  readonly notFound?: readonly (AssuranceLawOutcome | AssuranceTheoremOutcome)[];
  readonly blocked?: readonly AssuranceLawOutcome[];
  readonly rejection?: AssuranceLawOutcome | AssuranceTheoremOutcome;
  readonly witness?: { readonly original: AssuranceCase; readonly changed: AssuranceCase; readonly harness?: AssuranceHarness };
}

export type AssuranceUsageKind = "invalid-kernel" | "unknown-option" | "repeated-option" | "missing-value"
  | "missing-proof" | "invalid-targets" | "cases-without-comparison" | "receipt-exists" | "no-properties"
  | "invalid-crate-name" | "usage-error";

export type AssuranceAnTTKind = "antt-limit" | "antt-untrusted" | "antt-declaration-failed"
  | "antt-source-unchecked" | "antt-spec-rejected" | "antt-law-inventory-mismatch" | "antt-no-properties"
  | "antt-failed";

export type AssuranceArtifact = "bend-source" | "bend-graph" | "generated-output" | "wasm-binary"
  | "client-inputs" | "comparison-cases" | "mutation-plan" | "compiler-locks";

type ReadBackFailure = Pick<AssuranceReadBack, "unread" | "outside" | "fallback"> & {
  readonly readBack: AssuranceReadBack;
  readonly readerFunctions: readonly string[];
  readonly readerLaws: readonly string[];
};

type WithReason<T> = T & { readonly reason: string | null };

export interface AssuranceFailedAnTT extends Omit<AssuranceAnTT, "laws" | "theorems"> {
  readonly exitCode: 0 | 1 | 2 | 3;
  readonly laws: readonly WithReason<AssuranceLawOutcome>[];
  readonly theorems: readonly WithReason<AssuranceTheoremOutcome>[];
}

export type AssuranceRefusalDetails =
  | { readonly stage: "usage"; readonly kind: AssuranceUsageKind }
  | { readonly stage: "workspace"; readonly kind: "workspace-error" }
  | { readonly stage: "translation"; readonly kind: "translation-failed" | "missing-read-back" | "no-laws" }
  | ({ readonly stage: "read-back"; readonly kind: "read-back-refused" } & ReadBackFailure)
  | ({ readonly stage: "mutations"; readonly kind: "mutation-read-back-refused" } & ReadBackFailure)
  | { readonly stage: "antt"; readonly kind: "antt-error" }
  | { readonly stage: "antt"; readonly kind: AssuranceAnTTKind; readonly antt: AssuranceFailedAnTT }
  | { readonly stage: "clients"; readonly kind: "clients-invalid" }
  | { readonly stage: "clients"; readonly kind: "client-inventory-mismatch"; readonly antt: AssuranceFailedAnTT }
  | { readonly stage: "comparison"; readonly kind: "comparison-failed" }
  | { readonly stage: "mutations"; readonly kind: "mutation-failed" }
  | ({ readonly stage: "comparison"; readonly kind: "comparison-mismatch" }
    | { readonly stage: "mutations"; readonly kind: "mutation-witness-mismatch" }) & {
      readonly caseNumber: number;
      readonly result: AssuranceCaseValues;
    }
  | ({ readonly stage: "comparison"; readonly kind: "comparison-target-error" }
    | { readonly stage: "mutations"; readonly kind: "mutation-target-error" }) & { readonly target: string }
  | { readonly stage: "integrity"; readonly kind: "artifact-changed"; readonly artifact: AssuranceArtifact; readonly path?: string }
  | { readonly stage: "integrity"; readonly kind: "recheck-failed" }
  | { readonly stage: "receipt"; readonly kind: "receipt-exists" | "receipt-write-failed" };

export type AssuranceRefusalV1 = AssuranceRefusalDetails & {
  readonly format: "b2r-assurance-refusal-v1";
  readonly status: "refused";
  readonly reason: string;
};
