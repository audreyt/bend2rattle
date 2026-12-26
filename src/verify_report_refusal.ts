import { formatProveResult, type ProveResult } from "./prove.ts";
import { isRecord } from "./prove_input.ts";
import { ReadBackRefusal } from "./receipt_readback.ts";
import { caseValue } from "./verify_compare_scalars.ts";
import type {
  AssuranceAnTT, AssuranceAnTTKind, AssuranceArtifact, AssuranceCaseValues, AssuranceFailedAnTT,
  AssuranceLawOutcome, AssuranceReadBack, AssuranceRefusalDetails, AssuranceRefusalV1, AssuranceScalar,
} from "./verify_report.ts";

export class VerifyFailure extends Error {
  constructor(readonly details: AssuranceRefusalDetails, message: string) {
    super(message);
  }

  diagnostic(): AssuranceRefusalV1 {
    return { format: "b2r-assurance-refusal-v1", status: "refused", reason: this.message, ...this.details };
  }
}

export function integrityFailure(artifact: AssuranceArtifact, reason: string, path?: string): VerifyFailure {
  return new VerifyFailure({ stage: "integrity", kind: "artifact-changed", artifact, path }, reason);
}

export function anttEvidence({ spec, source, trust, laws, theorems }: ProveResult): AssuranceAnTT {
  return { spec, source, trust, laws, theorems };
}

function failedAnTT(proof: ProveResult): AssuranceFailedAnTT {
  const withReason = <T extends AssuranceLawOutcome>(row: T) => ({
    ...row, reason: row.status === "proved" ? null : row.detail ?? row.diagnostic?.kind ?? row.status,
  });
  return { ...anttEvidence(proof), exitCode: proof.exitCode,
    laws: proof.laws.map(withReason), theorems: proof.theorems.map(withReason) };
}

export function requireProof(readBack: AssuranceReadBack, proof: ProveResult): void {
  const fail = (kind: AssuranceAnTTKind, reason = formatProveResult(proof)): never => {
    throw new VerifyFailure({ stage: "antt", kind, antt: failedAnTT(proof) }, reason);
  };
  const outcomes = [...proof.laws, ...proof.theorems];
  if (proof.trust.axioms.length || proof.trust.holes || proof.trust.cacheUsed) fail("antt-untrusted");
  if (proof.exitCode === 3 || outcomes.some(row => row.status === "limit")) fail("antt-limit");
  if (outcomes.some(row => row.status !== "proved")) fail("antt-declaration-failed");
  if (proof.message && proof.exitCode === 2) fail("antt-failed");
  if (!proof.source.checkedSpec || (readBack.laws && !proof.source.checkedLaws)) fail("antt-source-unchecked");
  if (!proof.spec.ok || proof.spec.verdict !== "accepted") fail("antt-spec-rejected");
  if (proof.exitCode) fail("antt-failed");
  if (!outcomes.length) fail("antt-no-properties");
  const names = new Set(Object.keys(readBack.lawsCheckedBy));
  if (proof.laws.length !== readBack.laws || names.size !== proof.laws.length ||
      proof.laws.some(law => !names.delete(law.name))) {
    fail("antt-law-inventory-mismatch", "The AnTT laws do not match the Bend read-back inventory.");
  }
}

export function normalizeReadBack(report: ReadBackRefusal["report"]): AssuranceReadBack {
  return { ...report, laws: report.laws ?? 0, checkedBy: report.checkedBy ?? {},
    lawsCheckedBy: report.lawsCheckedBy ?? {}, fallback: report.fallback ?? [], expanded: report.expanded ?? [] };
}

function scalar(value: unknown): value is AssuranceScalar {
  return value === null || typeof value === "string" || caseValue(value) ||
    (typeof value === "number" && Number.isFinite(value));
}

function caseValues(value: unknown): value is AssuranceCaseValues {
  return isRecord(value) && typeof value.fn === "string" &&
    Array.isArray(value.args) && value.args.every(scalar) &&
    scalar(value.expected) && scalar(value.native) && scalar(value.rust) && scalar(value.wasm);
}

const stages = {
  usage: { stage: "usage", kind: "usage-error" },
  workspace: { stage: "workspace", kind: "workspace-error" },
  translation: { stage: "translation", kind: "translation-failed" },
  antt: { stage: "antt", kind: "antt-error" },
  clients: { stage: "clients", kind: "clients-invalid" },
  comparison: { stage: "comparison", kind: "comparison-failed" },
  mutations: { stage: "mutations", kind: "mutation-failed" },
  integrity: { stage: "integrity", kind: "recheck-failed" },
  receipt: { stage: "receipt", kind: "receipt-write-failed" },
} as const satisfies Record<string, AssuranceRefusalDetails>;

type Stage = keyof typeof stages;

export function classifyFailure(stage: Stage, error: unknown, proof?: ProveResult): VerifyFailure {
  if (error instanceof VerifyFailure) {
    if (stage === "mutations" && error.details.stage === "translation") {
      return new VerifyFailure(stages.mutations, error.message);
    }
    return error;
  }
  const reason = error instanceof Error ? error.message : String(error);
  if (error instanceof ReadBackRefusal) {
    const readBack = normalizeReadBack(error.report);
    const { unread, outside, fallback, checkedBy, lawsCheckedBy } = readBack;
    const readers = (by: AssuranceReadBack["checkedBy"]) =>
      Object.keys(by).filter(name => by[name] === "reader");
    const details = { unread, outside, fallback, readerFunctions: readers(checkedBy), readerLaws: readers(lawsCheckedBy), readBack };
    return new VerifyFailure(stage === "mutations"
      ? { stage, kind: "mutation-read-back-refused", ...details }
      : { stage: "read-back", kind: "read-back-refused", ...details }, reason);
  }
  if ((stage === "comparison" || stage === "mutations") && isRecord(error)) {
    const { caseNumber, result, target } = error;
    if (typeof caseNumber === "number" && Number.isSafeInteger(caseNumber) && caseNumber > 0 && caseValues(result)) {
      return new VerifyFailure(stage === "comparison"
        ? { stage, kind: "comparison-mismatch", caseNumber, result }
        : { stage, kind: "mutation-witness-mismatch", caseNumber, result }, reason);
    }
    if (typeof target === "string") {
      return new VerifyFailure(stage === "comparison"
        ? { stage, kind: "comparison-target-error", target }
        : { stage, kind: "mutation-target-error", target }, reason);
    }
  }
  if (stage === "clients" && proof) {
    return new VerifyFailure({ stage, kind: "client-inventory-mismatch", antt: failedAnTT(proof) }, reason);
  }
  if (stage === "receipt" && isRecord(error) && error.code === "EEXIST") {
    return new VerifyFailure({ stage, kind: "receipt-exists" }, reason);
  }
  return new VerifyFailure(stages[stage], reason);
}

export async function verifyStage<T>(stage: Stage, run: () => T | Promise<T>, proof?: ProveResult): Promise<T> {
  try {
    return await run();
  } catch (error) {
    throw classifyFailure(stage, error, proof);
  }
}
