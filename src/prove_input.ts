// JSON at the standalone prover boundary. Never infer a clean proof from missing fields.
import type { CrateManifest } from "./prove.ts";
import type { AnTTReport } from "./prove_report.ts";

export function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

function strings(value: unknown): value is string[] {
  return Array.isArray(value) && value.every((item) => typeof item === "string");
}

function optionalString(value: unknown): boolean {
  return value === undefined || typeof value === "string";
}

export function isManifest(value: unknown): value is CrateManifest {
  if (!isRecord(value) || !optionalString(value.crate_name)) return false;
  if (value.inputs !== undefined && (!isRecord(value.inputs) ||
    !Object.entries(value.inputs).every(([path, hash]) =>
      path.split(/[\\/]/).every((part) => part && part !== "." && part !== "..") &&
      typeof hash === "string" && /^[a-f0-9]{64}$/.test(hash)))) return false;
  return value.laws === undefined || (Array.isArray(value.laws) && value.laws.every((law) =>
    isRecord(law) && typeof law.name === "string" && typeof law.placement === "string" &&
    typeof law.rattle_fn === "string" && optionalString(law.clause_name)));
}

function count(value: unknown): boolean {
  return typeof value === "number" && Number.isSafeInteger(value) && value >= 0;
}

function holes(value: unknown): boolean {
  return isRecord(value) && count(value.declarations) && count(value.goals);
}

function stopped(value: unknown): boolean {
  return value === null || (isRecord(value) && typeof value.kind === "string" &&
    typeof value.message === "string" && optionalString(value.summary));
}

function computed(value: unknown): boolean {
  return value === undefined || (isRecord(value) &&
    (value.computed === undefined || typeof value.computed === "boolean"));
}

function error(value: unknown): boolean {
  if (!isRecord(value) || typeof value.kind !== "string" || !optionalString(value.finding) ||
    !optionalString(value.summary) || !optionalString(value.message)) return false;
  const m = value.matter;
  return m === undefined || (isRecord(m) && optionalString(m.code) && optionalString(m.class) &&
    (m.added === undefined || (Array.isArray(m.added) && m.added.every((a) =>
      isRecord(a) && optionalString(a.form) && computed(a.one) && computed(a.other)))));
}

function declaration(d: unknown): boolean {
  return isRecord(d) && typeof d.name === "string" && typeof d.kind === "string" &&
    typeof d.status === "string" && typeof d.assumed === "boolean" &&
    (d.reused === undefined || typeof d.reused === "boolean") &&
    typeof d.kernel_checked === "boolean" && typeof d.clauses_unconfirmed === "boolean" &&
    strings(d.depends_on) && strings(d.depends_on_holes) && strings(d.depends_on_unadmitted) &&
    Array.isArray(d.goals) && Array.isArray(d.errors) && d.errors.every(error);
}

export function isAnTTReport(r: unknown): r is AnTTReport {
  if (!isRecord(r) || typeof r.verdict !== "string" ||
    !(r.module === null || typeof r.module === "string") || !stopped(r.stopped) || !holes(r.holes) ||
    (r.axioms !== undefined && !strings(r.axioms)) ||
    (r.axioms_reached !== undefined && !strings(r.axioms_reached)) ||
    !Array.isArray(r.declarations) || !r.declarations.every(declaration) ||
    !Array.isArray(r.modules) || !r.modules.every((m) => isRecord(m) && typeof m.library === "string" &&
      optionalString(m.name) && typeof m.verdict === "string" && typeof m.kernel_checked === "boolean" &&
      holes(m.holes) && (m.stopped === undefined || stopped(m.stopped)))) return false;
  const trust = r.trust;
  return isRecord(trust) && strings(trust.assumed) && typeof trust.clean === "boolean" &&
    strings(trust.native_extensions) && Array.isArray(trust.on_trust) && count(trust.on_trust_elsewhere) &&
    (trust.native_operations === undefined || strings(trust.native_operations)) &&
    (trust.native_answers === undefined || (Array.isArray(trust.native_answers) &&
      trust.native_answers.every((a) => isRecord(a) && typeof a.item === "string" &&
        strings(a.literals) && strings(a.operations))));
}
