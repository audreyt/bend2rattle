import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { basename, dirname, join, resolve } from "node:path";
import { sha256Hex } from "./loader.ts";
import { proveCrate, type ProveResult } from "./prove.ts";
import { isRecord } from "./prove_input.ts";
import type { Receipt } from "./receipt.ts";
import type { compareTargets } from "./verify_compare.ts";
import { caseValue, sameScalar, scalar } from "./verify_compare_scalars.ts";
import { clientOutcome, type loadClients } from "./verify_clients.ts";
import { planJson } from "./verify_json.ts";

interface Sources {
  readonly kernel: string;
  readonly laws: string | undefined;
}

type Snapshot = Sources & Pick<Receipt["translation"], "bendInputs">;

interface Trial {
  readonly work: string;
  readonly directory: string;
  readonly input: Snapshot;
  readonly proof: ProveResult;
  readonly clients?: ReturnType<typeof loadClients>;
  readonly comparison: Awaited<ReturnType<typeof compareTargets>> | null;
  readonly emit: (source: Sources, out: string, wasm: boolean) => Promise<{
    readonly bendInputs: Snapshot["bendInputs"];
    readonly check: () => Promise<Receipt>;
  }>;
}

function nonempty(value: unknown): value is string {
  return typeof value === "string" && value.trim().length > 0;
}

function parseMutation(value: unknown) {
  if (!isRecord(value) || Object.keys(value).length !== 4 || !nonempty(value.name) ||
      !nonempty(value.find) || typeof value.replace !== "string" || value.replace === value.find ||
      !isRecord(value.expect)) {
    throw new TypeError("Each mutation needs name, find, replace and expect, with a nonempty unique edit.");
  }
  const { name, find, replace, expect } = value;
  if (Object.keys(expect).length === 1 && nonempty(expect.law)) {
    return { name, find, replace, target: { kind: "law", law: expect.law } as const };
  }
  if (Object.keys(expect).length === 2 && nonempty(expect.file) && nonempty(expect.theorem)) {
    return { name, find, replace, target: { kind: "theorem", file: expect.file, theorem: expect.theorem } as const };
  }
  if (Object.keys(expect).length === 5 && nonempty(expect.file) && nonempty(expect.theorem) &&
      expect.rejection === "TypeMismatch" && typeof expect.case === "number" && Number.isSafeInteger(expect.case) &&
      expect.case > 0 && caseValue(expect.changed)) {
    return { name, find, replace, target: {
      kind: "rejection", file: expect.file, theorem: expect.theorem, rejection: expect.rejection,
      case: expect.case, changed: expect.changed,
    } as const };
  }
  throw new TypeError(`Mutation ${name}: expect needs either law or file and theorem.`);
}

type Edit = ReturnType<typeof parseMutation>;

function mutationPlan(text: string) {
  const data = planJson(text, "mutations.json");
  if (!isRecord(data) || data.format !== "b2r-mutations-v1" || Object.keys(data).length !== 2 ||
      !Array.isArray(data.mutations) || !data.mutations.length) {
    throw new TypeError("Expected b2r-mutations-v1 with a nonempty mutations array.");
  }
  const edits = data.mutations.map(parseMutation);
  if (new Set(edits.map(edit => edit.name)).size !== edits.length) throw new TypeError("Duplicate mutation name.");
  return edits;
}

function outcome(proof: ProveResult, { name, target }: Edit) {
  if (target.kind !== "law") return clientOutcome(proof, target.file, target.theorem);
  const hits = proof.laws.filter(row => row.name === target.law);
  const [row] = hits;
  if (!row || hits.length !== 1) throw new TypeError(`Mutation ${name}: expected one result for ${JSON.stringify(target)}.`);
  return row;
}

/** A rejected proof is not a refutation. Require a separate executable witness for that mode. */
function evidence(original: ProveResult, mutant: ProveResult, edit: Edit) {
  const rows = [...mutant.laws, ...mutant.theorems];
  if (!mutant.spec.ok || mutant.spec.verdict !== "accepted" || !mutant.source.checkedSpec ||
      mutant.trust.holes || mutant.trust.axioms.length || mutant.trust.cacheUsed || mutant.exitCode > 1 ||
      rows.some(row => !row.declName || row.status === "limit" || row.diagnostic?.kind === "missing-declaration")) {
    throw new TypeError(`Mutation ${edit.name}: invalid or inconclusive check: ${mutant.message ?? mutant.spec.verdict}`);
  }
  const actual = outcome(mutant, edit);
  const reject = edit.target.kind === "rejection";
  const matched = reject
    ? actual.status === "unproved" && actual.diagnostic?.kind === "declaration-rejected" && actual.diagnostic.anttKind === "TypeMismatch"
    : actual.status === "refuted";
  if (!matched || mutant.exitCode !== 1) {
    const wanted = reject ? "TypeMismatch" : "refuted";
    throw new TypeError(`Mutation ${edit.name}: expected ${wanted}, got ${actual.status} for ${actual.declName}.`);
  }
  const inventory = (proof: ProveResult) => [
    ...proof.laws.map(law => ["law", law.name, law.declName]),
    ...proof.theorems.map(th => ["client", th.file, th.declName]),
  ];
  const others = rows.filter(row => row !== actual);
  const rejected = others.filter(row => row.status === "unproved" && row.diagnostic?.kind === "declaration-rejected");
  const notFound = others.filter(row => row.status === "not found");
  // A generated binding depends on a client declaration. A rejection of
  // that exact client blocks its wrapper; neither row is a refutation.
  const blocked = mutant.laws.filter(row => {
    if (row === actual || row.status !== "unproved" || !row.blockedBy) return false;
    const dependency = clientOutcome(mutant, row.blockedBy.file, row.blockedBy.theorem);
    return dependency.status === "unproved" && dependency.diagnostic?.kind === "declaration-rejected";
  });
  if (JSON.stringify(inventory(original)) !== JSON.stringify(inventory(mutant)) ||
      others.some(row => row.status === "unproved" && !rejected.includes(row) && !blocked.includes(row))) {
    throw new TypeError(`Mutation ${edit.name}: missing, changed or inconclusive declaration.`);
  }
  return { refuted: rows.filter(row => row.status === "refuted"), rejection: reject ? actual : undefined,
    rejected: rejected.length ? rejected : undefined, notFound: notFound.length ? notFound : undefined,
    blocked: blocked.length ? blocked : undefined };
}

async function replay(edit: Edit, trial: Trial, copy: { readonly kernel: string; readonly crate: string }) {
  if (edit.target.kind !== "rejection") return;
  const original = trial.comparison?.[edit.target.case - 1];
  const first = original && scalar(original.resultType, original.expected);
  const next = original && scalar(original.resultType, edit.target.changed);
  if (!original || !first || !next || sameScalar(first, next)) {
    throw new TypeError(`Mutation ${edit.name}: a rejection needs a compared case with a different answer.`);
  }
  const casesFile = join(dirname(copy.crate), "witness.json");
  writeFileSync(casesFile, JSON.stringify([{ fn: original.fn, args: original.args, expected: edit.target.changed }]));
  const { compareTargets } = await import("./verify_compare.ts");
  const [changed] = await compareTargets({ ...copy, casesFile });
  if (!changed) throw new TypeError(`Missing witness for ${edit.name}.`);
  if (changed.resultType !== original.resultType || changed.argTypes.join() !== original.argTypes.join()) {
    throw new TypeError(`Mutation ${edit.name}: a witness cannot change the function signature.`);
  }
  return { original, changed };
}

function snapshot({ kernel, laws, bendInputs }: Snapshot) {
  const files = [kernel, ...(laws ? [laws] : [])];
  if (files.length !== Object.keys(bendInputs).length ||
      files.some(file => resolve(dirname(file)) !== resolve(dirname(kernel)))) {
    throw new TypeError("Mutation checks require a self-contained kernel and optional sibling laws.");
  }
  const source = (file: string) => {
    const text = readFileSync(file, "utf8");
    if (sha256Hex(text) !== bendInputs[basename(file)]) throw new TypeError(`Input changed: ${file}`);
    return text;
  };
  return { kernel: source(kernel), laws: laws ? source(laws) : undefined };
}

export async function runMutations(trial: Trial) {
  const planPath = join(trial.directory, "mutations.json");
  const text = readFileSync(planPath, "utf8");
  const edits = mutationPlan(text);
  const { input: baseline, work, proof } = trial;
  const source = snapshot(baseline);
  const results = [];
  for (const [index, edit] of edits.entries()) {
    const before = outcome(proof, edit);
    if (before.status !== "proved") throw new TypeError(`Mutation ${edit.name}: baseline did not prove ${before.name}.`);
    const start = source.kernel.indexOf(edit.find);
    if (start < 0 || start !== source.kernel.lastIndexOf(edit.find)) {
      throw new TypeError(`Mutation ${edit.name}: find must match exactly once in the kernel.`);
    }
    const changed = source.kernel.slice(0, start) + edit.replace + source.kernel.slice(start + edit.find.length);
    const root = join(work, `mutation-${index}`);
    const input = join(root, "input");
    mkdirSync(input, { recursive: true });
    const kernel = join(input, basename(baseline.kernel));
    const laws = baseline.laws ? join(input, basename(baseline.laws)) : undefined;
    writeFileSync(kernel, changed);
    if (laws && source.laws !== undefined) writeFileSync(laws, source.laws);
    const dir = join(root, "crate");
    const fresh = await trial.emit({ kernel, laws }, dir, edit.target.kind === "rejection");
    const { bendInputs } = fresh;
    if (Object.keys(bendInputs).length !== Object.keys(baseline.bendInputs).length ||
        bendInputs[basename(kernel)] !== sha256Hex(changed) ||
        (laws && bendInputs[basename(laws)] !== baseline.bendInputs[basename(laws)])) {
      throw new TypeError(`Mutation ${edit.name}: unexpected change in source graph.`);
    }
    const result = await proveCrate({ kernel, laws, dir, proofs: trial.clients?.paths,
      bindings: trial.clients?.bindings, noCache: true });
    trial.clients?.assertUnchanged();
    const observed = evidence(proof, result, edit);
    const witness = await replay(edit, trial, { kernel, crate: dir });
    await fresh.check();
    results.push({ name: edit.name, target: edit.target, kernelSha256: sha256Hex(changed),
      specSha256: sha256Hex(readFileSync(join(dir, "specs/Lib.antt"))), ...observed, witness });
  }
  if (text !== readFileSync(planPath, "utf8")) throw new TypeError("Mutation plan changed during verification.");
  return { planSha256: sha256Hex(text), results };
}
