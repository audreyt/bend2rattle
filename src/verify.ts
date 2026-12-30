// not Bend: b2r verification orchestration around the proof engines.
import { mkdtempDisposableSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import manifest from "../package.json" with { type: "json" };
import { ANTT_LOCK_PATH } from "./antt_lock.ts";
import type { Translation } from "./cli.ts";
import { defaultLock } from "./loader.ts";
import { capacity, configure } from "./parallel.ts";
import { proveCrate } from "./prove.ts";
import { makeReceipt } from "./receipt.ts";
import type { CliArgs } from "./receipt_args.ts";
import { withReuse } from "./reuse.ts";
import { parseVerify, verifyUsage, type VerifyOptions } from "./verify_args.ts";
import { auditClients } from "./verify_clients.ts";
import { comparisonHarness } from "./verify_harness.ts";
import type { AssuranceV1 } from "./verify_report.ts";
import { captureBendSource, captureFile, captureOutput, stageClients } from "./verify_report_inputs.ts";
import {
  anttEvidence, classifyFailure, integrityFailure, normalizeReadBack, requireProof, VerifyFailure, verifyStage,
} from "./verify_report_refusal.ts";

type Translate = (args: CliArgs) => Promise<Translation>;
type Inputs = Pick<VerifyOptions, "kernel" | "laws" | "requireCore" | "crateName">;

function settings(inputs: Inputs, out: string, wasm: boolean): CliArgs {
  return {
    ...inputs, out, wasm, compilerLock: defaultLock,
    structural: true, readBack: true, check: false, lawsModule: Boolean(inputs.laws),
    allowUnprovedLaws: Boolean(inputs.laws), verifySource: true,
  };
}

/** Never take proof inputs, expected files or checksums from a user-supplied crate. */
async function emit(translate: Translate, args: CliArgs) {
  const kernel = captureBendSource(args.kernel);
  const laws = args.laws ? captureBendSource(args.laws) : undefined;
  const { source, readBack } = await translate(args);
  if (!readBack) {
    throw new VerifyFailure({ stage: "translation", kind: "missing-read-back" }, "Translation returned no read-back verdict.");
  }
  if (args.laws && !readBack.laws) {
    throw new VerifyFailure({ stage: "translation", kind: "no-laws" }, "No laws found in the supplied laws module.");
  }
  for (const input of laws ? [kernel, laws] : [kernel]) {
    input.assertUnchanged();
    input.assertInGraph(source.inputHashes);
  }
  const output = captureOutput(args.out);
  return {
    readBack: normalizeReadBack(readBack),
    wasmSha256: output.wasmSha256,
    sourceInputs: { kernel: kernel.input, laws: laws?.input ?? null },
    bendInputs: source.inputHashes,
    async check() {
      // Recheck against the original emission after the last evidence consumer has run.
      kernel.assertUnchanged();
      laws?.assertUnchanged();
      const check = { ...args, check: true };
      const fresh = await translate(check).catch((error: unknown) => {
        output.assertUnchanged();
        throw error;
      });
      const receipt = makeReceipt(check, fresh);
      kernel.assertUnchanged();
      laws?.assertUnchanged();
      const freshInputs = receipt.translation.bendInputs;
      if (Object.keys(freshInputs).length !== Object.keys(source.inputHashes).length ||
          Object.entries(source.inputHashes).some(([key, sha256]) => freshInputs[key] !== sha256)) {
        throw integrityFailure("bend-graph", "Bend inputs changed during verification.");
      }
      return { ...receipt, files: output.check(receipt.translation.files, Boolean(args.wasm)) };
    },
  };
}

async function verify(options: VerifyOptions, translate: Translate, work: string): Promise<AssuranceV1> {
  const { kernel, laws, requireCore, casesFile, crateName } = options;
  const dir = join(work, "original");
  const bendLock = captureFile(defaultLock, "compiler-locks");
  const anttLock = captureFile(ANTT_LOCK_PATH, "compiler-locks");
  const execution = (inputs: Inputs, out: string, wasm: boolean) => ({
    ...settings(inputs, out, wasm), python: wasm && options.python,
  });
  const args = execution({ kernel, laws, requireCore, crateName }, dir, Boolean(casesFile && !options.harness));
  const original = await verifyStage("translation", () => emit(translate, args));
  const clientDir = options.clients;
  const staged = clientDir
    ? await verifyStage("clients", () => stageClients(clientDir, join(work, "clients")))
    : undefined;
  const clients = staged?.clients;
  const proof = await verifyStage("antt", async () => {
    const result = await proveCrate({ dir, kernel, laws, proofs: clients?.paths, bindings: clients?.bindings, noCache: true });
    requireProof(original.readBack, result);
    return result;
  });
  const modules = clients ? await verifyStage("clients", () => auditClients(clients, proof), proof) : [];

  const input = { kernel, laws, bendInputs: original.bendInputs };
  const harnessPath = options.harness;
  const harness = harnessPath
    ? await verifyStage("comparison", () => comparisonHarness(harnessPath, input,
        (entry, out) => emit(translate, {
          ...execution({ kernel: entry, laws: undefined, requireCore, crateName }, out, true),
          // The same harness may be replayed by several mutant witnesses.
          isolateReadBack: Boolean(options.mutations) && capacity() > 1,
        }), options.python))
    : undefined;
  const comparison = casesFile
    ? await verifyStage("comparison", async () => {
        const cases = captureFile(casesFile, "comparison-cases");
        const { compareTargets } = await import("./verify_compare.ts");
        const probes = await harness?.run(join(work, "probe"), casesFile);
        const results = probes?.results ?? await compareTargets({ kernel, crate: dir, casesFile, python: options.python });
        cases.assertUnchanged();
        return { receipt: { casesSha256: cases.sha256, results, harness: probes?.evidence },
          wasm: probes?.wasm, assertUnchanged: cases.assertUnchanged };
      })
    : null;

  const mutationDir = options.mutations;
  const mutations = mutationDir
    ? await verifyStage("mutations", async () => {
        const path = join(mutationDir, "mutations.json");
        const plan = captureFile(path, "mutation-plan");
        const { runMutations } = await import("./verify_mutations.ts");
        const receipt = await runMutations({
          directory: mutationDir, work, proof, clients, comparison: comparison?.receipt.results ?? null,
          input, harness, python: options.python,
          emit: (copy, out, wasm) => emit(translate, {
            ...execution({ ...copy, requireCore, crateName }, out, wasm), isolateReadBack: capacity() > 1,
          }),
        });
        plan.assertUnchanged();
        if (plan.sha256 !== receipt.planSha256) {
          throw integrityFailure("mutation-plan", "The mutation plan bytes did not match the checked plan.", path);
        }
        return { receipt, assertUnchanged: plan.assertUnchanged };
      })
    : null;

  const { translation, readBack, sourceProof, omittedGenerics, wasm, files } =
    await verifyStage("integrity", original.check);
  comparison?.assertUnchanged();
  harness?.assertUnchanged();
  mutations?.assertUnchanged();
  staged?.assertUnchanged();
  bendLock.assertUnchanged();
  anttLock.assertUnchanged();
  const bound = new Map(clients?.bindings?.map(row => [row.law, row]));
  const coverage = proof.laws.map(row => {
    const attribution = readBack.lawsCheckedBy[row.name];
    if (!Object.hasOwn(readBack.lawsCheckedBy, row.name) || !attribution) {
      throw integrityFailure("bend-graph", `Missing final read-back attribution for law ${row.name}.`);
    }
    return { law: row.name, declaration: row.declName, readBack: attribution, proof: bound.get(row.name) ?? "generated" as const };
  });
  let wasmEvidence: AssuranceV1["wasm"];
  if (comparison?.wasm) wasmEvidence = comparison.wasm;
  else if (wasm.binary === "not-requested") wasmEvidence = wasm;
  else {
    const { wasmSha256: sha256 } = original;
    if (!sha256) throw integrityFailure("wasm-binary", "No digest for the tested Wasm binary.");
    wasmEvidence = { sha256, exported: wasm.exported, leftOut: wasm.leftOut, gpuExecution: wasm.gpuExecution };
  }
  return {
    format: "b2r-assurance-v1", status: "passed", version: manifest.version,
    locks: { bend: bendLock.sha256, antt: anttLock.sha256 },
    translation: { kernel, crateName: translation.crateName, status: translation.status,
      bendInputs: translation.bendInputs, sourceInputs: original.sourceInputs, files },
    requireCore, readBack, sourceProof, omittedGenerics,
    antt: anttEvidence(proof),
    coverage, clients: modules, clientsManifestSha256: staged?.manifestSha256 ?? null,
    mutations: mutations?.receipt ?? null, comparison: comparison?.receipt ?? null,
    wasm: wasmEvidence, rattle: "not-run", binaryEquivalence: "not-proved",
  };
}

export async function verifyCli(argv: readonly string[], translate: Translate): Promise<number> {
  if (argv.length === 1 && (argv[0] === "--help" || argv[0] === "-h")) {
    console.log(verifyUsage);
    return 0;
  }
  let stage: "usage" | "workspace" | "receipt" = "usage";
  try {
    const options = parseVerify(configure([...argv]));
    stage = "workspace";
    let report: AssuranceV1;
    {
      using work = mkdtempDisposableSync(join(tmpdir(), "b2r-verify-"));
      report = await withReuse(options, () => verify(options, translate, work.path));
    }
    stage = "receipt";
    const text = JSON.stringify(report, null, 2);
    if (options.receipt) {
      writeFileSync(options.receipt, `${text}\n`, { flag: "wx", mode: 0o600 });
      const label = report.reuse ? `Reused verification from ${report.reuse.verifiedAt}` : "Verified";
      const skippedPart = report.readBack.skippedLaws?.length ? ` skipped-laws=${report.readBack.skippedLaws.length}` : "";
      console.log(`${label}: laws=${report.antt.laws.length}${skippedPart} client-declarations=${report.antt.theorems.length} ` +
        `mutations=${report.mutations?.results.length ?? 0} cases=${report.comparison?.results.length ?? 0}. Receipt: ${options.receipt}`);
    } else console.log(text);
    return 0;
  } catch (error) {
    const failure = classifyFailure(stage, error);
    console.error(JSON.stringify(failure.diagnostic()));
    return failure.details.stage === "usage" ? 2 : 1;
  }
}
