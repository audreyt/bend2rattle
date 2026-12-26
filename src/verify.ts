import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import manifest from "../package.json" with { type: "json" };
import { ANTT_LOCK_PATH } from "./antt_lock.ts";
import type { Translation } from "./cli.ts";
import { defaultLock, sha256Hex } from "./loader.ts";
import { formatProveResult, proveCrate, type ProveResult } from "./prove.ts";
import { makeReceipt, receiptRefusal } from "./receipt.ts";
import type { CliArgs } from "./receipt_args.ts";
import { parseVerify, verifyUsage, type VerifyOptions } from "./verify_args.ts";
import { auditClients, loadClients } from "./verify_clients.ts";

type Translate = (args: CliArgs) => Promise<Translation>;
type Inputs = Pick<VerifyOptions, "kernel" | "laws" | "requireCore" | "crateName">;

function digest(path: string): string {
  return sha256Hex(readFileSync(path));
}

function settings(inputs: Inputs, out: string, wasm: boolean): CliArgs {
  return {
    ...inputs, out, wasm, compilerLock: defaultLock,
    structural: true, readBack: true, check: false, lawsModule: Boolean(inputs.laws),
    allowUnprovedLaws: Boolean(inputs.laws),
  };
}

/** Never take proof inputs, expected files or checksums from a user-supplied crate. */
async function emit(translate: Translate, args: CliArgs) {
  const { source, readBack } = await translate(args);
  if (!readBack || (args.laws && !readBack.laws)) throw new TypeError("No laws found in the supplied laws module.");
  const binary = join(args.out, "wasm/index.wasm");
  const wasmSha256 = args.wasm ? digest(binary) : undefined;
  return {
    readBack, wasmSha256, bendInputs: source.inputHashes,
    async check() {
      const check = { ...args, check: true };
      const receipt = makeReceipt(check, await translate(check));
      if (JSON.stringify(receipt.translation.bendInputs) !== JSON.stringify(source.inputHashes)) {
        throw new TypeError("Bend inputs changed during verification.");
      }
      if (args.wasm && digest(binary) !== wasmSha256) throw new TypeError("Wasm binary changed during verification.");
      return receipt;
    },
  };
}

function requireProof(readBack: NonNullable<Translation["readBack"]>, proof: ProveResult): void {
  const names = new Set(Object.keys(readBack.lawsCheckedBy ?? {}));
  if (proof.exitCode || !proof.spec.ok || !proof.source.checkedSpec || proof.trust.axioms.length ||
      proof.trust.holes || proof.trust.cacheUsed || (readBack.laws && !proof.source.checkedLaws) ||
      (!proof.laws.length && !proof.theorems.length) ||
      [...proof.laws, ...proof.theorems].some(row => row.status !== "proved")) {
    throw new TypeError(formatProveResult(proof));
  }
  if (proof.laws.length !== (readBack.laws ?? 0) || names.size !== proof.laws.length ||
      proof.laws.some(law => !names.delete(law.name))) {
    throw new TypeError("The AnTT laws do not match the Bend read-back inventory.");
  }
}

async function verify(options: VerifyOptions, translate: Translate, work: string) {
  const { kernel, laws, requireCore, casesFile, crateName } = options;
  const dir = join(work, "original");
  const args = settings({ kernel, laws, requireCore, crateName }, dir, Boolean(casesFile));
  const original = await emit(translate, args);
  const clients = options.clients ? loadClients(options.clients) : undefined;
  const proof = await proveCrate({ dir, kernel, laws, proofs: clients?.paths, bindings: clients?.bindings, noCache: true });
  requireProof(original.readBack, proof);
  const modules = clients ? auditClients(clients, proof) : [];
  const casesSha256 = casesFile ? digest(casesFile) : undefined;
  const comparison = casesFile
    ? await (await import("./verify_compare.ts")).compareTargets({ kernel, crate: dir, casesFile })
    : null;
  const mutations = options.mutations
    ? await (await import("./verify_mutations.ts")).runMutations({
        directory: options.mutations, work, proof, clients, comparison,
        input: { kernel, laws, bendInputs: original.bendInputs },
        emit: (copy, out, wasm) => emit(translate, settings({ ...copy, requireCore, crateName }, out, wasm)),
      })
    : null;

  // Recheck the source and all emitted text after the last consumer has run.
  const { translation, readBack, sourceProof, omittedGenerics, wasm } = await original.check();
  if (casesFile && casesSha256 !== digest(casesFile)) throw new TypeError("Comparison cases changed during verification.");
  clients?.assertUnchanged();
  const bound = new Map(clients?.bindings?.map(row => [row.law, row]));
  const coverage = proof.laws.map(row => ({
    law: row.name, declaration: row.declName, readBack: readBack.lawsCheckedBy[row.name],
    proof: bound.get(row.name) ?? "generated",
  }));
  const files = Object.fromEntries(translation.files.map(file => [file, digest(join(dir, file))]));
  return {
    format: "b2r-assurance-v1", status: "passed", version: manifest.version,
    locks: { bend: digest(defaultLock), antt: digest(ANTT_LOCK_PATH) },
    translation: { kernel, crateName: translation.crateName, status: translation.status, bendInputs: translation.bendInputs, files },
    requireCore, readBack, sourceProof, omittedGenerics,
    antt: { spec: proof.spec, source: proof.source, trust: proof.trust, laws: proof.laws, theorems: proof.theorems },
    coverage, clients: modules, mutations, comparison: comparison ? { casesSha256, results: comparison } : null,
    wasm: wasm.binary === "present-unchecked"
      ? { sha256: original.wasmSha256, exported: wasm.exported, leftOut: wasm.leftOut, gpuExecution: wasm.gpuExecution }
      : wasm,
    rattle: "not-run", binaryEquivalence: "not-proved",
  };
}

export async function verifyCli(argv: readonly string[], translate: Translate): Promise<number> {
  if (argv.length === 1 && (argv[0] === "--help" || argv[0] === "-h")) {
    console.log(verifyUsage);
    return 0;
  }
  let options: VerifyOptions;
  try {
    options = parseVerify(argv);
  } catch (error) {
    console.error(JSON.stringify(receiptRefusal(error)));
    return 2;
  }
  const work = mkdtempSync(join(tmpdir(), "b2r-verify-"));
  try {
    const report = await verify(options, translate, work);
    const text = JSON.stringify(report, null, 2);
    if (options.receipt) {
      writeFileSync(options.receipt, `${text}\n`, { flag: "wx", mode: 0o600 });
      console.log(`Verified: laws=${report.antt.laws.length} client-declarations=${report.antt.theorems.length} ` +
        `mutations=${report.mutations?.results.length ?? 0} cases=${report.comparison?.results.length ?? 0}. Receipt: ${options.receipt}`);
    } else console.log(text);
    return 0;
  } catch (error) {
    console.error(JSON.stringify(receiptRefusal(error)));
    return 1;
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
}
