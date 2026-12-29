import { existsSync, lstatSync, readFileSync } from "node:fs";
import { join } from "node:path";
import type { Translation } from "./cli.ts";
import type { OutputFile } from "./out.ts";
import type { CliArgs } from "./receipt_args.ts";
import { ReadBackRefusal } from "./receipt_readback.ts";
import type { WasmModule } from "./wasm.ts";

type Report = NonNullable<Translation["readBack"]>;

export interface Receipt {
  readonly format: "bend2rattle-receipt-v1";
  readonly translation: {
    readonly status: "matches-fresh-translation";
    readonly kernel: string;
    readonly out: string;
    readonly crateName: string;
    readonly bendInputs: Readonly<Record<string, string>>;
    readonly files: readonly string[];
  };
  readonly requireCore: boolean;
  readonly readBack: Readonly<Omit<Required<Report>, "skippedLaws"> & { readonly skippedLaws?: readonly { name: string; reason: string }[] }>;
  readonly omittedGenerics: readonly string[];
  readonly sourceProof: {
    readonly status: "checked-proof-file" | "proved-in-source" | "unproved-allowed" | "no-laws";
    readonly laws: string | null;
    readonly proof: string | null;
    readonly allowUnprovedLaws: boolean;
  };
  readonly antt: "not-run";
  readonly rattle: "not-run";
  readonly wasm: { readonly binary: "not-requested" } | {
    readonly binary: "present-unchecked";
    readonly gpuExecution: "not-tested";
    readonly exported: WasmModule["exported"];
    readonly leftOut: WasmModule["leftOut"];
    readonly kernels: WasmModule["kernels"];
  };
}

/** Only the fresh emission chooses which files to compare, never the manifest on disk. */
export function compareGeneratedFiles(outDir: string, files: readonly OutputFile[]): string[] {
  return files.map(file => {
    const target = join(outDir, file.relPath);
    if (!existsSync(target)) {
      throw new Error(`Generated file missing in --check mode: ${file.relPath}. Re-run without --check to regenerate ${outDir}.`);
    }
    const expected = typeof file.content === "string" ? Buffer.from(file.content, "utf8") : file.content;
    if (!readFileSync(target).equals(expected)) {
      throw new Error(`Generated file differs from emitted bytes: ${file.relPath}. Re-run without --check to update ${outDir}.`);
    }
    return file.relPath;
  });
}

export function makeReceipt(args: CliArgs, result: Translation): Receipt {
  const { comparedFiles, readBack, summary } = result;
  const { wasm } = summary;
  if (!comparedFiles || !readBack) throw new Error("A receipt requires a completed comparison and read-back.");
  if (wasm) {
    const binary = lstatSync(join(args.out, "wasm/index.wasm"), { throwIfNoEntry: false });
    if (!binary?.isFile() || !binary.size) throw new Error("Expected a nonempty file at wasm/index.wasm.");
  }
  const proofStatus = result.source.proofVerified ? "checked-proof-file" : !summary.lawCount ? "no-laws"
    : result.source.lawsProved ? "proved-in-source" : "unproved-allowed";
  return {
    format: "bend2rattle-receipt-v1",
    translation: {
      status: "matches-fresh-translation", kernel: args.kernel, out: args.out, crateName: args.crateName,
      bendInputs: result.source.inputHashes, files: comparedFiles,
    },
    requireCore: Boolean(args.requireCore),
    readBack: {
      ...readBack, laws: readBack.laws ?? 0, checkedBy: readBack.checkedBy ?? {},
      lawsCheckedBy: readBack.lawsCheckedBy ?? {}, fallback: readBack.fallback ?? [], expanded: readBack.expanded ?? [],
    },
    omittedGenerics: summary.uncalled ?? [],
    sourceProof: { status: proofStatus, laws: args.laws ?? null, proof: args.proof ?? null, allowUnprovedLaws: args.allowUnprovedLaws },
    antt: "not-run", rattle: "not-run",
    wasm: wasm ? { binary: "present-unchecked", gpuExecution: "not-tested", exported: wasm.exported, leftOut: wasm.leftOut, kernels: wasm.kernels }
      : { binary: "not-requested" },
  };
}

/** The same crate, omission and Wasm plan lines as the translation command. */
export function translationLines(args: CliArgs, result: Translation["summary"]): string[] {
  const counts = result.defCount === undefined ? "" :
    ` adts=${result.adtCount} defs=${result.defCount} laws=${result.lawCount}`;
  const lines = [`Bend2Rattle ${args.check ? "CHECKED" : "EMITTED"} crate=${args.crateName} files=${result.fileCount}${counts}`];
  for (const { relPath, reason } of result.kept) lines.push(`KEPT ${relPath}: ${reason}`);
  if (result.wasm) {
    lines.push(`WASM wasm/index.js functions=${result.wasm.exported.length}`);
    for (const { name, reason } of result.wasm.leftOut) lines.push(`NOT IN WASM ${name}: ${reason}`);
    for (const { fn, reason } of result.wasm.kernels) lines.push(reason ? `NOT ON THE GPU ${fn}: ${reason}` : `ON THE GPU ${fn}`);
  }
  if (result.uncalled) lines.push(`LEFT OUT ${result.uncalled.join(", ")}: generic template, and nothing uses it at concrete types (add a wrapper calling it to include it)`);
  return lines;
}

const proofText = {
  "checked-proof-file": "Bend checked the supplied proof.",
  "proved-in-source": "Bend checked the law proofs in the source; no separate proof supplied.",
  "unproved-allowed": "unproved laws allowed. No proof claimed.",
  "no-laws": "no separate proof supplied. No translated laws.",
} satisfies Record<Receipt["sourceProof"]["status"], string>;

export function formatReceipt(receipt: Receipt, lines: readonly string[]): string {
  const { translation, readBack } = receipt;
  return [
    `Translation: expected text files in ${JSON.stringify(translation.out)} match a fresh translation of ${JSON.stringify(translation.kernel)}.`,
    `Source laws: ${proofText[receipt.sourceProof.status]}`,
    "Standalone AnTT proof: not run.",
    "Rattle machine-code proof: not run.",
    receipt.wasm.binary === "present-unchecked" ? "Wasm binary: present but unchecked. GPU execution: not tested."
      : "Wasm binary: not checked (--wasm not requested).",
    ...(!receipt.omittedGenerics.length ? ["Omitted generics: none reported."] : []),
    "Bend read-back: core = Bend core, reader = TypeScript fallback.",
    ...(receipt.requireCore ? ["Read-back policy: core required for every function and law."] : []),
    ...Object.entries(readBack.lawsCheckedBy).filter(([, by]) => by === "core").map(([name]) => `CHECKED law ${name}: core`),
    ...readBack.expanded.map(p => `EXPANDED ${p.name}: ${p.reason}`),
    ...(readBack.skippedLaws ?? []).map(p => `SKIPPED ${p.name}: ${p.reason}`),
    ...readBack.fallback.map(p => `FALLBACK ${p.name}: ${p.reason}`),
    ...lines,
  ].join("\n");
}

/** Refusals go to stderr, never to the success stream. Do not return a partial receipt. */
export function receiptRefusal(error: unknown) {
  const reason = error instanceof Error ? error.message : String(error);
  if (!(error instanceof ReadBackRefusal)) return { status: "refused", reason } as const;
  const { unread, outside, fallback, checkedBy, lawsCheckedBy } = error.report;
  const readers = (by: Report["checkedBy"]) =>
    Object.entries(by ?? {}).filter(([, role]) => role === "reader").map(([name]) => name);
  return { status: "refused", reason, unread, outside, fallback: fallback ?? [],
    readerFunctions: readers(checkedBy), readerLaws: readers(lawsCheckedBy) } as const;
}
