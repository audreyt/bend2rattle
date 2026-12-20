#!/usr/bin/env bun
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { basename, dirname, join, resolve } from "node:path";
import { emitRattleCrate } from "./emit_rattle.ts";
import { extractIrModule } from "./ir.ts";
import { loadVerifiedBendBundle } from "./loader.ts";
import { validateScalars } from "./validate.ts";

interface CliArgs {
  compilerLock: string;
  compilerCache?: string;
  kernel: string;
  laws?: string;
  proof?: string;
  out: string;
  crateName: string;
  wire?: string;
  allowUnprovedLaws: boolean;
  check: boolean;
  validateScalars?: boolean;
}

function parseArgs(argv: string[]): CliArgs {
  const map = new Map<string, string>();
  const flags = new Set<string>();
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i]!;
    if (arg === "--allow-unproved-laws" || arg === "--check" || arg === "--validate-scalars") {
      flags.add(arg);
      continue;
    }
    if (!arg.startsWith("--") || i + 1 >= argv.length) {
      throw new Error(`Invalid CLI argument: ${arg}`);
    }
    map.set(arg, argv[++i]!);
  }
  const required = (k: string): string => {
    const v = map.get(k);
    if (!v) throw new Error(`Missing required option: ${k}`);
    return v;
  };
  return {
    compilerLock: required("--compiler-lock"),
    compilerCache: map.get("--compiler-cache"),
    kernel: required("--kernel"),
    laws: map.get("--laws"),
    proof: map.get("--proof"),
    out: required("--out"),
    crateName: map.get("--crate-name") ?? "press_gen",
    wire: map.get("--wire"),
    allowUnprovedLaws: flags.has("--allow-unproved-laws"),
    check: flags.has("--check"),
    validateScalars: flags.has("--validate-scalars"),
  };
}

export async function runBend2Rattle(args: CliArgs): Promise<{
  fileCount: number;
  lawCount: number;
  defCount: number;
  adtCount: number;
}> {
  const bundle = await loadVerifiedBendBundle({
    compilerLockPath: args.compilerLock,
    compilerCacheDir: args.compilerCache,
    kernelPath: args.kernel,
    lawsPath: args.laws,
    proofPath: args.proof,
    allowUnprovedLaws: args.allowUnprovedLaws,
  });
  const ir = extractIrModule(bundle);
  const wireSource = args.wire ? readFileSync(resolve(args.wire), "utf8") : undefined;
  const emitted = emitRattleCrate(bundle, ir, {
    crateName: args.crateName,
    wireSource,
  });
  if (args.validateScalars) {
    const digest = bundle.inputHashes[basename(args.kernel)];
    if (!digest) throw new TypeError("scalar validation requires a self-contained sibling kernel");
    const validated = await validateScalars(ir, { kernel: args.kernel, digest }, {
      compilerLockPath: args.compilerLock, compilerCacheDir: args.compilerCache,
    });
    emitted.files.push(...validated.files);
    console.log(`VALIDATED scalar=${validated.checked.length} ${validated.checked.join(",")}`);
  }

  const outDir = resolve(args.out);
  if (args.check) {
    for (const file of emitted.files) {
      const target = join(outDir, file.relPath);
      if (!existsSync(target)) {
        throw new Error(`Generated file missing in --check mode: ${file.relPath}`);
      }
      const existing = readFileSync(target, "utf8");
      if (existing !== file.content) {
        throw new Error(`Generated file differs from emitted bytes: ${file.relPath}`);
      }
    }
  } else {
    for (const file of emitted.files) {
      const target = join(outDir, file.relPath);
      mkdirSync(dirname(target), { recursive: true });
      writeFileSync(target, file.content, { mode: 0o644 });
    }
  }

  return {
    fileCount: emitted.files.length,
    lawCount: emitted.manifest.laws.length,
    defCount: emitted.manifest.runtime_defs.length,
    adtCount: emitted.manifest.adts.length,
  };
}

if (import.meta.main) {
  await (async () => {
    const args = parseArgs(process.argv.slice(2));
    const summary = await runBend2Rattle(args);
    console.log(
      `Bend2Rattle ${args.check ? "CHECKED" : "EMITTED"} crate=${args.crateName} files=${summary.fileCount} adts=${summary.adtCount} defs=${summary.defCount} laws=${summary.lawCount}`,
    );
  })().catch((error: unknown) => {
    console.error(error instanceof Error ? error.message : String(error));
    process.exitCode = 1;
  });
}
