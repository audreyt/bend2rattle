#!/usr/bin/env bun
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { basename, dirname, join, resolve } from "node:path";
import { emitRattleCrate } from "./emit_rattle.ts";
import { extractIrModule } from "./ir.ts";
import { loadVerifiedBendBundle, type LoadedBendBundle } from "./loader.ts";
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
  recursive?: boolean;
  closures?: boolean;
  dependent?: boolean;
  implementation?: string;
  lawsModule?: boolean;
  structural?: boolean;
}

const switches = new Set(["--allow-unproved-laws", "--check", "--validate-scalars", "--recursive", "--closures", "--dependent", "--laws-module", "--structural"]);
const options = new Set(["--compiler-lock", "--compiler-cache", "--kernel", "--laws", "--proof", "--out", "--crate-name", "--wire", "--implementation"]);

function parseArgs(argv: string[]): CliArgs {
  const map = new Map<string, string>();
  const flags = new Set<string>();
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (!arg || flags.has(arg) || map.has(arg)) throw new TypeError(`Invalid or repeated option: ${arg}`);
    if (switches.has(arg)) {
      flags.add(arg);
      continue;
    }
    const value = argv[++i];
    if (!options.has(arg) || !value || value.startsWith("--")) {
      throw new TypeError(`Invalid CLI argument: ${arg}`);
    }
    map.set(arg, value);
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
    recursive: flags.has("--recursive"),
    closures: flags.has("--closures"),
    dependent: flags.has("--dependent"),
    implementation: map.get("--implementation"),
    lawsModule: flags.has("--laws-module"),
    structural: flags.has("--structural"),
  };
}

async function lower(args: CliArgs, bundle: LoadedBendBundle, wireSource?: string) {
  if (args.closures || args.dependent) {
    if (args.validateScalars || args.allowUnprovedLaws) {
      throw new TypeError("Extension modes require checked input and do not implement --validate-scalars");
    }
    const emitted = args.closures
      ? await (await import("./closures.ts")).emitClosures(bundle, args.crateName, wireSource)
      : await (await import("./dependent.ts")).emitDependent(bundle, args.crateName, wireSource, args.implementation);
    return { files: emitted.files, counts: null };
  }
  const ir = extractIrModule(bundle, { recursive: args.recursive ?? false, structural: args.structural ?? false });
  const emitted = emitRattleCrate(bundle, ir, {
    crateName: args.crateName,
    wireSource,
    lawsSource: args.lawsModule && args.laws ? readFileSync(resolve(args.laws), "utf8") : undefined,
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

  return { files: emitted.files, counts: {
    lawCount: emitted.manifest.laws.length,
    defCount: emitted.manifest.runtime_defs.length,
    adtCount: emitted.manifest.adts.length,
    uncalled: emitted.manifest.uncalled_generic_defs,
  } };
}

export async function runBend2Rattle(args: CliArgs) {
  if (args.implementation !== undefined && !args.dependent) {
    throw new TypeError("--implementation requires --dependent");
  }
  if (args.lawsModule && (!args.laws || args.closures || args.dependent)) {
    throw new TypeError("--laws-module requires --laws, without --closures or --dependent");
  }
  if ([args.closures, args.dependent, args.recursive, args.structural].filter(Boolean).length > 1) {
    throw new TypeError("Choose only one of --recursive, --closures, --dependent, --structural");
  }
  if (!/^[a-z][a-z0-9_]*$/.test(args.crateName)) throw new TypeError("Invalid crate name");
  const bundle = await loadVerifiedBendBundle({
    compilerLockPath: args.compilerLock,
    compilerCacheDir: args.compilerCache,
    kernelPath: args.kernel,
    lawsPath: args.laws,
    proofPath: args.proof,
    allowUnprovedLaws: args.allowUnprovedLaws,
    structural: args.structural,
  });
  const wire = args.wire ? readFileSync(resolve(args.wire), "utf8") : undefined;
  const emitted = await lower(args, bundle, wire);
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

  return { fileCount: emitted.files.length, ...emitted.counts };
}

if (import.meta.main) {
  await (async () => {
    const args = parseArgs(process.argv.slice(2));
    const summary = await runBend2Rattle(args);
    const counts = summary.defCount === undefined ? "" :
      ` adts=${summary.adtCount} defs=${summary.defCount} laws=${summary.lawCount}`;
    console.log(`Bend2Rattle ${args.check ? "CHECKED" : "EMITTED"} crate=${args.crateName} files=${summary.fileCount}${counts}`);
    if (summary.uncalled) console.log(`LEFT OUT ${summary.uncalled.join(", ")}: generic, and nothing uses it at a type`);
  })().catch((error: unknown) => {
    console.error(error instanceof Error ? error.message : String(error));
    process.exitCode = 1;
  });
}
