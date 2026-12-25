#!/usr/bin/env bun
import { existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, dirname, join, resolve } from "node:path";
import { emitRattleCrate } from "./emit_rattle.ts";
import { extractIrModule } from "./ir.ts";
import { defaultLock, loadVerifiedBendBundle, type LoadedBendBundle } from "./loader.ts";
import { setup } from "./setup.ts";
import { validateScalars } from "./validate.ts";
import { compileWasm, wasmModule } from "./wasm.ts";
import manifest from "../package.json" with { type: "json" };

const usage = `usage: bend2rattle setup
       bend2rattle --structural --kernel FILE.bend --out DIR [options]

setup downloads the Bend compiler that this version is made for, and checks it. Do this once.

  --structural            translate the whole language; without it, only a small part
  --read-back             have Bend prove that the result says the same, or write nothing
  --laws FILE.bend        translate these laws too
  --laws-module           put the laws in src/laws.rt, one function for each
  --proof FILE.bend       check the proofs of the laws first
  --allow-unproved-laws   accept laws without a proof; Rattle has to find one
  --crate-name NAME       lower case, digits and _ (defaults to the --kernel filename)
  --wasm                  also write a WebAssembly module for JavaScript; needs rustc
  --check                 write nothing; compare DIR with what would be written
  --version, -h, --help

Other modes and options: https://github.com/audreyt/bend2rattle/blob/main/docs/modes.md`;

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
  readBack?: boolean;
  wasm?: boolean;
}

const switches = new Set(["--allow-unproved-laws", "--check", "--validate-scalars", "--recursive", "--closures", "--dependent", "--laws-module", "--structural", "--read-back", "--wasm"]);
const options = new Set(["--compiler-lock", "--compiler-cache", "--kernel", "--laws", "--proof", "--out", "--crate-name", "--wire", "--implementation"]);

function defaultCrateName(kernelPath: string): string {
  const stem = basename(kernelPath).replace(/\.[^.]+$/, "");
  const cleaned = stem.toLowerCase().replace(/[^a-z0-9_]+/g, "_").replace(/^_+|_+$/g, "");
  if (!cleaned) return "kernel";
  return /^[a-z]/.test(cleaned) ? cleaned : `k_${cleaned}`;
}

function parseArgs(argv: string[]): CliArgs {
  const map = new Map<string, string>();
  const flags = new Set<string>();
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (!arg || flags.has(arg) || map.has(arg)) {
      throw new TypeError(`Option ${arg} was passed more than once. Pass each option at most once (run --help for usage).`);
    }
    if (switches.has(arg)) {
      flags.add(arg);
      continue;
    }
    if (!options.has(arg)) {
      if (!arg.startsWith("-")) {
        throw new TypeError(`Unexpected positional argument: ${arg}. Pass input with --kernel FILE.bend --out DIR (run bend2rattle --help for usage).`);
      }
      throw new TypeError(`Unknown CLI option: ${arg}. Run bend2rattle --help to see supported options.`);
    }
    const value = argv[++i];
    if (!value || value.startsWith("--")) {
      throw new TypeError(`Option ${arg} requires a value. Run bend2rattle --help for usage.`);
    }
    map.set(arg, value);
  }
  const required = (k: string, placeholder: string): string => {
    const v = map.get(k);
    if (!v) throw new Error(`Missing required option: ${k} ${placeholder}. Pass --kernel FILE.bend --out DIR (or run --help for usage).`);
    return v;
  };
  const kernel = required("--kernel", "FILE.bend");
  return {
    compilerLock: map.get("--compiler-lock") ?? defaultLock,
    compilerCache: map.get("--compiler-cache"),
    kernel,
    laws: map.get("--laws"),
    proof: map.get("--proof"),
    out: required("--out", "DIR"),
    crateName: map.get("--crate-name") ?? defaultCrateName(kernel),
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
    readBack: flags.has("--read-back"),
    wasm: flags.has("--wasm"),
  };
}

async function lower(args: CliArgs, bundle: LoadedBendBundle, wireSource?: string) {
  if (args.closures || args.dependent) {
    const emitted = args.closures
      ? await (await import("./closures.ts")).emitClosures(bundle, args.crateName, wireSource)
      : await (await import("./dependent.ts")).emitDependent(bundle, args.crateName, wireSource, args.implementation);
    return { files: emitted.files, counts: null, wasm: undefined };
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

  const kernel = emitted.files.find((f) => f.relPath === "src/kernel.rt")!.content;
  return { files: emitted.files, wasm: args.wasm ? wasmModule(bundle, ir, kernel) : undefined, counts: {
    lawCount: emitted.manifest.laws.length,
    defCount: emitted.manifest.runtime_defs.length,
    adtCount: emitted.manifest.adts.length,
    uncalled: emitted.manifest.uncalled_generic_defs,
  } };
}

interface OutputFile { readonly relPath: string; readonly content: string | Uint8Array }

const GENERATED_DIRS = ["src", "specs", "proofs", "roundtrip", "wasm", "validation"] as const;
const GENERATED_FILES = ["BUILD.bazel", "bend2rattle.manifest.json"] as const;

function cleanGenerated(outDir: string, inputs: readonly string[]): void {
  const dirs = GENERATED_DIRS.map((d) => join(outDir, d));
  const files = GENERATED_FILES.map((f) => join(outDir, f));
  for (const input of inputs) {
    const abs = resolve(input);
    if (files.includes(abs) || dirs.some((d) => abs === d || abs.startsWith(`${d}/`))) {
      throw new Error(`--out directory ${outDir} overlaps with input file ${input}; choose a separate --out directory.`);
    }
  }
  for (const dir of dirs) rmSync(dir, { recursive: true, force: true });
  for (const file of files) rmSync(file, { force: true });
}

function write(files: readonly OutputFile[], dir: string): void {
  for (const file of files) {
    const target = join(dir, file.relPath);
    mkdirSync(dirname(target), { recursive: true });
    writeFileSync(target, file.content, { mode: 0o644 });
  }
}

/** Let the reader turn the specs back into laws about the source. Return them, if Bend proves them all. */
async function readBack(files: readonly OutputFile[], kernel: string, laws: string | undefined, proved: boolean): Promise<OutputFile[]> {
  const { compiler } = await import("../checker/book.ts");
  const { formatAttribution, roundtrip, summary } = await import("../checker/roundtrip.ts");
  const dir = mkdtempSync(join(tmpdir(), "bend2rattle-"));
  try {
    write(files, dir);
    const report = await roundtrip(await compiler(), kernel, dir, { laws, proved });
    const open = [...report.unread, ...report.outside];
    if (open.length || report.confirmed !== report.equations) {
      throw new Error([
        "--read-back wrote nothing. Bend did not confirm:",
        ...open.map((p) => `  ${p.name}: ${p.reason.replace(/\s+/g, " ").slice(0, 300)}`),
        "Re-run without --read-back to emit without Bend's check, or see docs/roundtrip.md.",
      ].join("\n"));
    }
    for (const line of formatAttribution(report)) console.log(line);
    console.log(summary(report));
    return readdirSync(join(dir, "roundtrip")).sort().map((name) => {
      const relPath = join("roundtrip", name);
      return { relPath, content: readFileSync(join(dir, relPath), "utf8") };
    });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

export async function runBend2Rattle(args: CliArgs) {
  if (args.readBack && !args.structural) {
    throw new TypeError("--read-back requires --structural. Add --structural to your command.");
  }
  if (args.wasm && !args.structural) {
    throw new TypeError("--wasm requires --structural. Add --structural to your command.");
  }
  if (args.implementation !== undefined && !args.dependent) {
    throw new TypeError("--implementation requires --dependent. Add --dependent or remove --implementation.");
  }
  if ([args.closures, args.dependent, args.recursive, args.structural].filter(Boolean).length > 1) {
    throw new TypeError("Choose only one of --recursive, --closures, --dependent, --structural.");
  }
  if (args.closures || args.dependent) {
    const mode = args.closures ? "--closures" : "--dependent";
    if (args.laws || args.proof || args.allowUnprovedLaws || args.lawsModule) {
      throw new TypeError(`${mode} does not translate laws (--laws, --proof, --allow-unproved-laws, --laws-module); use --structural --laws LAWS.bend instead.`);
    }
    if (args.validateScalars) {
      throw new TypeError(`${mode} does not support --validate-scalars; use default mode or --structural --read-back instead.`);
    }
  }
  if (args.lawsModule && !args.laws) {
    throw new TypeError("--laws-module requires --laws FILE.bend. Pass --laws FILE.bend alongside --laws-module.");
  }
  if (args.allowUnprovedLaws && !args.laws) {
    throw new TypeError("--allow-unproved-laws requires --laws FILE.bend. Pass --laws FILE.bend or remove --allow-unproved-laws.");
  }
  if (!/^[a-z][a-z0-9_]*$/.test(args.crateName)) {
    const suggestion = defaultCrateName(args.crateName);
    throw new TypeError(
      `Invalid --crate-name '${args.crateName}': must start with a lowercase ASCII letter and contain only lowercase letters, digits, and '_' (e.g. --crate-name ${suggestion}).`,
    );
  }
  const bundle = await loadVerifiedBendBundle({
    compilerLockPath: args.compilerLock,
    compilerCacheDir: args.compilerCache,
    kernelPath: args.kernel,
    lawsPath: args.laws,
    proofPath: args.proof,
    allowUnprovedLaws: args.allowUnprovedLaws,
    structural: args.structural,
  });
  if (args.wire && !existsSync(resolve(args.wire))) {
    throw new Error(`Wire file not found: ${args.wire}. Check the path passed to --wire.`);
  }
  const wire = args.wire ? readFileSync(resolve(args.wire), "utf8") : undefined;
  const emitted = await lower(args, bundle, wire);
  const { wasm } = emitted;
  if (wasm && !wasm.exported.length) {
    throw new Error([
      "--wasm wrote nothing. JavaScript can call no function of this file:",
      ...wasm.leftOut.map((d) => `  ${d.name}: ${d.reason}`),
      "Add a top-level function with WebAssembly-supported types (or remove --wasm). See docs/wasm.md.",
    ].join("\n"));
  }
  const files: OutputFile[] = [
    ...emitted.files,
    ...(args.readBack ? await readBack(emitted.files, args.kernel, args.laws, bundle.lawsProved) : []),
    ...(wasm?.files ?? []),
  ];
  const outDir = resolve(args.out);
  if (args.check) {
    for (const file of files) {
      const target = join(outDir, file.relPath);
      if (!existsSync(target)) {
        throw new Error(`Generated file missing in --check mode: ${file.relPath}. Re-run without --check to regenerate ${outDir}.`);
      }
      const existing = readFileSync(target, "utf8");
      if (existing !== file.content) {
        throw new Error(`Generated file differs from emitted bytes: ${file.relPath}. Re-run without --check to update ${outDir}.`);
      }
    }
  } else {
    // Another rustc gives other bytes, so --check leaves these out.
    if (wasm) files.push({ relPath: "wasm/index.wasm", content: await compileWasm(wasm) });
    const inputs = [args.kernel, args.laws, args.proof, args.wire].filter((p): p is string => Boolean(p));
    cleanGenerated(outDir, inputs);
    write(files, outDir);
  }

  return { fileCount: files.length, wasm, ...emitted.counts };
}

if (import.meta.main) {
  const argv = process.argv.slice(2);
  if (argv.includes("--read-back")) (await import("../checker/stack.ts")).deepen(import.meta.path);
  await (async () => {
    if (argv.length === 0 || argv.includes("-h") || argv.includes("--help")) return console.log(usage);
    if (argv.length === 1) {
      if (argv[0] === "setup") return await setup();
      if (argv[0] === "--version" || argv[0] === "-V") return console.log(manifest.version);
    }
    const args = parseArgs(argv);
    const summary = await runBend2Rattle(args);
    const counts = summary.defCount === undefined ? "" :
      ` adts=${summary.adtCount} defs=${summary.defCount} laws=${summary.lawCount}`;
    console.log(`Bend2Rattle ${args.check ? "CHECKED" : "EMITTED"} crate=${args.crateName} files=${summary.fileCount}${counts}`);
    if (summary.wasm) {
      console.log(`WASM wasm/index.js functions=${summary.wasm.exported.length}`);
      for (const { name, reason } of summary.wasm.leftOut) console.log(`NOT IN WASM ${name}: ${reason}`);
      for (const { fn, reason } of summary.wasm.kernels) console.log(reason ? `NOT ON THE GPU ${fn}: ${reason}` : `ON THE GPU ${fn}`);
    }
    if (summary.uncalled) console.log(`LEFT OUT ${summary.uncalled.join(", ")}: generic, and nothing uses it at a type`);
  })().catch((error: unknown) => {
    console.error(error instanceof Error ? error.message : String(error));
    process.exitCode = 1;
  });
}
