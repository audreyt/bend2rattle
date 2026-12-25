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
  --crate-name NAME       lower case, digits and _
  --wasm                  also write a WebAssembly module for JavaScript; needs rustc
  --check                 write nothing; compare DIR with what would be written
  --version, --help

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
    compilerLock: map.get("--compiler-lock") ?? defaultLock,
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
    readBack: flags.has("--read-back"),
    wasm: flags.has("--wasm"),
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
      throw new Error(["--read-back wrote nothing. Bend did not confirm:", ...open.map((p) => `  ${p.name}: ${p.reason.replace(/\s+/g, " ").slice(0, 300)}`)].join("\n"));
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
  if (args.readBack && !args.structural) throw new TypeError("--read-back requires --structural");
  if (args.wasm && !args.structural) throw new TypeError("--wasm requires --structural");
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
  const { wasm } = emitted;
  if (wasm && !wasm.exported.length) {
    throw new Error(["--wasm wrote nothing. JavaScript can call no function of this file:", ...wasm.leftOut.map((d) => `  ${d.name}: ${d.reason}`)].join("\n"));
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
        throw new Error(`Generated file missing in --check mode: ${file.relPath}`);
      }
      const existing = readFileSync(target, "utf8");
      if (existing !== file.content) {
        throw new Error(`Generated file differs from emitted bytes: ${file.relPath}`);
      }
    }
  } else {
    // Another rustc gives other bytes, so --check leaves these out.
    if (wasm) files.push({ relPath: "wasm/index.wasm", content: await compileWasm(wasm) });
    write(files, outDir);
  }

  return { fileCount: files.length, wasm, ...emitted.counts };
}

if (import.meta.main) {
  const argv = process.argv.slice(2);
  if (argv.includes("--read-back")) (await import("../checker/stack.ts")).deepen(import.meta.path);
  await (async () => {
    if (argv.length === 1) {
      if (argv[0] === "setup") return await setup();
      if (argv[0] === "--version") return console.log(manifest.version);
      if (argv[0] === "--help") return console.log(usage);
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
