#!/usr/bin/env bun
// not Bend: b2r's command line. It hands the emitted files to src/out.ts, which asks Bend what may change.
import { existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, dirname, join, resolve } from "node:path";
import { emitRattleCrate } from "./emit_rattle.ts";
import { evmModule, evmPath } from "./evm.ts";
import { pythonModule, pythonPath } from "./python.ts";
import { extractIrModule } from "./ir.ts";
import { loadVerifiedBendBundle, type LoadedBendBundle } from "./loader.ts";
import { commitOutputFiles, type KeptFile, type OutputFile, recordedWasm, WASM_PATH, withGeneratedFiles } from "./out.ts";
import { configure, handleInterrupts, interrupted } from "./parallel.ts";
import { readProcess } from "./read_process.ts";
import { formatProveResult, parseProveArgs, proveCrate } from "./prove.ts";
import { compareGeneratedFiles, formatReceipt, makeReceipt, receiptRefusal, translationLines } from "./receipt.ts";
import { defaultCrateName, parseArgs, type CliArgs } from "./receipt_args.ts";
import { requireReadBack } from "./receipt_readback.ts";
import { setup } from "./setup.ts";
import { validateScalars } from "./validate.ts";
import { compileWasm, cpuEntries, wasmModule } from "./wasm.ts";
import anttLock from "../antt.lock.json" with { type: "json" };
import manifest from "../package.json" with { type: "json" };

const usage = `usage: b2r setup [--antt]
       b2r demo
       b2r batch PLAN.json [--workers N|all]
       b2r verify FILE.bend --proof antt [--require-core] [--clients DIR] [--mutations DIR]
                  [--laws FILE.bend] [--compare native,wasm,rust[,python]] [--compare-harness FILE.bend]
                  [--cases FILE.json] [--receipt NEW.json]
       b2r receipt --kernel FILE.bend --out DIR [--json] [--require-core] [source options]
       b2r prove DIR [options]
       b2r mathlib PROJECT --mathlib DIR --crate DIR [options]
       b2r lean --kernel FILE.bend [--laws FILE.bend] [--proof PROOF.bend] --out FRESH_DIR [--check] [--json]
       b2r --structural --kernel FILE.bend --out DIR [options]

The bend2rattle package installs both b2r and its alias bend2rattle.
  --workers N|all         bound concurrent checks (B2R_WORKERS; default: CPU and memory budget)
  --checker legacy        use the original Bend read-back path (B2R_CHECKER)

setup downloads the Bend compiler that this version is made for, and checks it. Do this once.
Add --antt to also fetch, verify and build the pinned AnTT prover (needs git and Rust ${anttLock.rust_toolchain},
~51 MB in cache plus ~1.5 GB temporary build space, ~8 min on first build).
After setup, run demo to see Bend check a transfer law's translation and reject a change. No Rattle needed.

verify checks a fresh private translation, then proves the laws and any named clients with AnTT.
  Defaults: LAWS.bend and cases.json beside the kernel. Run b2r verify --help for details.

receipt compares an existing structural read-back crate with a fresh translation; it writes nothing.
  Repeat --crate-name, --wire, --laws, --laws-module, --proof or --allow-unproved-laws, --wasm, --evm, --evm-state and --python as used.
  --json                  print one receipt only after all expected text files match byte for byte
  --require-core          refuse any reader function or law; not an AnTT, Rattle or Wasm proof

prove checks specs/Lib.antt and proves the laws in DIR with AnTT alone (macOS and Linux, ARM and x86-64).
  --proof FILE|DIR        also check your own AnTT theorem file(s) against DIR/specs/Lib.antt
  --clients DIR           instead use clients.json, including law bindings, without a cache
  --only-theorems         with --proof, check specs and external declarations, skip generated laws
  --kernel FILE.bend      re-emit from FILE.bend and verify DIR/specs/Lib.antt matches
  --laws FILE.bend        with --kernel, also verify law statements in DIR/proofs/Lib.antt match
  --native-ext EXT,...    native extensions (default: nat; char and string are off)
  --no-native             disable all native extensions
  --no-cache              recheck every dependency without the AnTT cache
  --json                  print results as JSON

mathlib checks a prepared local AnTT project and its imports without a cache.
  --crate DIR [--kernel FILE [--laws FILE | --source-laws FILE]]   repeat per crate
  --laws FILE             rebuild the spec and check standalone law proofs
  --source-laws FILE      rebuild the spec only; do not prove the laws
  --allow-axioms A,B      approve the project's exact axiom list (default: none)
  --native-ext EXT,...    approve the project's exact native list (default: none)
  See docs/mathlib.md for paths, source checks and limits.

lean emits dependency-free Lean 4.37.1 (B2R.lean), runs elaboration and axiom checks, and publishes to a fresh directory.
  --kernel FILE.bend      Bend kernel source file (required)
  --laws FILE.bend        Bend laws file (without --proof, Lean proves laws independently)
  --proof PROOF.bend      Bend proof file only (requires --laws; never Lean proofs)
  --out FRESH_DIR         fresh output directory (or existing directory with --check)
  --check                 compare --out against fresh emission byte for byte and recheck
  --json                  print results as JSON

Translation options:
  --structural            translate the whole language; without it, only a small part
  --read-back             have Bend prove that the result says the same, or write nothing
  --require-core          with --read-back, refuse any reader-attributed function or law
  --laws FILE.bend        translate these laws too
  --laws-module           put the laws in src/laws.rt, one function for each
  --proof FILE.bend       check the proofs of the laws first
  --allow-unproved-laws   accept laws without a proof; Rattle has to find one
  --crate-name NAME       lower case, digits and _ (defaults to the --kernel filename)
  --python                also write python/kernel.py for Python 3.9+ (requires --structural)
  --evm                   write evm/kernel.json: pure Nat/Bool bytecode (requires --structural)
  --evm-state             write one contract that keeps state and pays, for test chain 31337 only
  --wasm                  also write a WebAssembly module for JavaScript; needs rustc
  --check                 write nothing; compare DIR with what would be written
  --version, -h, --help

Other modes and options: https://github.com/audreyt/bend2rattle/blob/main/docs/modes.md`;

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
  if (args.python) emitted.files.push({ relPath: pythonPath, content: pythonModule(ir, cpuEntries(bundle, ir)) });
  if (args.evm) emitted.files.push({ relPath: evmPath, content: evmModule(ir, bundle.libraryNames, args.evmState) });
  let validation: string | undefined;
  if (args.validateScalars) {
    const digest = bundle.inputHashes[basename(args.kernel)];
    if (!digest) throw new TypeError("scalar validation requires a self-contained sibling kernel");
    const validated = await validateScalars(ir, { kernel: args.kernel, digest }, {
      compilerLockPath: args.compilerLock, compilerCacheDir: args.compilerCache,
    });
    emitted.files.push(...validated.files);
    validation = `VALIDATED scalar=${validated.checked.length} ${validated.checked.join(",")}`;
  }

  const kernel = emitted.files.find((f) => f.relPath === "src/kernel.rt")!.content;
  return { files: emitted.files, validation, wasm: args.wasm ? wasmModule(bundle, ir, kernel) : undefined, counts: {
    lawCount: emitted.manifest.laws.length,
    defCount: emitted.manifest.runtime_defs.length,
    adtCount: emitted.manifest.adts.length,
    uncalled: emitted.manifest.uncalled_generic_defs,
  } };
}

function write(files: readonly OutputFile[], dir: string): void {
  for (const file of files) {
    const target = join(dir, file.relPath);
    mkdirSync(dirname(target), { recursive: true });
    writeFileSync(target, file.content, { mode: 0o644 });
  }
}

/** Let the reader turn the specs back into laws about the source. Return them, if Bend proves them all. */
async function readBack(files: readonly OutputFile[], args: CliArgs, proved: boolean) {
  const { compiler } = await import("../checker/book.ts");
  const { formatAttribution, roundtrip, summary } = await import("../checker/roundtrip.ts");
  const dir = mkdtempSync(join(tmpdir(), "bend2rattle-"));
  try {
    write(files, dir);
    const rejectUnsafe = Boolean(args.evm || args.verifySource || (args.readBack && args.laws));
    const report = args.isolateReadBack
      ? await readProcess(dir, args, proved)
      : await roundtrip(await compiler(interrupted), args.kernel, dir, { laws: args.laws, proved, rejectUnsafe });
    requireReadBack(report, Boolean(args.requireCore));
    const proofFiles = readdirSync(join(dir, "roundtrip")).sort().map((name) => {
      const relPath = `roundtrip/${name}`;
      return { relPath, content: readFileSync(join(dir, relPath), "utf8") };
    });
    return { report, files: proofFiles, lines: [...formatAttribution(report), summary(report)] };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

async function translate(args: CliArgs) {
  if (args.requireCore && !(args.structural && args.readBack)) {
    throw new TypeError("--require-core requires --structural --read-back.");
  }
  if (args.readBack && !args.structural) {
    throw new TypeError("--read-back requires --structural. Add --structural to your command.");
  }
  if (args.python && !args.structural) throw new TypeError("--python requires --structural.");
  if (args.evmState && !(args.structural && args.readBack && args.requireCore && args.laws && args.proof)) {
    throw new TypeError("--evm-state requires --structural --read-back --require-core, with --laws and --proof.");
  }
  if (args.evm && !args.structural) throw new TypeError("--evm requires --structural.");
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
    rejectUnsafe: Boolean(args.evm || args.verifySource || (args.readBack && args.laws)),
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
  const back = args.readBack ? await readBack(emitted.files, args, bundle.lawsProved) : undefined;
  const rawFiles: OutputFile[] = [
    ...emitted.files,
    ...(back?.files ?? []),
    ...(wasm?.files ?? []),
  ];
  const outDir = resolve(args.out);
  // --check needs no rustc. A build does, and the manifest records what that rustc made.
  if (wasm && !args.check) rawFiles.push({ relPath: WASM_PATH, content: await compileWasm(wasm) });
  const files = withGeneratedFiles(rawFiles, wasm && args.check ? recordedWasm(outDir) : undefined);
  let kept: KeptFile[] = [];
  const comparedFiles = args.check ? compareGeneratedFiles(outDir, files) : undefined;
  if (!args.check) {
    const inputs = [args.kernel, args.laws, args.proof, args.wire].filter((p): p is string => Boolean(p));
    ({ kept } = commitOutputFiles(outDir, files, inputs));
  }

  const lines = [
    ...(args.evm ? [`EVM ${evmPath} (execution only, not a bytecode proof)`] : []),
    ...(args.python ? [`PYTHON ${pythonPath}`] : []),
    ...(emitted.validation ? [emitted.validation] : []),
    ...(back?.lines ?? []),
  ];
  const source = { inputHashes: bundle.inputHashes, proofVerified: bundle.proofVerified, lawsProved: bundle.lawsProved };
  const summary = { fileCount: files.length, wasm, kept, ...emitted.counts };
  return { summary, comparedFiles, readBack: back?.report, lines, source };
}

export type Translation = Awaited<ReturnType<typeof translate>>;

export async function runBend2Rattle(args: CliArgs) {
  const result = await translate(args);
  for (const line of result.lines) console.log(line);
  return result.summary;
}

if (import.meta.main) {
  let argv = process.argv.slice(2);
  await (async () => {
    if (argv[0] !== "verify") argv = configure(argv);
    handleInterrupts();
    if (argv[0] === "lean") {
      process.exitCode = await (await import("./lean_cli.ts")).leanCli(argv.slice(1));
      return;
    }
    const help = argv.includes("-h") || argv.includes("--help");
    if (argv[0] === "batch" && !help) {
      if (argv.length !== 2 || !argv[1]) throw new TypeError("usage: b2r batch PLAN.json [--workers N|all]");
      return (await import("./batch.ts")).batch(argv[1]);
    }
    if (argv[0] === "verify") {
      if (!help) (await import("../checker/stack.ts")).deepen(import.meta.path);
      process.exitCode = await (await import("./verify.ts")).verifyCli(argv.slice(1), translate);
      return;
    }
    if (argv.length === 0 || (help && (argv[0] !== "receipt" || argv.length === 2))) return console.log(usage);
    if (argv.length === 1 && (argv[0] === "--version" || argv[0] === "-V")) return console.log(manifest.version);
    if (argv[0] === "receipt" || argv.includes("--read-back")) (await import("../checker/stack.ts")).deepen(import.meta.path);
    if (argv[0] === "receipt") {
      const args = parseArgs(argv.slice(1), "receipt");
      const result = await translate(args);
      const receipt = makeReceipt(args, result);
      return console.log(args.json ? JSON.stringify(receipt, null, 2)
        : formatReceipt(receipt, [...result.lines, ...translationLines(args, result.summary)]));
    }
    if (argv[0] === "setup") {
      if (argv.length === 1) return await setup();
      if (argv.length === 2 && (argv[1] === "--antt" || argv[1] === "antt")) return await setup({ antt: true });
      throw new TypeError(`Invalid setup arguments: ${argv.slice(1).join(" ")} (expected setup or setup --antt)`);
    }
    if (argv[0] === "mathlib") {
      process.exitCode = await (await import("./mathlib.ts")).mathlibCli(argv.slice(1));
      return;
    }
    if (argv[0] === "prove") {
      let opts;
      try {
        opts = parseProveArgs(argv.slice(1));
      } catch (err) {
        console.error(err instanceof Error ? err.message : String(err));
        process.exitCode = 2;
        return;
      }
      const result = await proveCrate(opts);
      console.log(opts.json ? JSON.stringify(result, null, 2) : formatProveResult(result));
      process.exitCode = result.exitCode;
      return;
    }
    if (argv[0] === "demo") {
      if (argv.length !== 1) throw new TypeError("The demo takes no arguments. Run b2r demo.");
      return await (await import("./demo.ts")).demo(runBend2Rattle);
    }
    const args = parseArgs(argv, "translate");
    const summary = await runBend2Rattle(args);
    for (const line of translationLines(args, summary)) console.log(line);
  })().catch((error: unknown) => {
    if (argv[0] === "receipt") {
      const refusal = receiptRefusal(error);
      console.error(argv.includes("--json") ? JSON.stringify(refusal) : `Receipt refused: ${refusal.reason}`);
    } else console.error(error instanceof Error ? error.message : String(error));
    process.exitCode = 1;
  });
}
