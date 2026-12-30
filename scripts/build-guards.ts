// not Bend: runs the pinned Bend compiler on the kernels that ship as JavaScript.
/** Build-time only: prove the guard-derivation pass and the rule for files under
 * --out, then emit or verify their executable JS (`src/guards/preconditions.mjs`,
 * `src/retention/kernel.mjs`).
 * This is offline. It uses the exact Bend sources that `b2r setup`
 * fetched and checked, never the self-updating `bend` launcher.
 */
import { existsSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";
import { defaultLock, importBend, resolveCompilerCache, sha256Hex } from "../src/loader.ts";

/** A Bend kernel next to its LAWS.bend and PROOF.bend, all in src/NAME. */
interface Unit {
  readonly name: string;
  readonly pass: string;
  readonly generated: string;
}

const GUARDS: Unit = { name: "guards", pass: "preconditions.bend", generated: "preconditions.mjs" };
export const RETENTION: Unit = { name: "retention", pass: "kernel.bend", generated: "kernel.mjs" };
export const unitDir = (unit: Unit) => resolve(import.meta.dir, "..", "src", unit.name);
export const GUARDS_DIR = unitDir(GUARDS);
export const PASS = GUARDS.pass;

export interface ProofCheckResult {
  readonly defs: number;
  readonly files: number;
  readonly hols: number;
}

/** Freeze the sources of a kernel (with optional in-memory overrides for mutation tests),
 * verify PROOF.bend with zero holes / zero @unsafe / zero foreign imports, and return counts.
 */
export async function verifyGuardsProof(
  overrides: Readonly<Record<string, Buffer | string>> = {}, unit = GUARDS,
): Promise<{ result: ProofCheckResult; inputs: ReadonlyMap<string, Buffer>; lockVersion: string; lockRevision: string; lockSha256: string; compilerDir: string }> {
  const { lock, lockSha256, compilerDir } = resolveCompilerCache(defaultLock);
  const inputs = new Map(["LAWS.bend", "PROOF.bend", unit.pass].map((file) =>
    [file, Buffer.from(overrides[file] ?? readFileSync(join(unitDir(unit), file)))]));

  const scratch = mkdtempSync(join(tmpdir(), `bend2rattle-${unit.name}-proof-`));
  try {
    for (const [file, bytes] of inputs) {
      for (const line of bytes.toString().split("\n")) {
        if (!/^\s*import\b/.test(line)) continue;
        if (/^import Base\s*(?:#.*)?$/.test(line)) continue;
        const local = /^import (\.\/\S+\.bend) as [A-Za-z_]\w*\s*(?:#.*)?$/.exec(line);
        if (!local || ![...inputs.keys()].some((input) => resolve(scratch, input) === resolve(scratch, dirname(file), local[1]!))) {
          throw new Error(`Nonlocal or foreign Bend import in ${file}: ${line}`);
        }
      }
      mkdirSync(dirname(join(scratch, file)), { recursive: true });
      writeFileSync(join(scratch, file), bytes);
    }

    const checker = await importBend(compilerDir);
    const book = checker.book_nil();
    const seen = new Map<string, string | null>();
    try {
      await checker.book_load(book, join(scratch, "PROOF.bend"), "", seen);
      checker.book_valid(book);
    } catch (error) {
      throw new Error(`Bend proof rejected:\n${checker.err_show(error)}`, { cause: error });
    }
    if (book.hols !== 0) {
      throw new Error(`Bend proof incomplete: ${book.hols} holes or laws without a proof`);
    }
    let defs = 0;
    for (const [name, definition] of Object.entries(book.tlds)) {
      if (definition.$ === "Def" && !definition.b) {
        defs++;
        if (definition.u || definition.i !== undefined) {
          throw new Error(`Bend proof includes unsafe/foreign definition: ${name}`);
        }
      }
    }
    const allowed: Record<string, true> = Object.fromEntries(
      [...[...inputs.keys()].map((file) => join(scratch, file)), join(compilerDir, "bend2/base.bend")]
        .map((file) => [realpathSync(file), true]),
    );
    if (seen.size !== Object.keys(allowed).length || [...seen.keys()].some((file) => !Object.hasOwn(allowed, file))) {
      throw new Error(`Bend proof import graph differs from the pinned pass/LAWS/PROOF/Base graph: ${JSON.stringify([...seen.keys()])}`);
    }
    return {
      result: { defs, files: seen.size, hols: book.hols },
      inputs,
      lockVersion: lock.version,
      lockRevision: lock.revision,
      lockSha256,
      compilerDir,
    };
  } finally {
    if (!scratch.startsWith(resolve(tmpdir()) + sep)) throw new Error("Unsafe Bend scratch cleanup path");
    rmSync(scratch, { recursive: true, force: true });
  }
}

/** The JavaScript that the pinned Bend emits for this text of a kernel. It reads no laws. */
export async function emitKernel(unit: Unit, text: Buffer | string): Promise<string> {
  const { compilerDir } = resolveCompilerCache(defaultLock);
  const scratch = mkdtempSync(join(tmpdir(), `bend2rattle-${unit.name}-emit-`));
  try {
    const file = join(scratch, unit.pass);
    writeFileSync(file, text);
    const compiler: unknown = await import(pathToFileURL(join(compilerDir, "bend2/main.ts")).href);
    if (!compiler || typeof compiler !== "object" || !("load" in compiler) || typeof compiler.load !== "function") {
      throw new Error("Bend compiler does not export load");
    }
    const module: unknown = await compiler.load(pathToFileURL(file).href, {}, () => {
      throw new Error("Bend compiler unexpectedly delegated the kernel import");
    });
    if (!module || typeof module !== "object" || !("source" in module) || typeof module.source !== "string") {
      throw new Error("Bend compiler emitted no module source");
    }
    return module.source;
  } finally {
    if (!scratch.startsWith(resolve(tmpdir()) + sep)) throw new Error("Unsafe Bend scratch cleanup path");
    rmSync(scratch, { recursive: true, force: true });
  }
}

/** Prove a kernel, then give the text of the module that belongs next to it. */
export async function renderKernel(unit: Unit): Promise<{ text: string; summary: string }> {
  const { result, inputs, lockVersion, lockRevision, lockSha256, compilerDir } = await verifyGuardsProof({}, unit);
  const kernel = inputs.get(unit.pass);
  if (!kernel) throw new Error(`No source for ${unit.pass}`);
  const source = await emitKernel(unit, kernel);
  const hashes = [...inputs].map(([file, bytes]) => ` * ${file}: ${sha256Hex(bytes)}`).join("\n");
  const license = readFileSync(join(compilerDir, "LICENSE"), "utf8");
  for (const [file, bytes] of inputs) {
    if (!readFileSync(join(unitDir(unit), file)).equals(bytes)) {
      throw new Error(`Bend input changed during generation: ${file}`);
    }
  }
  if (sha256Hex(readFileSync(defaultLock)) !== lockSha256) {
    throw new Error("Compiler pin changed during generation");
  }
  return {
    text: `/** GENERATED by scripts/build-guards.ts; do not edit.\n * Bend ${lockVersion} (${lockRevision})\n * Compiler lock: ${lockSha256}\n${hashes}\n * Pass source: src/${unit.name}/${unit.pass}; JavaScript runtime emitted by Bend.\n */\n/* Bend compiler runtime license (Apache-2.0):\n${license.replaceAll("*/", "* /")}\n */\n${source}`,
    summary: `${unit.name.toUpperCase()}_BUILD bend=${lockVersion} defs=${result.defs} hols=${result.hols} unsafe=0 files=${result.files}`,
  };
}

async function generate(unit: Unit, write: boolean): Promise<void> {
  const { text, summary } = await renderKernel(unit);
  const target = join(unitDir(unit), unit.generated);
  if (write) {
    const temporary = `${target}.${process.pid}.tmp`;
    try {
      writeFileSync(temporary, text, { mode: 0o644 });
      renameSync(temporary, target);
    } finally {
      rmSync(temporary, { force: true });
    }
  } else if (!existsSync(target) || readFileSync(target, "utf8") !== text) {
    throw new Error(`${unit.generated} is missing or stale; run bun scripts/build-guards.ts --write`);
  }
  console.log(`${summary} status=${write ? "written" : "byte-identical"}`);
}

async function main(): Promise<void> {
  const args = process.argv.slice(2);
  if (args.length !== 1 || !["--write", "--check"].includes(args[0]!)) {
    throw new Error("usage: bun scripts/build-guards.ts --write | --check");
  }
  for (const unit of [GUARDS, RETENTION]) await generate(unit, args[0] === "--write");
}

if (import.meta.main) {
  await main().catch((error: unknown) => {
    console.error(error instanceof Error ? error.message : String(error));
    process.exitCode = 1;
  });
}
