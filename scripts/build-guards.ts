#!/usr/bin/env bun
/** Build-time only: prove the guard-derivation pass, then emit or verify its
 * executable JS (`src/guards/preconditions.mjs`).
 * This is offline. It uses the exact Bend sources that `b2r setup`
 * fetched and checked, never the self-updating `bend` launcher.
 */
import { existsSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";
import { defaultLock, importBend, resolveCompilerCache, sha256Hex } from "../src/loader.ts";

export const GUARDS_DIR = resolve(import.meta.dir, "..", "src", "guards");
export const PASS = "preconditions.bend";
export const GENERATED = "preconditions.mjs";
export const INPUTS = ["LAWS.bend", "PROOF.bend", PASS] as const;

export type GuardsInputName = (typeof INPUTS)[number];

export interface ProofCheckResult {
  readonly defs: number;
  readonly files: number;
  readonly hols: number;
}

/** Freeze the guard pass sources (with optional in-memory overrides for mutation tests),
 * verify PROOF.bend with zero holes / zero @unsafe / zero foreign imports, and return counts.
 */
export async function verifyGuardsProof(
  overrides: Partial<Record<GuardsInputName, Buffer | string>> = {},
): Promise<{ result: ProofCheckResult; inputs: Record<GuardsInputName, Buffer>; lockVersion: string; lockRevision: string; lockSha256: string; compilerDir: string }> {
  const { lock, lockSha256, compilerDir } = resolveCompilerCache(defaultLock);
  const input = (file: GuardsInputName) => {
    const override = overrides[file];
    return override === undefined ? readFileSync(join(GUARDS_DIR, file)) : Buffer.from(override);
  };
  const inputs = { "LAWS.bend": input("LAWS.bend"), "PROOF.bend": input("PROOF.bend"), [PASS]: input(PASS) };

  const scratch = mkdtempSync(join(tmpdir(), "bend2rattle-guards-proof-"));
  try {
    for (const file of INPUTS) {
      const bytes = inputs[file];
      for (const line of bytes.toString().split("\n")) {
        if (!/^\s*import\b/.test(line)) continue;
        if (/^import Base\s*(?:#.*)?$/.test(line)) continue;
        const local = /^import (\.\/\S+\.bend) as [A-Za-z_]\w*\s*(?:#.*)?$/.exec(line);
        if (!local || !INPUTS.some((input) => resolve(scratch, input) === resolve(scratch, dirname(file), local[1]!))) {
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
      [...INPUTS.map((file) => join(scratch, file)), join(compilerDir, "bend2/base.bend")]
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

async function generate(write: boolean): Promise<void> {
  const { result, inputs, lockVersion, lockRevision, lockSha256, compilerDir } = await verifyGuardsProof();
  const scratch = mkdtempSync(join(tmpdir(), "bend2rattle-guards-emit-"));
  try {
    writeFileSync(join(scratch, PASS), inputs[PASS]);
    const compiler: unknown = await import(pathToFileURL(join(compilerDir, "bend2/main.ts")).href);
    if (!compiler || typeof compiler !== "object" || !("load" in compiler) || typeof compiler.load !== "function") {
      throw new Error("Bend compiler does not export load");
    }
    const module: unknown = await compiler.load(pathToFileURL(join(scratch, PASS)).href, {}, () => {
      throw new Error("Bend compiler unexpectedly delegated the guard pass import");
    });
    if (!module || typeof module !== "object" || !("source" in module) || typeof module.source !== "string") {
      throw new Error("Bend compiler emitted no module source");
    }
    const hashes = INPUTS.map((file) => ` * ${file}: ${sha256Hex(inputs[file])}`).join("\n");
    const license = readFileSync(join(compilerDir, "LICENSE"), "utf8");
    const generated = `/** GENERATED by scripts/build-guards.ts; do not edit.\n * Bend ${lockVersion} (${lockRevision})\n * Compiler lock: ${lockSha256}\n${hashes}\n * Pass source: src/guards/preconditions.bend; JavaScript runtime emitted by Bend.\n */\n/* Bend compiler runtime license (Apache-2.0):\n${license.replaceAll("*/", "* /")}\n */\n${module.source}`;
    for (const file of INPUTS) {
      if (!readFileSync(join(GUARDS_DIR, file)).equals(inputs[file])) {
        throw new Error(`Bend input changed during generation: ${file}`);
      }
    }
    if (sha256Hex(readFileSync(defaultLock)) !== lockSha256) {
      throw new Error("Compiler pin changed during generation");
    }
    const target = join(GUARDS_DIR, GENERATED);
    if (write) {
      const temporary = `${target}.${process.pid}.tmp`;
      try {
        writeFileSync(temporary, generated, { mode: 0o644 });
        renameSync(temporary, target);
      } finally {
        rmSync(temporary, { force: true });
      }
    } else if (!existsSync(target) || readFileSync(target, "utf8") !== generated) {
      throw new Error(`${GENERATED} is missing or stale; run bun scripts/build-guards.ts --write`);
    }
    console.log(
      `GUARDS_BUILD bend=${lockVersion} defs=${result.defs} hols=${result.hols} unsafe=0 files=${result.files} status=${write ? "written" : "byte-identical"}`,
    );
  } finally {
    if (!scratch.startsWith(resolve(tmpdir()) + sep)) throw new Error("Unsafe Bend scratch cleanup path");
    rmSync(scratch, { recursive: true, force: true });
  }
}

async function main(): Promise<void> {
  const args = process.argv.slice(2);
  if (args.length !== 1 || !["--write", "--check"].includes(args[0]!)) {
    throw new Error("usage: bun scripts/build-guards.ts --write | --check");
  }
  await generate(args[0] === "--write");
}

if (import.meta.main) {
  await main().catch((error: unknown) => {
    console.error(error instanceof Error ? error.message : String(error));
    process.exitCode = 1;
  });
}
