#!/usr/bin/env bun
// not Bend: build-time driver that checks policy proofs with pinned Bend and emits their JavaScript.
import { existsSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";
import { defaultLock, importBend, loadVerifiedBendBundle, resolveCompilerCache, sha256Hex } from "../src/loader.ts";
import { extractIrModule } from "../src/ir.ts";
import { pythonCpuPolicy } from "../src/python.ts";

const REPO = resolve(import.meta.dir, "..");
export const POLICY_DIR = join(REPO, "checker/policy");
export const PASS = "base_unsafe.bend";
export const GENERATED = "base_unsafe.mjs";
export const INPUTS = ["LAWS.bend", "PROOF.bend", PASS] as const;

export type PolicyInputName = (typeof INPUTS)[number];

export interface ProofCheckResult {
  readonly defs: number;
  readonly files: number;
  readonly hols: number;
}

export async function verifyPolicyProof(
  overrides: Partial<Record<PolicyInputName, Buffer | string>> = {},
) {
  return checkPolicy(POLICY_DIR, PASS, overrides);
}

async function checkPolicy(dir: string, pass: string, overrides: Partial<Record<string, Buffer | string>>) {
  const files = ["LAWS.bend", "PROOF.bend", pass];
  const { lock, lockSha256, compilerDir } = resolveCompilerCache(defaultLock);
  const input = (file: string) => {
    const override = overrides[file];
    return override === undefined ? readFileSync(join(dir, file)) : Buffer.from(override);
  };
  const inputs = Object.fromEntries(files.map(file => [file, input(file)]));

  const scratch = mkdtempSync(join(tmpdir(), "bend2rattle-policy-proof-"));
  try {
    for (const file of files) {
      const bytes = inputs[file]!;
      for (const line of bytes.toString().split("\n")) {
        if (!/^\s*import\b/.test(line)) continue;
        if (/^import Base\s*(?:#.*)?$/.test(line)) continue;
        const local = /^import (\.\/\S+\.bend) as [A-Za-z_]\w*\s*(?:#.*)?$/.exec(line);
        if (!local || !files.some((entry) => resolve(scratch, entry) === resolve(scratch, dirname(file), local[1]!))) {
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
      [...files.map((file) => join(scratch, file)), join(compilerDir, "bend2/base.bend")]
        .map((file) => [realpathSync(file), true]),
    );
    if (seen.size !== Object.keys(allowed).length || [...seen.keys()].some((file) => !Object.hasOwn(allowed, file))) {
      throw new Error(`Bend proof import graph differs from pinned policy/LAWS/PROOF/Base graph: ${JSON.stringify([...seen.keys()])}`);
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

async function generate(write: boolean, directory: string, pass: string, targetName: string): Promise<void> {
  const { result, inputs, lockVersion, lockRevision, lockSha256, compilerDir } = await checkPolicy(join(REPO, directory), pass, {});
  const scratch = mkdtempSync(join(tmpdir(), "bend2rattle-policy-emit-"));
  try {
    writeFileSync(join(scratch, pass), inputs[pass]!);
    const compiler: unknown = await import(pathToFileURL(join(compilerDir, "bend2/main.ts")).href);
    if (!compiler || typeof compiler !== "object" || !("load" in compiler) || typeof compiler.load !== "function") {
      throw new Error("Bend compiler does not export load");
    }
    const module: unknown = await compiler.load(pathToFileURL(join(scratch, pass)).href, {}, () => {
      throw new Error("Bend compiler unexpectedly delegated the policy import");
    });
    if (!module || typeof module !== "object" || !("source" in module) || typeof module.source !== "string") {
      throw new Error("Bend compiler emitted no module source");
    }
    const hashes = Object.keys(inputs).map((file) => ` * ${file}: ${sha256Hex(inputs[file]!)}`).join("\n");
    const license = readFileSync(join(compilerDir, "LICENSE"), "utf8");
    const generated = `/** GENERATED by scripts/build-policy.ts; do not edit.\n * Bend ${lockVersion} (${lockRevision})\n * Compiler lock: ${lockSha256}\n${hashes}\n * Policy source: ${directory}/${pass}; JavaScript runtime emitted by Bend.\n */\n/* Bend compiler runtime license (Apache-2.0):\n${license.replaceAll("*/", "* /")}\n */\n${module.source}`;
    artifact(write, directory, targetName, generated);
    if (directory === "src/policy/cpu") {
      const bundle = await loadVerifiedBendBundle({ compilerLockPath: defaultLock, kernelPath: join(scratch, pass), structural: true });
      artifact(write, directory, "policy.py", pythonCpuPolicy(extractIrModule(bundle, { structural: true })));
    }
    console.log(
      `POLICY_BUILD bend=${lockVersion} defs=${result.defs} hols=${result.hols} unsafe=0 files=${result.files} status=${write ? "written" : "byte-identical"}`,
    );
  } finally {
    if (!scratch.startsWith(resolve(tmpdir()) + sep)) throw new Error("Unsafe Bend scratch cleanup path");
    rmSync(scratch, { recursive: true, force: true });
  }
}

function artifact(write: boolean, directory: string, targetName: string, generated: string) {
  const target = join(REPO, directory, targetName);
  if (write) {
    const temporary = `${target}.${process.pid}.tmp`;
    try {
      writeFileSync(temporary, generated, { mode: 0o644 });
      renameSync(temporary, target);
    } finally {
      rmSync(temporary, { force: true });
    }
  } else if (!existsSync(target) || readFileSync(target, "utf8") !== generated) {
    throw new Error(`${directory}/${targetName} is missing or stale; run bun scripts/build-policy.ts --write`);
  }
}

async function main(): Promise<void> {
  const args = process.argv.slice(2);
  if (args.length !== 1 || !["--write", "--check"].includes(args[0]!)) {
    throw new Error("usage: bun scripts/build-policy.ts --write | --check");
  }
  const write = args[0] === "--write";
  await generate(write, "checker/policy", PASS, GENERATED);
  await generate(write, "src/policy/targets", "targets.bend", "targets.mjs");
  await generate(write, "src/policy/cpu", "kernel.bend", "policy.mjs");
  await generate(write, "scripts/boundary", "boundary.bend", "boundary.mjs");
  await generate(write, "src/policy/evm", "opcodes.bend", "opcodes.mjs");
}

if (import.meta.main) {
  await main().catch((error: unknown) => {
    console.error(error instanceof Error ? error.message : String(error));
    process.exitCode = 1;
  });
}
