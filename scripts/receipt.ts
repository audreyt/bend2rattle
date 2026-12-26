#!/usr/bin/env bun
import { lstatSync } from "node:fs";
import { join } from "node:path";
import { parseArgs } from "node:util";
import { deepen } from "../checker/stack.ts";

const path = { type: "string" } as const;
const flag = { type: "boolean" } as const;

function receipt(args: string[]): string {
  const { values } = parseArgs({
    args,
    options: {
      kernel: path, out: path, "crate-name": path, wire: path,
      laws: path, "laws-module": flag, proof: path, "allow-unproved-laws": flag,
      wasm: flag,
    },
  });
  if (!values.kernel || !values.out) {
    throw new TypeError("Usage: bun scripts/receipt.ts --kernel FILE.bend --out CRATE [options from docs/receipt.md]");
  }
  if (values.proof && values["allow-unproved-laws"]) {
    throw new TypeError("Choose --proof or --allow-unproved-laws, not both.");
  }

  // The CLI prints CHECKED and ROUNDTRIP before it compares the files.
  // Never forward that partial output, even when the proofs themselves passed.
  const cli = join(import.meta.dir, "../src/cli.ts");
  const run = Bun.spawnSync([process.execPath, cli, "--structural", "--read-back", "--check", ...args], {
    env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 20_000,
  });
  if (!run.success) {
    throw new Error(run.stderr.toString().trim() || "The CLI did not finish successfully (20 second limit).");
  }
  const output = run.stdout.toString().trimEnd();
  if (!/^Bend2Rattle CHECKED crate=/m.test(output) || !/^ROUNDTRIP /m.test(output)) {
    throw new Error("Missing final crate comparison or read-back summary.");
  }

  // --check compares the Wasm sources and bindings, never the compiled binary.
  if (values.wasm) {
    const binary = lstatSync(join(values.out, "wasm/index.wasm"));
    if (!binary.isFile() || !binary.size) throw new Error("Expected a nonempty file at wasm/index.wasm.");
  }
  return [
    `Translation: expected text files in ${JSON.stringify(values.out)} match a fresh translation of ${JSON.stringify(values.kernel)}.`,
    values.proof ? "Source laws: Bend checked the supplied proof."
      : values["allow-unproved-laws"] ? "Source laws: unproved laws allowed. No proof claimed."
      : "Source laws: no separate proof supplied.",
    "Rattle machine-code proof: not run.",
    ...(values.wasm ? ["Wasm binary: present but unchecked. GPU execution: not tested."] : []),
    ...(/^LEFT OUT /m.test(output) ? [] : ["Omitted generics: none reported."]),
    "Bend read-back: core = Bend core, reader = TypeScript fallback.",
    output,
  ].join("\n");
}

if (import.meta.main) {
  deepen(import.meta.path);
  try {
    console.log(receipt(process.argv.slice(2)));
  } catch (error) {
    console.error("Receipt refused:", error instanceof Error ? error.message : String(error));
    process.exitCode = 1;
  }
}
