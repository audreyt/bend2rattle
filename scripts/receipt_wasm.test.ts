import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, unlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import type { Receipt } from "../src/receipt.ts";

test("a Wasm receipt compares bindings, but checks only that the binary is a nonempty file", () => {
  const dir = mkdtempSync(join(tmpdir(), "receipt-wasm-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const kernel = join(dir, "id.bend"), out = join(dir, "crate");
  writeFileSync(kernel, "import Base\n\ndef keep(n: Nat) -> Nat:\n  n\n");
  const args = ["--kernel", kernel, "--out", out, "--wasm"];
  const run = (flags: string[], env = process.env) => Bun.spawnSync(
    [process.execPath, join(import.meta.dir, "../src/cli.ts"), ...flags, ...args],
    { env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 12_000 },
  );
  const emitted = run(["--structural", "--read-back"]);
  expect(emitted.exitCode, emitted.stderr.toString()).toBe(0);
  const check = () => run(["receipt", "--json", "--require-core"], { ...process.env, RUSTC: join(dir, "no-rustc") });
  const binary = join(out, "wasm/index.wasm");
  writeFileSync(binary, "not WebAssembly");
  const replaced = check();
  expect(replaced.exitCode, replaced.stderr.toString()).toBe(0);
  const receipt: Receipt = JSON.parse(replaced.stdout.toString());
  expect(receipt.wasm).toMatchObject({ binary: "present-unchecked", gpuExecution: "not-tested", exported: ["keep"] });
  expect(receipt.translation.files).toContain("wasm/index.js");
  expect(receipt.translation.files).not.toContain("wasm/index.wasm");
  expect(readFileSync(binary, "utf8")).toBe("not WebAssembly");

  const bindings = join(out, "wasm/index.js");
  const original = readFileSync(bindings);
  writeFileSync(bindings, "// changed");
  const different = check();
  expect(different.exitCode).toBe(1);
  expect(different.stdout.length).toBe(0);
  expect(JSON.parse(different.stderr.toString()).reason).toContain("differs from emitted bytes: wasm/index.js");
  writeFileSync(bindings, original);
  for (const absent of [false, true]) {
    if (absent) unlinkSync(binary);
    else writeFileSync(binary, "");
    const refused = check();
    expect(refused.exitCode).toBe(1);
    expect(refused.stdout.length).toBe(0);
    expect(JSON.parse(refused.stderr.toString())).toMatchObject({ status: "refused", reason: expect.stringContaining("nonempty file") });
  }
}, 30_000);
