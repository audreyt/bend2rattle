import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";

// One law without an empty line after it used to send every law of the file to
// the reader, because the core could not tell where the item ended.
test("laws written without empty lines between them all stay in the core", () => {
  const dir = mkdtempSync(join(tmpdir(), "b2r-spacing-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const kernel = join(dir, "kernel.bend");
  const laws = join(dir, "LAWS.bend");
  const crate = join(dir, "crate");
  writeFileSync(kernel, "import Base\n\ndef id(n: Nat) -> Nat:\n  n\n");
  writeFileSync(laws, `import Base
import ./kernel.bend as K

# The first one.
law first:
  for +n: Nat
  {K.id(n) == n : Nat}
law second:
  {K.id(0n) == 0n : Nat}
# A note about the third.
law third:
  {K.id(1n) == 1n : Nat}
`);
  const result = Bun.spawnSync([process.execPath, resolve(import.meta.dir, "../../src/cli.ts"),
    "--structural", "--laws-module", "--allow-unproved-laws", "--read-back", "--require-core",
    "--kernel", kernel, "--laws", laws, "--out", crate], { stdout: "pipe", stderr: "pipe" });
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  expect(result.stdout.toString()).toContain("CHECKED laws: core=3 reader=0");
  const printed = readFileSync(join(crate, "src/laws.rt"), "utf8");
  expect(printed).toContain("{}\n\n#[total]\npub fn second()");
  expect(printed).toContain("{}\n\n// A note about the third.\n#[total]\npub fn third()");
}, 30_000);
