import { expect, test } from "bun:test";
import { mkdtempDisposableSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { resolveAnTT } from "./antt_lock.ts";

test.if(Boolean(resolveAnTT()))("two independent mutants produce byte-identical receipts at different widths", () => {
  using scratch = mkdtempDisposableSync(join(tmpdir(), "b2r-ordered-"));
  const cwd = scratch.path;
  writeFileSync(join(cwd, "kernel.bend"), "import Base\n\ndef keep(n: Nat) -> Nat:\n  n\n");
  writeFileSync(join(cwd, "LAWS.bend"), `import Base
import ./kernel.bend as K

law keep_one:
  {K.keep(1n) == 1n : Nat}
`);
  const mutations = ["0n", "2n"].map((replace, i) => ({
    name: `edit_${i}`, find: "  n\n", replace: `  ${replace}\n`, expect: { law: "keep_one" },
  }));
  writeFileSync(join(cwd, "mutations.json"), JSON.stringify({ format: "b2r-mutations-v1", mutations }));
  const run = (width: string) => {
    const child = Bun.spawnSync([process.execPath, join(import.meta.dir, "cli.ts"), "verify", "kernel.bend",
      "--proof", "antt", "--require-core", "--mutations", ".", "--workers", width], {
      cwd, env: { ...process.env, B2R_WORKERS: "1" }, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 150_000,
    });
    expect(child.exitCode, child.stderr.toString()).toBe(0);
    return child.stdout.toString();
  };
  const serial = run("1");
  expect(JSON.parse(serial).mutations.results).toMatchObject([
    { name: "edit_0", refuted: [{ name: "keep_one", status: "refuted" }] },
    { name: "edit_1", refuted: [{ name: "keep_one", status: "refuted" }] },
  ]);
  expect(run("2")).toBe(serial);
}, 320_000);
