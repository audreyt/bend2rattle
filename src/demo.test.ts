import { expect, test } from "bun:test";
import { mkdtempSync, readdirSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import manifest from "../package.json" with { type: "json" };

const cli = join(import.meta.dir, "..", manifest.bin.b2r);

test("b2r is the primary command and bend2rattle is the same executable", () => {
  expect(manifest.name).toBe("bend2rattle");
  expect(Object.keys(manifest.bin)[0]).toBe("b2r");
  expect(manifest.bin.b2r).toBe("src/cli.ts");
  expect(manifest.bin.bend2rattle).toBe(manifest.bin.b2r);
});

function run(args: string[], installed = true) {
  const dir = mkdtempSync(join(tmpdir(), "demo-test-"));
  try {
    // Keep Bun's own transpiler cache out of the empty XDG cache under test.
    const env = { ...process.env, TMPDIR: dir, BUN_RUNTIME_TRANSPILER_CACHE_PATH: "0" };
    const result = Bun.spawnSync([process.execPath, cli, ...args], {
      cwd: dir, env: installed ? env : { ...env, XDG_CACHE_HOME: dir },
      stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 15_000,
    });
    expect(readdirSync(dir)).toEqual([]);
    return { code: result.exitCode, out: result.stdout.toString(), error: result.stderr.toString() };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("demo reads back the transfer, rejects the double-counted payer and leaves no files", () => {
  const { code, out, error } = run(["demo"]);
  expect(code, error).toBe(0);
  expect(out).toContain("2/2 equations and 1 law matched");
  expect(out).toContain("sum (transfer amount payer payee) ≡ (payer + payee)");
  expect(out).toContain("sum (transfer amount payer payee) ≡ (payer + payer)");
  expect(out).toContain("rejected law transfer_keeps_total");
  expect(out).toContain("counts the payer twice");
  expect(out).toContain("does not prove the law");
}, 20_000);

test("demo without a compiler asks for setup and leaves the cache empty", () => {
  const { code, out, error } = run(["demo"], false);
  expect(code).toBe(1);
  expect(error).toContain("b2r setup");
  expect(out).toBe("");
});

test("demo refuses an output path rather than writing into it", () => {
  const { code, error } = run(["demo", "--out", "here"]);
  expect(code).toBe(1);
  expect(error).toContain("demo takes no arguments");
});

test("the same CLI offers demo and prove and routes prove errors separately", () => {
  const help = run(["--help"]);
  expect(help.code).toBe(0);
  expect(help.out).toContain("b2r demo");
  expect(help.out).toContain("b2r prove DIR");
  expect(help.out).toContain("b2r mathlib PROJECT");
  expect(help.out).toContain("alias bend2rattle");
  const prove = run(["prove", "--laws", "LAWS.bend"]);
  expect(prove.code).toBe(2);
  expect(prove.error).toContain("DIR");
});
