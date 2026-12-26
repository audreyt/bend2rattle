import { expect, onTestFinished, test } from "bun:test";
import { existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

const cli = join(import.meta.dir, "cli.ts");
const structural = ["--structural", "--read-back"];
const plain = "import Base\n\ndef keep(n: Nat) -> Nat:\n  n\n";
const witness = "law witness:\n  for +n: Nat\n  exs m: Nat\n  {K.keep(n) == m : Nat} & {m == n : Nat}\n";

function example(source = plain, law?: string) {
  const dir = mkdtempSync(join(tmpdir(), "receipt-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const kernel = join(dir, "sample.bend");
  const out = join(dir, "crate");
  writeFileSync(kernel, source);
  const args = ["--kernel", kernel, "--out", out];
  if (law) {
    const laws = join(dir, "LAWS.bend");
    writeFileSync(laws, `import Base\nimport ./sample.bend as K\n\n${law}`);
    args.push("--laws", laws, "--laws-module", "--allow-unproved-laws");
  }
  return { dir, out, args };
}

function run(args: readonly string[], entry = cli) {
  const p = Bun.spawnSync([process.execPath, entry, ...args], {
    env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 12_000,
  });
  return { code: p.exitCode, stdout: p.stdout.toString(), stderr: p.stderr.toString() };
}

test("strict structural generation accepts core read-back, not just proved laws", () => {
  const { out, args } = example(plain, "law false_claim:\n  {K.keep(0n) == 1n : Nat}\n");
  const result = run([...structural, "--require-core", ...args]);
  expect(result.code, result.stderr).toBe(0);
  expect(result.stdout).toContain("core_laws=1 reader_laws=0");
  expect(existsSync(join(out, "roundtrip/Back.bend"))).toBe(true);
});

test("a reader function cannot create a strict structural output directory", () => {
  const { out, args } = example(plain.replace("keep", "_keep"));
  const result = run([...structural, "--require-core", ...args]);
  expect(result.code).toBe(1);
  expect(result.stderr).toMatch(/--require-core wrote nothing[\s\S]+function \w+: reader/);
  expect(result.stdout).toBe("");
  expect(existsSync(out)).toBe(false);
});

test("a reader law alone refuses strict generation before touching an existing output", () => {
  const { out, args } = example(plain, witness);
  mkdirSync(out);
  writeFileSync(join(out, "mine"), "original");
  const result = run([...structural, "--require-core", ...args]);
  expect(result.code).toBe(1);
  expect(result.stderr).toContain("law witness: reader");
  expect(result.stderr).toContain("extended proposition");
  expect(result.stdout).toBe("");
  expect(readdirSync(out)).toEqual(["mine"]);
  expect(readFileSync(join(out, "mine"), "utf8")).toBe("original");
});

test("require-core cannot silently opt out of read-back", () => {
  const { out, args } = example();
  const result = run(["--structural", "--require-core", ...args]);
  expect(result.code).toBe(1);
  expect(result.stderr).toContain("--require-core requires --structural --read-back");
  expect(existsSync(out)).toBe(false);
});
