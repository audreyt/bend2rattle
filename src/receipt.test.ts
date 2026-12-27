import { expect, onTestFinished, test } from "bun:test";
import { existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, unlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { receiptRefusal, type Receipt } from "./receipt.ts";
import { requireReadBack } from "./receipt_readback.ts";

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

function run(args: readonly string[], entry = cli, cwd?: string) {
  const p = Bun.spawnSync([process.execPath, entry, ...args], {
    cwd, env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 12_000,
  });
  return { code: p.exitCode, stdout: p.stdout.toString(), stderr: p.stderr.toString() };
}

function emit(args: string[]) {
  const result = run([...structural, ...args]);
  expect(result.code, result.stderr).toBe(0);
}

function jsonReceipt(args: string[], entry = cli, cwd?: string): Receipt {
  const result = run(["receipt", "--json", ...args], entry, cwd);
  expect(result.code, result.stderr).toBe(0);
  expect(result.stderr).toBe("");
  return JSON.parse(result.stdout);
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

test("JSON keeps the core function, reader law and its actual fallback reason separate", () => {
  const { args } = example(plain, witness);
  emit(args);
  const receipt = jsonReceipt(args);
  expect(receipt.readBack).toEqual({
    functions: 1, equations: 1, confirmed: 1, laws: 1, checkedBy: { keep: "core" },
    lawsCheckedBy: { witness: "reader" }, fallback: [{ name: "law witness", reason: "extended proposition" }],
    expanded: [], outside: [], unread: [],
  });
  expect(receipt.sourceProof.status).toBe("unproved-allowed");
  const strict = run(["receipt", "--json", "--require-core", ...args]);
  expect(strict.code).toBe(1);
  expect(strict.stdout).toBe("");
  expect(JSON.parse(strict.stderr)).toMatchObject({ status: "refused", readerFunctions: [], readerLaws: ["witness"] });
});

test("JSON separates the reader function and its recorded reason from omitted templates", () => {
  const { args } = example(plain.replace("keep", "_keep") + "\ndef twice(~f: Nat -> Nat, x: Nat) -> Nat:\n  f(f(x))\n");
  emit(args);
  const receipt = jsonReceipt(args);
  expect(Object.values(receipt.readBack.checkedBy)).toEqual(["reader"]);
  expect(receipt.readBack.lawsCheckedBy).toEqual({});
  expect(receipt.readBack.fallback).toContainEqual({ name: expect.any(String), reason: expect.stringMatching(/\S/) });
  expect(receipt.omittedGenerics).toEqual(["twice"]);
  expect(receipt.sourceProof.status).toBe("no-laws");
  const strict = run(["receipt", "--require-core", ...args]);
  expect(strict.code).toBe(1);
  expect(strict.stdout).toBe("");
  expect(strict.stderr).toMatch(/function \w+: reader/);
});

test("a false law may match under require-core without any prover establishing it", () => {
  const { args } = example(plain, "law false_claim:\n  {K.keep(0n) == 1n : Nat}\n");
  emit(args);
  const receipt = jsonReceipt(["--require-core", ...args]);
  expect(receipt.readBack.lawsCheckedBy).toEqual({ false_claim: "core" });
  expect(receipt.sourceProof).toMatchObject({ status: "unproved-allowed", proof: null, allowUnprovedLaws: true });
  expect([receipt.antt, receipt.rattle, receipt.wasm.binary]).toEqual(["not-run", "not-run", "not-requested"]);
});

test("reports an inline Bend proof from the checked book, not just the command-line switches", () => {
  const { args } = example(plain, "law identity:\n  for n: Nat\n  {K.keep(n) == n : Nat}\n\ndef identity(n):\n  {==}\n");
  emit(args);
  expect(jsonReceipt(args).sourceProof).toMatchObject({ status: "proved-in-source", proof: null, allowUnprovedLaws: true });
});

test("reports an outside function as outside, never as unread, omitted or checked", () => {
  const { args, out } = example("import Base\n\ndef text(x: F32) -> String:\n  F32.show(x)\n");
  const result = run(["receipt", "--json", ...args]);
  expect(result.code).toBe(1);
  expect(result.stdout).toBe("");
  expect(JSON.parse(result.stderr)).toMatchObject({
    status: "refused", outside: [{ name: "F32.show", reason: expect.stringContaining("Base only declares it") }], unread: [],
  });
  expect(existsSync(out)).toBe(false);
});

test("a rejected source proof cannot get a checked-file receipt", () => {
  const { args, dir, out } = example(plain, "law false_claim:\n  {K.keep(0n) == 1n : Nat}\n");
  const proof = join(dir, "PROOF.bend");
  writeFileSync(proof, "import Base\nimport ./LAWS.bend as L\n\ndef L.false_claim():\n  {==}\n");
  const result = run(["receipt", "--json", ...args.filter(a => a !== "--allow-unproved-laws"), "--proof", proof]);
  expect(result.code).toBe(1);
  expect(result.stdout).toBe("");
  expect(JSON.parse(result.stderr)).toEqual({ status: "refused", reason: expect.stringContaining("Bend checker rejected input") });
  expect(existsSync(out)).toBe(false);
});

test("a receipt cannot select a different compiler lock or mix proved and admitted inputs", () => {
  const { args } = example(plain, witness);
  for (const [options, reason] of [
    [["--compiler-lock", "untrusted.json"], "Unknown CLI option: --compiler-lock"],
    [["--proof", "claimed.bend"], "Choose --proof or --allow-unproved-laws"],
  ] as const) {
    const result = run(["receipt", "--json", ...options, ...args]);
    expect(result.code).toBe(1);
    expect(result.stdout).toBe("");
    expect(JSON.parse(result.stderr)).toMatchObject({ status: "refused", reason: expect.stringContaining(reason) });
  }
});

test("unread and outside diagnostics survive refusal in distinct fields even if some equations passed", () => {
  const unread = [{ name: "clause", reason: "unread equation" }];
  const outside = [{ name: "domain", reason: "outside the model" }];
  const report = { functions: 2, equations: 3, confirmed: 1, unread, outside };
  let failure: ReturnType<typeof receiptRefusal> | undefined;
  try { requireReadBack(report, false); }
  catch (error) { failure = receiptRefusal(error); }
  expect(failure).toMatchObject({ status: "refused", unread, outside });
  expect(failure).not.toHaveProperty("translation");
});

test("no reader entries is not core evidence when the checker lacks a function or law attribution", () => {
  const report = { functions: 1, equations: 1, confirmed: 1, laws: 1, outside: [], unread: [] };
  expect(() => requireReadBack({ ...report, lawsCheckedBy: { identity: "core" } }, true)).toThrow("missing attribution");
  expect(() => requireReadBack({ ...report, checkedBy: { keep: "core" } }, true)).toThrow("missing attribution");
});

for (const [name, change, diagnostic] of [
  ["stale source", (dir: string) => writeFileSync(join(dir, "sample.bend"), plain + "# new input\n"), "differs from emitted bytes: bend2rattle.manifest.json"],
  ["modified target", (dir: string) => writeFileSync(join(dir, "crate/src/kernel.rt"), "changed\n"), "differs from emitted bytes: src/kernel.rt"],
  ["self-consistent changed manifest", (dir: string) => {
    const out = join(dir, "crate");
    const path = join(out, "bend2rattle.manifest.json");
    const manifest = JSON.parse(readFileSync(path, "utf8"));
    const text = "// locally replaced\n";
    writeFileSync(join(out, "src/kernel.rt"), text);
    manifest.generated_files["src/kernel.rt"] = new Bun.CryptoHasher("sha256").update(text).digest("hex");
    writeFileSync(path, JSON.stringify(manifest, null, 2) + "\n");
  }, "differs from emitted bytes: bend2rattle.manifest.json"],
  ["missing read-back file", (dir: string) => unlinkSync(join(dir, "crate/roundtrip/Back.bend")), "missing in --check mode: roundtrip/Back.bend"],
] as const) {
  test(`the installed JSON command issues no receipt and does not repair a ${name}`, () => {
    const { dir, args } = example();
    emit(args);
    change(dir);
    const result = run(["receipt", "--require-core", "--json", ...args]);
    expect(result.code).toBe(1);
    expect(result.stdout).toBe("");
    expect(JSON.parse(result.stderr)).toEqual({ status: "refused", reason: expect.stringContaining(diagnostic) });
    // A second read-only check must still see the same mismatch.
    const again = run([...structural, "--check", ...args]);
    expect(again.code).toBe(1);
    expect(again.stdout).toBe("");
    expect(again.stderr).toContain(diagnostic);
  }, 25_000);
}
