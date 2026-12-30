// Run offline with the pinned Bend compiler cached:
// bun test --timeout 30000 ./scripts/proof-boundaries.test.ts
import { afterAll, beforeAll, expect, test } from "bun:test";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

let dir: string;
afterAll(() => rmSync(dir, { recursive: true, force: true }));

function run(script: string, ...args: string[]) {
  const result = Bun.spawnSync([process.execPath, join(import.meta.dir, "..", script), ...args], {
    cwd: dir, env: { ...process.env, BEND_NO_TELEMETRY: "1" }, timeout: 10_000,
    stdout: "pipe", stderr: "pipe",
  });
  return { code: result.exitCode, out: result.stdout.toString(), err: result.stderr.toString().trim() };
}

const cli = "src/cli.ts";
const translate = ["--structural", "--read-back", "--laws-module"];
const source = ["--kernel", "True/kernel.bend", "--laws", "True/LAWS.bend"];
const proved = [...translate, ...source, "--proof", "True/PROOF.bend", "--out", "proved"];
const wrong = [...translate, "--kernel", "False/kernel.bend", "--laws", "False/LAWS.bend"];

function writeInputs(answer: "True" | "False") {
  const folder = join(dir, answer);
  mkdirSync(folder);
  writeFileSync(join(folder, "kernel.bend"), "import Base\ndef admit(paid: Bool) -> Bool:\n  paid\n");
  writeFileSync(join(folder, "LAWS.bend"), `import Base
import ./kernel.bend as K
law paid_passes:
  {K.admit(True{}) == ${answer}{} : Bool}
`);
  writeFileSync(join(folder, "PROOF.bend"), "import Base\nimport ./LAWS.bend as L\ndef L.paid_passes():\n  {==}\n");
}

function checkTranslation(out: string, result: ReturnType<typeof run>, verified: boolean) {
  expect(result.code, result.err).toBe(0);
  expect(result.out).toMatch(/ROUNDTRIP functions=1 equations=1 confirmed=1 .* laws=1 .* outside=0 unread=0/);
  const manifest: unknown = JSON.parse(readFileSync(join(dir, out, "bend2rattle.manifest.json"), "utf8"));
  expect(manifest).toMatchObject({ bend_proof_verified: verified, laws: [{ name: "paid_passes" }] });
}

beforeAll(() => {
  dir = mkdtempSync(join(tmpdir(), "b2r-boundaries-"));
  writeInputs("True");
  checkTranslation("proved", run(cli, ...proved), true);
  writeInputs("False");
});

test("the same witness fails when only the law's answer changes", () => {
  const bad = run(cli, ...wrong, "--proof", "False/PROOF.bend", "--out", "bad");
  expect(bad.code).toBe(1);
  expect(bad.err).toContain("Bend checker rejected input:\nError:\n- expected : True{}\n- observed : False{}\nLocation: L.paid_passes");
  expect(existsSync(join(dir, "bad"))).toBe(false);
});

test("--check detects changed bytes; the standalone checker finds the wrong equation", () => {
  const compare = () => run(cli, ...proved, "--check");
  const replay = () => run("checker/roundtrip.ts", ...source, "--out", "proved");
  const same = compare();
  expect(same.code, same.err).toBe(0);
  checkTranslation("proved", replay(), true);

  const file = join(dir, "proved/specs/Lib.antt");
  const spec = readFileSync(file, "utf8");
  const changed = spec.replace(/^admit paid = paid$/m, "admit paid = (not (paid))");
  expect(changed).not.toBe(spec);
  writeFileSync(file, changed);

  const drift = compare();
  expect(drift.code).toBe(1);
  expect(drift.err).toContain("Generated file differs from emitted bytes: specs/Lib.antt.");
  const bad = replay();
  expect(bad.code).toBe(1);
  expect(bad.err).toContain("UNREAD admit: Bend rejected back_admit_1: Error: - expected : paid - observed : Bool.not(paid)");
});

test("read-back refuses a bit conversion that can expose NaN payloads", () => {
  writeFileSync(join(dir, "bits.bend"), `import Base
def of_bits(x: U32) -> F32:
  match x:
    case U32{w}:
      F32{w}
`);
  const args = ["--structural", "--kernel", "bits.bend"];
  const emitted = run(cli, ...args, "--out", "plain");
  expect(emitted.code, emitted.err).toBe(0);
  const bad = run(cli, ...args, "--read-back", "--out", "bits");
  expect(bad.code).toBe(1);
  expect(bad.err).toContain("--read-back wrote nothing. Bend did not confirm:\n  OUTSIDE back_of_bits_1: Bend distinguishes NaN payloads; the target gives every NaN the same bits");
  expect(existsSync(join(dir, "bits"))).toBe(false);
});

test("the false law needs an explicit opt-in and remains unproved after read-back", () => {
  const args = [...wrong, "--out", "open"];
  const missing = run(cli, ...args);
  expect(missing.code).toBe(1);
  expect(missing.err).toContain("Bend input contains 1 open laws without --proof.");
  expect(existsSync(join(dir, "open"))).toBe(false);

  // Read-back checks that the statement survived translation, not that it is true.
  checkTranslation("open", run(cli, ...args, "--allow-unproved-laws"), false);
  expect(readFileSync(join(dir, "open/src/laws.rt"), "utf8")).toContain("admit true ≡ false");
});
