// not Bend: b2r's CLI integration harness replays generated crates against the original Bend source.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";

const source = `import Base

def Row(n: Nat) -> Type:
  match n:
    case 0n:
      U32
    case 1n+p:
      U32 & Row(p)
def build(n: Nat, +x: U32) -> Row(n):
  match n:
    case 0n:
      x
    case 1n+p:
      (x, build(p, x))
def probe(x: U32) -> Row(2n):
  build(2n, x)
`;

function translate(candidate: string, strict: boolean) {
  const dir = mkdtempSync(join(tmpdir(), "b2r-fixed-spine-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const kernel = join(dir, "kernel.bend");
  const crate = join(dir, "crate");
  writeFileSync(kernel, candidate);
  const result = Bun.spawnSync([
    process.execPath, join(import.meta.dir, "../../src/cli.ts"), "--structural",
    ...(strict ? ["--read-back", "--require-core"] : []), "--kernel", kernel, "--out", crate,
  ], { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe" });
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  return { kernel, crate, stdout: result.stdout.toString() };
}

test("strict core checks both branches of the U32 family and its fixed result", () => {
  const { stdout, crate } = translate(source, true);
  const back = readFileSync(join(crate, "roundtrip/Back.bend"), "utf8");
  const laws = ["dec_enc_Row", "mean_build", "mean_probe", "data_roundtrip_Row", "data_roundtrip_PairU32Row"];
  expect({ stdout, missing: laws.filter(law => !back.includes(`law ${law}:`)) }).toEqual({
    stdout: expect.stringContaining("ROUNDTRIP functions=2 equations=3 confirmed=3 core=2 reader=0 outside=0 unread=0"),
    missing: [],
  });
});

test("fixed result rejects a guard that excludes every U32 input", async () => {
  const { kernel, crate } = translate(source, false);
  const runtime = join(crate, "src/kernel.rt");
  const spec = join(crate, "specs/Lib.antt");
  const original = readFileSync(runtime, "utf8");
  const guarded = original.replace("    ensures def_eq { result ≡ specs.probe (x) }",
    "    requires fits { specs.probe_fits (x) ≡ true }\n$&");
  expect(guarded).not.toBe(original);
  writeFileSync(runtime, guarded);
  writeFileSync(spec, readFileSync(spec, "utf8") + "\nabbrev pub probe_fits : ℕ → Bool\nprobe_fits x = false\n");
  const report = await roundtrip(await compiler(), kernel, crate);
  expect(report.unread).toContainEqual({ name: "probe_fits", reason: expect.stringMatching(/rules out a case that can happen/) });
});

for (const [name, changed] of [
  ["build", source.replace("build(p, x)", "build(p, 0)")],
  ["probe", source.replaceAll("2n", "1n")],
] as const) {
  test(`read-back rejects a changed ${name} even though the erased result layout agrees`, async () => {
    const { kernel, crate } = translate(changed, false);
    writeFileSync(kernel, source);
    const report = await roundtrip(await compiler(), kernel, crate);
    expect(report.unread).toContainEqual({ name, reason: expect.stringMatching(new RegExp(`Bend rejected back_${name}_`)) });
    expect(report.confirmed).toBe(0);
  });
}
