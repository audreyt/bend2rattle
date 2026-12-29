// not Bend: b2r's CLI integration harness replays generated crates against the original Bend source.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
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

const natRow = `import Base

def Row(n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Nat & Row(p)
def fill(n: Nat, +x: Nat) -> Row(n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      (x, fill(p, x))
def top(n: Nat, r: Row(n)) -> Nat:
  match n r:
    case 0n _:
      0n
    case 1n+p Tuple{h, t}:
      Nat.max(h, top(p, t))
def probe(x: Nat) -> Nat:
  top(3n, fill(3n, x))
`;

test("p610 checks the open Row index, not just the maximum at depth three", async () => {
  const { kernel, crate, stdout } = translate(natRow, true);
  expect(stdout).toContain("ROUNDTRIP functions=3 equations=5 confirmed=5 core=3 reader=0 outside=0 unread=0");
  const dir = join(crate, "roundtrip");
  const proof = readFileSync(join(dir, "Back.bend"), "utf8");
  for (const law of ["dec_enc_Row", "row_index", "row_fold_enc", "total_top", "row_guard", "never_top_fits",
    "row_guard_enc", "row_client_index", "row_client_guard", "mean_fill", "mean_top", "mean_probe"]) {
    expect(proof).toContain(`law ${law}:`);
  }

  // A decoder which trims or pads still satisfies dec_enc on the source image.
  // Only replay the changed proof, without the search hints or the reader.
  const engine = await compiler();
  for (const [pat, value] of [
    ["M_RowPairNatRow{_}", "Unit{}"],
    ["M_RowUnit{_}", "K.fill(1n+p, 0n)"],
  ] as const) {
    const wrong = proof.replace(`case ${pat}: None{}`, `case ${pat}: Some{${value}}`);
    expect(wrong).not.toBe(proof);
    const file = join(dir, "Wrong.bend");
    writeFileSync(file, wrong);
    await expect(new Source(engine, kernel).checkFile(file)).rejects.toThrow(/\brow_index\b/);
  }
}, 60_000);

for (const [fault, from, to, name, reason] of [
  ["early Unit result", "top (suc b2r_local1) (RowUnit b2r_unused) = 0",
    "top (suc b2r_local1) (RowUnit b2r_unused) = 1", "core", /\btotal_top\b/],
  ["surplus tuple result", "top zero r = 0",
    "top zero (RowUnit u) = 0\ntop zero (RowPairNatRow z) = 1", "core", /\btotal_top\b/],
  ["early Unit permitted", "top_fits (suc b2r_local1) (RowUnit b2r_unused) = false",
    "top_fits (suc b2r_local1) (RowUnit b2r_unused) = true", "core", /\brow_guard\b/],
  ["tail guard omitted", "(top_fits (b2r_local1) (b2r_local3))", "true", "core", /\brow_guard\b/],
  ["wrong guard index despite a sufficient prefix", "probe_fits x = (top_fits (3) ((fill (3) (x))))",
    "probe_fits x = (top_fits (3) ((fill (4) (x))))", "core", /\brow_client_index\b/],
  ["wrong client index", "probe x = (top (3) ((fill (3) (x))))",
    "probe x = (top (3) ((fill (4) (x))))", "probe", /Bend rejected back_probe_1/],
  ["lost predecessor", "(top (b2r_local1) (b2r_local3))", "(top (0) (b2r_local3))", "top", /Bend rejected back_top_2/],
  ["lost fill payload", "(fill (b2r_local0) (x))", "(fill (b2r_local0) (0))", "fill", /Bend rejected back_fill_2/],
] as const) {
  test(`p610 refuses ${fault}`, async () => {
    const { kernel, crate } = translate(natRow, false);
    const path = join(crate, "specs/Lib.antt");
    const text = readFileSync(path, "utf8");
    const changed = text.replace(from, to);
    expect(changed).not.toBe(text);
    writeFileSync(path, changed);
    const report = await roundtrip(await compiler(), kernel, crate);
    expect(report.unread).toContainEqual({ name, reason: expect.stringMatching(reason) });
    expect(report.confirmed).toBe(0);
  });
}
