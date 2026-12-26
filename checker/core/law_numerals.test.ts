import { afterAll, expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { lawNumerals } from "./law_numerals.ts";
import { checkLawsCore } from "./laws.ts";
import { FallbackReason } from "./spec_common.ts";

const repo = resolve(import.meta.dir, "../..");
const engine = await compiler();
const scratch = mkdtempSync(join(tmpdir(), "bignat-laws-"));
afterAll(() => rmSync(scratch, { recursive: true, force: true }));

async function translate(body: string) {
  const dir = mkdtempSync(join(scratch, "case-"));
  const kernel = join(dir, "kernel.bend"), laws = join(dir, "LAWS.bend"), crate = join(dir, "crate");
  writeFileSync(kernel, "import Base\n\ndef mark(n: Nat) -> Bool:\n  True{}\n");
  writeFileSync(laws, `import Base\nimport ./kernel.bend as K\n\n${body}`);
  const p = Bun.spawn(["bun", join(repo, "src/cli.ts"), "--structural", "--laws-module",
    "--compiler-lock", join(repo, "bend-compiler.lock.json"), "--crate-name", "numbers",
    "--kernel", kernel, "--laws", laws, "--out", crate], {
    env: process.env, stdin: "ignore", stdout: "ignore", stderr: "pipe",
  });
  const [exit, err] = await Promise.all([p.exited, new Response(p.stderr).text()]);
  expect(exit, err).toBe(0);
  return { kernel, laws, crate };
}

test("Bend checks large law arguments even when the concrete function ignores them", async () => {
  const { kernel, laws, crate } = await translate(`law marked:
  for +n: Nat
  for h: {K.mark(4001n) == K.mark(n) : Bool}
  {K.mark(1000000n) == K.mark(n) : Bool}

def marked(n, h):
  h
`);
  const check = () => checkLawsCore(engine, kernel, laws, crate);
  const good = await check();
  expect(good).toMatchObject({ checked: ["marked"], fallback: [], outside: [], errors: [] });
  if (!good.proofFile) throw new Error("missing checked law proof");

  // Text, ASTs and the original law still agree. Only the alleged numeric
  // meaning in the certificate changes; Bend itself must reject that entry.
  const proof = readFileSync(good.proofFile, "utf8");
  const forged = proof.replace('law_entry("1000000", 1000000n,', 'law_entry("1000000", 1000001n,');
  expect(forged).not.toBe(proof);
  const path = join(dirname(good.proofFile), "Forged.bend");
  writeFileSync(path, forged);
  await expect(new Source(engine, kernel, laws).checkFile(path)).rejects.toThrow(/Location:\s+law_nats\b/);

  // With a genuine predecessor and a one-step jump, forge just one of the
  // two coordinates. Neither a correct native sum nor correct bits suffice.
  for (const [nat, bits] of [[4003, 4002], [4002, 4003]]) {
    writeFileSync(path, proof + `
def wrong_step() -> LawBits<${nat}n, B.dec_to_bin("${bits}")>:
  law_jump(B.bin_one(), B.dec_to_bin("4001"), B.dec_to_bin("${bits}"), 4001n, ${nat}n, law_bits_4001(), {==}, {==})
`);
    await expect(new Source(engine, kernel, laws).checkFile(path)).rejects.toThrow(/Location:\s+wrong_step\b/);
  }

  const target = join(crate, "src/laws.rt");
  const honest = readFileSync(target, "utf8");
  for (const [from, to] of [["mark 4001", "mark 4002"], ["mark 1000000", "mark 1000001"]] as const) {
    const wrong = honest.replace(from, to);
    expect(wrong).not.toBe(honest);
    writeFileSync(target, wrong);
    const bad = await check();
    expect(bad).toMatchObject({ checked: [], fallback: [], outside: [],
      errors: [{ name: "marked", reason: expect.stringMatching(/Location:\s+(from|to)_rattle_marked\b/) }] });
  }
}, 60_000);

test("strict comparison and a large literal share the same binary lemmas", async () => {
  const { kernel, laws, crate } = await translate(`law threshold:
  for +n: Nat
  for h: {Nat.is_gt(n, 4001n) == True{} : Bool}
  {Nat.is_gt(n, 4001n) == True{} : Bool}
def threshold(n, h): h
`);
  const check = () => checkLawsCore(engine, kernel, laws, crate);
  expect(await check()).toMatchObject({ checked: ["threshold"], fallback: [], errors: [] });
  const target = join(crate, "src/laws.rt");
  const honest = readFileSync(target, "utf8");
  const wrong = honest.replace("ltb 4001 n", "ltb n 4001");
  expect(wrong).not.toBe(honest);
  writeFileSync(target, wrong);
  expect(await check()).toMatchObject({
    checked: [], fallback: [], errors: [{ name: "threshold" }],
  });
}, 30_000);

test("the last budgeted Nat is core and the next law still goes through the reader", async () => {
  const { kernel, laws, crate } = await translate(`law edge:
  for h: {K.mark(10000n) == K.mark(9999n) : Bool}
  {K.mark(1048576n) == True{} : Bool}
def edge(h): h

law beyond:
  {K.mark(1048577n) == True{} : Bool}
def beyond(): {==}
`);
  const report = await roundtrip(engine, kernel, crate, { laws });
  expect(report).toMatchObject({ lawsCheckedBy: { edge: "core", beyond: "reader" }, unread: [], outside: [] });
  expect(report.fallback).toContainEqual({ name: "law beyond", reason: "large Nat in law exceeds literal proof budget" });
}, 30_000);

test("the scheduling budget bounds token width and distinct entries, not names, strings or repeats", () => {
  const wide = "0".repeat(100_000) + "4001";
  expect(() => lawNumerals(`${wide}n`, "")).toThrow(FallbackReason);
  expect(() => lawNumerals("", wide)).toThrow(FallbackReason);
  const full = Array.from({ length: 32 }, (_, i) => 4001 + i);
  const source = `law label123456789:\n  "${wide}"\n` + full.map((n) => `${n}n`).join(" ");
  expect(lawNumerals(source, full.join(" "))).toEqual(full);
  expect(() => lawNumerals(source, "4033")).toThrow(FallbackReason);
});
