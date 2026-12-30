// not Bend: the Bun harness translates real laws, then changes only the target or a proposed certificate.
import { afterAll, expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { compiler, Source } from "../book.ts";
import { checkLawsCore } from "./laws.ts";

const engine = await compiler();
const root = mkdtempSync(join(tmpdir(), "law-bits-"));
afterAll(() => rmSync(root, { recursive: true, force: true }));

async function translate(defs: string, statement: string, name: string) {
  const dir = mkdtempSync(join(root, "law-"));
  const kernel = join(dir, "kernel.bend"), laws = join(dir, "LAWS.bend"), crate = join(dir, "crate");
  writeFileSync(kernel, `import Base\n\n${defs}\n`);
  writeFileSync(laws, `import Base\nimport ./kernel.bend as K\n\n${statement}\n`);
  const p = Bun.spawnSync([process.execPath, resolve(import.meta.dir, "../../src/cli.ts"),
    "--structural", "--laws-module", "--crate-name", "numbers",
    "--kernel", kernel, "--laws", laws, "--out", crate],
    { stdin: "ignore", stdout: "pipe", stderr: "pipe" });
  expect(p.exitCode, p.stderr.toString()).toBe(0);
  const check = () => checkLawsCore(engine, kernel, laws, crate);
  const good = await check();
  expect(good).toMatchObject({ checked: [name], outside: [], fallback: [], errors: [] });
  if (!good.proofFile) throw new Error("missing checked law proof");
  const target = join(crate, "src/laws.rt");
  const original = readFileSync(target, "utf8");
  const refuse = async (from: string, to: string, location: RegExp) => {
    // The generated legend also contains `ltb a b`. Mutate only the contract.
    const changed = original.replace(/^ +ensures \{[^{}]*\}/m, contract => contract.replace(from, to));
    expect(changed, original).not.toBe(original);
    writeFileSync(target, changed);
    expect(await check()).toMatchObject({ checked: [], outside: [], fallback: [],
      errors: [{ name, reason: expect.stringMatching(location) }] });
  };
  return { kernel, laws, proof: good.proofFile, refuse };
}

const keep = "def keep(x: U32) -> U32: x";

test("binary law readback: grouping and another true identity do not hide changed bits", async () => {
  const { refuse } = await translate(keep, `law small:
  {K.keep((7)) == 7 : U32}
def small(): {==}`, "small");
  await refuse("keep 7 ≡ 7", "keep 6 ≡ 6", /Location:\s+(from|to)_rattle_small\b/);
}, 30_000);

test("binary law readback: all bits of a maximum word, including forged carry and sign bits", async () => {
  const { kernel, laws, proof, refuse } = await translate(keep, `law top:
  {K.keep((4294967295)) == 4294967295 : U32}
def top(): {==}`, "top");
  const source = readFileSync(proof, "utf8");
  const forged = source.replace('B.u32_from_bin(B.dec_to_bin("4294967295"))', "2147483647");
  expect(forged).not.toBe(source);
  const path = join(dirname(proof), "Forged.bend");
  writeFileSync(path, forged);
  await expect(new Source(engine, kernel, laws).checkFile(path)).rejects.toThrow(/Location:\s+law_words\b/);
  await refuse("≡ 4294967295", "≡ 2147483647", /Location:\s+(from|to)_rattle_top\b/);
  await refuse("≡ 4294967295", "≡ 8589934591", /Location:\s+law_words\b/);
}, 30_000);

test("binary law readback: a text head needs exactly the bound of its own binder", async () => {
  const { refuse } = await translate(`def keep(s: String) -> String: s`, `law frame:
  for +c: Char
  for +s: String
  {K.keep(SCon{c, s}) == SCon{c, s} : String}
def frame(c, s): {==}`, "frame");
  for (const cap of ["4294967294", "4294967296"]) {
    await refuse("leb c 4294967295", `leb c ${cap}`, /Location:\s+reads_rt_frame\b/);
  }
  await refuse("SCon c s", "SCon 65 s", /Location:\s+(from|to)_rattle_frame\b/);
}, 30_000);

test("binary law readback: two ordered word fields retain the selector and branch order", async () => {
  const { refuse } = await translate(`def keep(p: U32 & U32) -> U32 & U32: p`, `law fields:
  for +a: U32
  for +b: U32
  {K.keep(Tuple{Bool.pick(U32, U32.is_lt(a, b), a, b), b}) == Tuple{Bool.pick(U32, U32.is_lt(a, b), a, b), b} : U32 & U32}
def fields(a, b): {==}`, "fields");
  await refuse("ltb a b", "ltb b a", /Location:\s+(from|to)_rattle_fields\b/);
  await refuse("cond (ltb a b) a b", "cond (ltb a b) b a", /Location:\s+(from|to)_rattle_fields\b/);
  await refuse("leb b 4294967295", "leb a 4294967295", /Location:\s+(from|to)_rattle_fields\b/);
}, 30_000);

test("binary law readback: a strict comparison premise is not an implicit range proof", async () => {
  const { refuse } = await translate(`def choose(a: U32, b: U32, x: U32) -> U32:
  Bool.pick(U32, U32.is_lt(a, b), x, 0)`, `law chosen:
  for +a: U32
  for b: U32
  for h: {U32.is_lt(a, b) == True{} : Bool}
  {K.choose(a, b, a) == a : U32}
def chosen(a, b, h):
  Equal.cong(Bool, U32, c => Bool.pick(U32, c, a, 0), U32.is_lt(a, b), True{}, h)`, "chosen");
  await refuse("ltb a b", "ltb b a", /Location:\s+(from|to)_rattle_chosen\b/);
  await refuse("leb b 4294967295", "ltb b 4294967295", /Location:\s+(from|to)_rattle_chosen\b/);
  await refuse("choose a b a", "choose a b b", /Location:\s+(from|to)_rattle_chosen\b/);
}, 30_000);

test("binary law readback: even a literal-free U32 identity keeps its exact guard", async () => {
  const { refuse } = await translate(keep, `law unchanged:
  for +x: U32
  {K.keep(x) == x : U32}
def unchanged(x): {==}`, "unchanged");
  for (const cap of ["4294967294", "4294967296"]) {
    await refuse("leb x 4294967295", `leb x ${cap}`, /Location:\s+from_rattle_unchanged\b/);
  }
  await refuse("keep x ≡ x", "keep x ≡ 0", /Location:\s+(from|to)_rattle_unchanged\b/);
}, 30_000);
