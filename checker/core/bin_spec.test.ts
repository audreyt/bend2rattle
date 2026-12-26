import { expect, test } from "bun:test";
import { copyFileSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler } from "../book.ts";
import { checkEffectsCore } from "./effects_core.ts";
import { checkSpecCore } from "./spec.ts";

const REPO = resolve(import.meta.dir, "../..");
const engine = await compiler();
const core = (name: string) => readFileSync(join(import.meta.dir, name), "utf8");
const FILES = ["bin.bend", "bin_lemmas.bend", "word_lemmas.bend", "u32_lemmas.bend", "bin_spec.bend"];

/** The place where Bend refuses a copy of the files, or nothing. */
async function checkCopy(change?: [string, string]): Promise<string | undefined> {
  const dir = mkdtempSync(join(tmpdir(), "b2r-bin-spec-"));
  try {
    for (const f of FILES) copyFileSync(join(import.meta.dir, f), join(dir, f));
    if (change) {
      const text = core("bin.bend").replace(...change);
      expect(text).not.toBe(core("bin.bend"));
      writeFileSync(join(dir, "bin.bend"), text);
    }
    const base = engine.base;
    const book = { ...base, order: [...base.order], ctrs: { ...base.ctrs }, tlds: { ...base.tlds }, tmps: Object.fromEntries(Object.entries(base.tmps).map(([k, v]) => [k, new Map(v)])) };
    try {
      await engine.bend.book_load(book, join(dir, "bin_spec.bend"), "", new Map(engine.seen));
      engine.bend.book_valid(book, base.order.length);
    } catch (e) {
      if (!e || typeof e !== "object" || !("def" in e) || typeof e.def !== "string" || !e.def) throw e;
      return e.def.split(":").at(-1)!;
    }
    expect(book.hols).toBe(0);
    for (const [k, d] of Object.entries(book.tlds)) if (d.$ === "Def" && d.u && !(k in base.tlds)) throw new Error(`unsafe definition: ${k}`);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("Bend proves what each binary operation means, and refuses a wrong one", async () => {
  expect(await checkCopy()).toBeUndefined();
  const laws = new Set(FILES.flatMap((f) => [...core(f).matchAll(/^law (\w+):/gm)].map((m) => m[1]!)));
  for (const [name, change] of [
    ["a remainder that is a quotient", ["  Pair.snd(Bin, Bin, bin_divmod(a, b))", "  Pair.fst(Bin, Bin, bin_divmod(a, b))"]],
    ["a difference below zero", ["Bool.pick(Bin, bin_is_lt(a, b), BNil{}, bin_sbb(a, b, True{}))", "bin_sbb(a, b, True{})"]],
    ["a maximum that is a minimum", ["Bool.pick(Bin, bin_is_le(a, b), b, a)", "Bool.pick(Bin, bin_is_le(a, b), a, b)"]],
    ["another base", ["bin_add(b2, bin_shl1(bin_shl1(b2)))", "bin_add(b2, bin_shl1(b2))"]],
    ["another limit", ["bin_is_lt(b, bin_pow2(64n))", "bin_is_le(b, bin_pow2(64n))"]],
    ["another bit operation", ["bin_cons(Bool.xor(ab, bb), bin_xor(at, bt))", "bin_cons(Bool.or(ab, bb), bin_xor(at, bt))"]],
  ] satisfies [string, [string, string]][]) {
    const place = await checkCopy(change);
    expect(laws.has(place ?? ""), `${name}: ${place}`).toBe(true);
  }
}, 120_000);

test("each binary operation that the trusted part uses has its law", async () => {
  const laws = core("bin_spec.bend").split("\n").filter((l) => l.startsWith("  {")).join("\n");
  const root = mkdtempSync(join(tmpdir(), "b2r-bin-used-"));
  try {
    const kernel = join(root, "kernel.bend");
    writeFileSync(kernel, `import Base

def bits(a: U32, b: U32, c: Char) -> U32:
  U32.xor(U32.or(U32.and(a, b), 7), Char.to_u32(c))

def most(+a: Nat, +b: Nat) -> Nat:
  Nat.max(Nat.min(Nat.mul(a, b), Nat.pow(a, 3n)), Nat.mod(Nat.div(a, 3n), 7n))

def flip(w: Word(3n)) -> Word(3n):
  Word.not(3n, w)
`);
    const crate = join(root, "crate"), workDir = join(root, "work");
    mkdirSync(workDir);
    const made = Bun.spawnSync(["bun", join(REPO, "src/cli.ts"), "--structural", "--compiler-lock", join(REPO, "bend-compiler.lock.json"),
      "--crate-name", "used", "--kernel", kernel, "--out", crate], { cwd: REPO, stderr: "pipe" });
    if (made.exitCode) throw new Error(made.stderr.toString());
    const used = new Set<string>();
    const find = (text: string) => { for (const [name] of text.matchAll(/\bB\.[a-z]\w*/g)) used.add(name); };
    for (const f of ["meaning.bend", "ranges.bend", "guards.bend", "contracts.bend", "f32.bend"]) find(core(f));
    for (const check of [checkSpecCore, checkEffectsCore]) {
      const honest = await check(engine, kernel, crate, { workDir });
      expect(honest.errors).toEqual([]);
      if (!honest.proofFile) continue;
      const proof = readFileSync(honest.proofFile, "utf8");
      find(proof.slice(proof.indexOf("# Crate table"), proof.indexOf("# Hardened operational semantics")));
    }
    expect(used.size).toBeGreaterThan(20);
    expect([...used].filter((name) => !laws.includes(name)).sort()).toEqual([]);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}, 120_000);
