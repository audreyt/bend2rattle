import { expect, onTestFinished, test } from "bun:test";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkLawsCore } from "./laws.ts";

const engine = await compiler();

function fixture(module: string, claims: string, other?: string) {
  const dir = mkdtempSync(join(tmpdir(), "b2r-imports-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const kernel = join(dir, "kernel.bend");
  const laws = join(dir, "LAWS.bend");
  const crate = join(dir, "crate");
  writeFileSync(kernel, `import Base

type Slot is Data:
  Free{}
  Held{n: Nat}

def slot(n: Nat) -> Slot:
  Held{n}

def both(n: Nat) -> Nat & Nat:
  (n, 7n)

def first(p: Nat & Nat) -> Nat:
  (a, b) = p
  a
`);
  writeFileSync(join(dir, "ops.bend"), `import Base\n\n${module}\n`);
  if (other) writeFileSync(join(dir, "extra.bend"), `import Base\n\n${other}\n`);
  writeFileSync(laws, `import Base\nimport ./kernel.bend as K\nimport ./ops.bend as M\n` +
    (other ? "import ./extra.bend as N\n" : "") + `\nlaw claim:\n${claims}\n`);
  const result = Bun.spawnSync([process.execPath, resolve(import.meta.dir, "../../src/cli.ts"),
    "--kernel", kernel, "--laws", laws, "--structural", "--laws-module", "--allow-unproved-laws",
    "--read-back", "--require-core", "--out", crate], { stdout: "pipe", stderr: "pipe" });
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  const path = join(crate, "src/laws.rt");
  const text = readFileSync(path, "utf8");
  return {
    crate, kernel, laws,
    async rejectEdit(from: string, to: string) {
      expect(text).toContain(from);
      writeFileSync(path, text.replace(from, to));
      const bad = await checkLawsCore(engine, kernel, laws, crate);
      expect(bad.fallback).toEqual([]);
      expect(bad.checked).not.toContain("claim");
      expect(bad.errors.map(e => e.name)).toContain("claim");
    },
  };
}

test("nested calls retain argument order and distinguish identical functions from two imports", async () => {
  const sub = "def sub(x: Nat, y: Nat) -> Nat:\n  Nat.sub(x, y)";
  const f = fixture(sub, `  for +x: Nat
  {M.sub(M.sub(x, 1n), 2n) == N.sub(x, 3n) : Nat}`, sub);
  await f.rejectEdit("ops_sub x 1", "extra_sub x 1");
  await f.rejectEdit("ops_sub x 1", "ops_sub 1 x");
  await f.rejectEdit("(x : ℕ) →", "(x : ℕ) → x ≡ 0 →");
}, 60_000);

test("recursive imports stay opaque even when a recursive call computes the same value", async () => {
  const f = fixture(`def count(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: 1n+count(p)`, `  {M.count(1n) == 1n : Nat}`);
  await f.rejectEdit("ops_count 1", "1");
}, 60_000);

test("imported constructors retain their fields and module inside a shared list", async () => {
  const f = fixture(`type Item is Data:
  Token{n: Nat}

def get(x: Item) -> Nat:
  match x:
    case Token{n}: n

def keep(xs: +List<Item>) -> +List<Item>:
  xs`, `  for +x: M.Item
  {M.get(x) == M.get(M.Token{0n}) : Nat}

law items:
  for +xs: +List<M.Item>
  {M.keep(M.Token{1n} <> xs) == xs : +List<M.Item>}`);
  await f.rejectEdit("Token 0", "Token 1");
}, 60_000);

for (const [what, module, claim, from, to] of [
  ["takes a Maybe", `def get(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case None{}: 0n
    case Some{n}: n`, "M.get(Some{x}) == x : Nat", "≡ x", "≡ 0"],
  ["takes a type of the kernel", `import ./kernel.bend as K

def held(s: K.Slot) -> Nat:
  match s:
    case K.Free{}: 0n
    case K.Held{n}: n`, "M.held(K.Held{x}) == x : Nat", "≡ x", "≡ 0"],
  ["returns a type of the kernel", `import ./kernel.bend as K

def hold(n: Nat) -> K.Slot:
  K.Held{n}`, "M.hold(x) == K.Held{x} : K.Slot", "≡ Held x", "≡ Held 0"],
  ["takes a pair", `def left(p: Nat & Nat) -> Nat:
  (a, b) = p
  a`, "M.left(K.both(x)) == x : Nat", "≡ x", "≡ 7"],
  ["returns a pair", `def twin(n: Nat) -> Nat & Nat:
  (n, 7n)`, "K.first(M.twin(x)) == x : Nat", "≡ x", "≡ 7"],
] as const) {
  test(`the core checks a law about an import that ${what}`, async () => {
    const f = fixture(module, `  for +x: Nat\n  {${claim}}`);
    await f.rejectEdit(from, to);
  }, 60_000);
}

for (const [binder, prefix] of [["-A", ""], ["~A", "~"]] as const) {
  test(`different ${binder} specializations in a nested call remain separate operations`, async () => {
    const f = fixture(`def keep(${binder}: Type, x: A) -> A:
  x`, `  for +x: Nat
  {M.keep(${prefix}Bool, Nat.is_eq(M.keep(${prefix}Nat, x), x)) == True{} : Bool}`);
    await f.rejectEdit("ops_keep_Nat x", "ops_keep_Bool x");
  }, 60_000);
}

test("an imported generic forwards the original quantity and type to List.length", async () => {
  const f = fixture(`def size(-q: Quant, -A: Kind(q), xs: List<q, A>) -> Nat:
  List.length(q, A, xs)`, `  for xs: List<Nat>
  for +ys: +List<Bool>
  {M.size(&1, Nat, xs) == M.size(&2, Bool, ys) : Nat}`);
  const dir = join(f.crate, "roundtrip");
  const proof = readFileSync(join(dir, "LawsCore.bend"), "utf8");
  for (const [q, ty] of [["&2", "Nat"], ["&1", "Bool"]] as const) {
    const forged = proof.replace('StaticArgs{["&1", "Nat"]}', `StaticArgs{["${q}", "${ty}"]}`)
      .replace("M.size(&1, Nat, xs)", `M.size(${q}, ${ty}, xs)`);
    expect(forged).not.toBe(proof);
    const path = join(dir, "Forged.bend");
    writeFileSync(path, forged);
    await expect(new Source(engine, f.kernel, f.laws).checkFile(path)).rejects.toThrow(/Location:\s+(from|to)_rattle_claim/);
  }
  await f.rejectEdit("ops_size_Nat xs", "ops_size_Bool xs");
}, 60_000);

test("one erased target cannot certify a second quantity for the same element type", async () => {
  const f = fixture(`def keep(-q: Quant, -A: Kind(q), xs: List<q, A>) -> List<q, A>:
  xs`, `  for xs: List<Nat>
  {M.keep(&1, Nat, xs) == [] : List<Nat>}`);
  const text = readFileSync(f.laws, "utf8");
  writeFileSync(f.laws, text + "\nlaw other:\n  for +ys: +List<Nat>\n  {M.keep(&2, Nat, ys) == [] : +List<Nat>}\n");
  const out = join(f.crate, "..", "collision");
  const emit = (extra: string[]) => Bun.spawnSync([process.execPath, resolve(import.meta.dir, "../../src/cli.ts"),
    "--kernel", f.kernel, "--laws", f.laws, "--structural", "--laws-module", "--allow-unproved-laws",
    "--out", out, ...extra], { stdout: "pipe", stderr: "pipe" });
  const strict = emit(["--read-back", "--require-core"]);
  expect(strict.exitCode).toBe(1);
  expect(existsSync(out)).toBe(false);
  expect(emit([]).exitCode).toBe(0);
  const report = await roundtrip(engine, f.kernel, out, { laws: f.laws });
  expect(report.lawsCheckedBy?.other).toBeUndefined();
  expect(report.fallback).toContainEqual({ name: "law other", reason: expect.stringContaining("no unique checked specialization") });
}, 60_000);
