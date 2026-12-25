import { expect, test } from "bun:test";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkEffectsCore } from "./effects_core.ts";
import { checkSpecCore } from "./spec.ts";
import { collectDatas, emitTrieHelper, emitWholeFileProofs, parseSpecFile, quote, stripLeadingImportBase } from "./spec_common.ts";

const REPO = resolve(import.meta.dir, "../..");
const engine = await compiler();
const core = (file: string) => readFileSync(join(REPO, "checker/core", file), "utf8");
const LIMIT = "18446744073709551616";

async function withCrate(kernelCode: string, fn: (crate: string, kernel: string, spec: string) => Promise<void>) {
  const root = mkdtempSync(join(tmpdir(), "b2r-core-guards-"));
  try {
    const [kernel, crate] = [join(root, "guards.bend"), join(root, "crate")];
    mkdirSync(crate);
    writeFileSync(kernel, `import Base\n\n${kernelCode}`);
    const made = Bun.spawnSync(["bun", join(REPO, "src/cli.ts"), "--structural", "--compiler-lock", join(REPO, "bend-compiler.lock.json"),
      "--crate-name", "guards", "--kernel", kernel, "--out", crate], { cwd: REPO, stderr: "pipe" });
    if (made.exitCode) throw new Error(made.stderr.toString());
    await fn(crate, kernel, readFileSync(join(crate, "specs/Lib.antt"), "utf8"));
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}

/** Without any generator: Bend alone says what guards.bend makes of a specification. */
async function bendSays(kernel: string, spec: string, functions: string[], required: string[], answer: boolean, rulesOut: string[]) {
  const sf = parseSpecFile(spec);
  const text = emitWholeFileProofs(sf, spec).join("\n");
  const out = ["import Base", stripLeadingImportBase(core("syntax.bend")),
    "def lazy_bool(b: Bool, t: Unit -> Bool, f: Unit -> Bool) -> Bool:\n  match b:\n    case True{}: t(Unit{})\n    case False{}: f(Unit{})\n"];
  const constructors = ["true", "false", "zero", "suc", ...collectDatas(sf).flatMap((d) => d.ctors.map((c) => c.name))];
  emitTrieHelper(out, "is_constructor", "Bool", "lazy_bool", "", "", "False{}", constructors.map((c): [string, string] => [c, "True{}"]));
  const list = (xs: string[]) => `[${xs.map(quote).join(", ")}]`;
  out.push(core("guards.bend"), text.slice(0, text.search(/^(law|def) file_\w+/m)),
    `def answer() -> {guards_ok(spec(), ${list(functions)}, ${list(required)}) == ${answer ? "True" : "False"}{} : Bool}:\n  {==}\n`,
    `def open() -> {rules_out(spec(), ${list(functions)}) == ${list(rulesOut)} : List<&2, String>}:\n  {==}\n`);
  const file = join(kernel, "../Asked.bend");
  writeFileSync(file, out.join("\n"));
  await new Source(engine, kernel).checkFile(file);
}

const sums = `def add(a: Nat, b: Nat) -> Nat:
  match a:
    case 0n: b
    case 1n+p: 1n+add(p, b)

def twice(+n: Nat) -> Nat:
  add(n, n)

def thrice(+n: Nat) -> Nat:
  add(n, twice(n))

def more(n: Nat) -> Nat:
  add(n, 7n)

def same(a: Nat, b: Nat) -> Nat:
  add(a, b)

def pick(b: Bool, x: Nat, y: Nat) -> Nat:
  match b:
    case True{}: Nat.add(x, 3n)
    case False{}: y
`;
const names = ["add", "twice", "thrice", "more", "same", "pick"];
const needed = names.map((n) => `${n}_fits`);

test("Bend refuses a guard that asks for more than its function needs", async () => {
  await withCrate(sums, async (crate, kernel, spec) => {
    const honest = await checkSpecCore(engine, kernel, crate);
    expect(honest.errors).toEqual([]);
    expect(honest.fallback).toEqual([]);
    await bendSays(kernel, spec, names, needed, true, []);
    await bendSays(kernel, spec, names, [...needed, "other_fits"], false, []);

    for (const [label, from, to] of [
      ["a smaller number than 2^64", LIMIT, "4294967296"],
      ["at most instead of below", "(ltb (((x) + (3)))", "(leb (((x) + (3)))"],
      ["a sum that the function does not compute", "(ltb (((x) + (3)))", "(ltb (((x) + (4)))"],
      ["a product instead of a sum", "(ltb (((x) + (3)))", "(ltb (((x) * (3)))"],
      ["the sum of the other branch", "false ↦ true", `false ↦ (ltb (((x) + (3))) (${LIMIT}))`],
      ["the guard of another function", "twice_fits n = (add_fits (n) (n))", "twice_fits n = (thrice_fits (n))"],
      ["other arguments", "twice_fits n = (add_fits (n) (n))", "twice_fits n = (add_fits (n) (0))"],
    ] as const) {
      const changed = spec.replace(from, to);
      expect(changed, label).not.toBe(spec);
      await bendSays(kernel, changed, names, needed, false, []);
      writeFileSync(join(crate, "specs/Lib.antt"), changed);
      expect((await checkSpecCore(engine, kernel, crate)).errors.length, label).toBeGreaterThan(0);
    }
  });
}, 120_000);

test("a guard is false only where the types leave no input", async () => {
  await withCrate(sums, async (crate, kernel, spec) => {
    for (const [label, from, to] of [
      ["always false", "twice_fits n = (add_fits (n) (n))", "twice_fits n = false"],
      ["false for one case", "false ↦ true", "false ↦ false"],
      ["false next to an honest sum", "twice_fits n = (add_fits (n) (n))", "twice_fits n = ((add_fits (n) (n)) && (false))"],
    ] as const) {
      const changed = spec.replace(from, to);
      expect(changed, label).not.toBe(spec);
      await bendSays(kernel, changed, names, needed, true, [label === "false for one case" ? "pick_fits" : "twice_fits"]);
      writeFileSync(join(crate, "specs/Lib.antt"), changed);
      expect((await checkSpecCore(engine, kernel, crate)).errors.length, label).toBeGreaterThan(0);
    }
    const partial = spec.replace(/\nadd_fits zero b = true/, "");
    expect(partial).not.toBe(spec);
    writeFileSync(join(crate, "specs/Lib.antt"), partial);
    expect((await checkSpecCore(engine, kernel, crate)).errors.length, "a missing case").toBeGreaterThan(0);
  });

  await withCrate("def size(+n: Nat, w: Word(n)) -> Nat:\n  match n w:\n    case 0n WNil{}: 0n\n    case 1n+p WCon{b, t}: 1n+size(p, t)\n", async (crate, kernel, spec) => {
    const honest = await checkSpecCore(engine, kernel, crate);
    expect(honest.errors).toEqual([]);
    expect(honest.fallback).toEqual([]);
    expect(spec).toContain("WNil = false");
    const changed = spec.replace(/(size_fits \(suc \w+\) \(WCon \w+ \w+\)) = .*/, "$1 = false");
    expect(changed).not.toBe(spec);
    writeFileSync(join(crate, "specs/Lib.antt"), changed);
    expect((await checkSpecCore(engine, kernel, crate)).errors.length, "an input of the right width").toBeGreaterThan(0);
  });
}, 120_000);

test("no name of a function or a constructor lets a guard be false", async () => {
  const foo = (name: string) => `type Foo is Data:
  FooHandle{n: Nat}
  FooOther{}

def ${name}(x: Foo) -> Nat:
  match x:
    case FooHandle{n}: Nat.add(n, 3n)
    case FooOther{}: 0n
`;
  const sum = /(FooHandle \w+ ↦ )\(ltb [^|]*\(18446744073709551616\)\)/;
  for (const [name, cases] of [
    ["start_it", [[sum, "$1false"], [/(FooOther ↦ )true/, "$1false"]]],
    ["begin_it", [[sum, "$1false"]]],
  ] as const) {
    await withCrate(foo(name), async (crate, kernel, spec) => {
      const honest = await checkSpecCore(engine, kernel, crate);
      expect(honest.errors).toEqual([]);
      expect(honest.checked).toContain(name);
      await bendSays(kernel, spec, [name], [`${name}_fits`], true, []);
      for (const [from, to] of cases) {
        const changed = spec.replace(from, to);
        expect(changed, name).not.toBe(spec);
        await bendSays(kernel, changed, [name], [`${name}_fits`], true, [`${name}_fits`]);
        writeFileSync(join(crate, "specs/Lib.antt"), changed);
        expect((await checkSpecCore(engine, kernel, crate)).errors.length, `${name}: ${to}`).toBeGreaterThan(0);
      }
    });
  }
}, 120_000);

test("a handle of the user is no handle of the host, also next to IO.spawn", async () => {
  await withCrate(`type Server is Data:
  ServerHandle{port: Nat}
  ServerOff{}

def start_server(s: Server) -> Nat:
  match s:
    case ServerHandle{port}: Nat.add(port, 3n)
    case ServerOff{}: 0n

def say(n: Nat) -> IO(Unit):
  match n:
    case 0n: IO.print("a")
    case 1n+_: IO.print("b")

def main() -> IO(Unit):
  do IO<Unit>:
    IO.spawn(Unit, say(1n))
    say(start_server(ServerHandle{1n}))
`, async (crate, kernel, spec) => {
    const honest = await checkEffectsCore(engine, kernel, crate);
    expect(honest.errors).toEqual([]);
    expect(honest.fallback).toEqual([]);
    expect(honest.checked).toContain("start_server");
    expect(spec).toContain("start_IOUnit_fits");
    const changed = spec.replace(/(start_server_fits .*ServerHandle \w+ ↦ )\(ltb [^|]*\(18446744073709551616\)\)/, "$1false");
    expect(changed).not.toBe(spec);
    writeFileSync(join(crate, "specs/Lib.antt"), changed);
    const wrong = await checkEffectsCore(engine, kernel, crate);
    expect(wrong.errors.map((p) => p.reason).join("\n")).toContain("same_start_server_fits");
  });
}, 120_000);

test("only the handle of the host may be ruled out where a program starts", async () => {
  await withCrate(`def wait() -> IO(Unit):
  IO.print("a")

def main() -> IO(Unit):
  do IO<Unit>:
    IO.spawn(Unit, wait())
    IO.print("b")
`, async (crate, kernel, spec) => {
    const honest = await checkEffectsCore(engine, kernel, crate);
    expect(honest.errors).toEqual([]);
    expect(honest.fallback).toEqual([]);
    const changed = spec.replace("IOUnit1 ↦ true", "IOUnit1 ↦ false");
    expect(changed).not.toBe(spec);
    writeFileSync(join(crate, "specs/Lib.antt"), changed);
    const wrong = await checkEffectsCore(engine, kernel, crate);
    expect(wrong.errors.map((p) => p.reason).join("\n")).toContain("never_start_IOUnit_fits_M_IOUnit1");
    expect((await roundtrip(engine, kernel, crate)).unread.length).toBeGreaterThan(0);
  });
}, 120_000);

test("read-back accepts U32.max with mutual recursion and guarded operands of conditional primitives", async () => {
  await withCrate(`type MTree is Data:
  MTNode{val: U32, kids: MForest}
type MForest is Data:
  MFNil{}
  MFCon{head: MTree, tail: MForest}

@unsafe
def mtree(t: MTree, +acc: U32) -> U32:
  match t:
    case MTNode{+v, ks}:
      mfor(ks, U32.max(v, acc))

@unsafe
def mfor(f: MForest, +acc: U32) -> U32:
  match f:
    case MFNil{}: acc
    case MFCon{h, ts}:
      +a1 = mtree(h, acc)
      mfor(ts, a1)
`, async (crate, kernel) => {
    const report = await roundtrip(engine, kernel, crate);
    expect(report.unread).toEqual([]);
    expect(report.outside).toEqual([]);
    expect(report.confirmed).toBe(report.equations);
  });

  await withCrate(`def div_max(a: U32, b: U32, c: U32) -> U32:
  U32.div(U32.max(a, b), c)

def mod_max(a: U32, b: U32, c: U32) -> U32:
  U32.mod(U32.max(a, b), c)

def shln_max(a: U32, b: U32, c: Nat) -> U32:
  U32.shln(U32.max(a, b), c)

def shrn_max(a: U32, b: U32, c: Nat) -> U32:
  U32.shrn(U32.max(a, b), c)
`, async (crate, kernel) => {
    const report = await roundtrip(engine, kernel, crate);
    expect(report.unread).toEqual([]);
    expect(report.outside).toEqual([]);
    expect(report.confirmed).toBe(report.equations);
    expect(Object.values(report.checkedBy ?? {})).toEqual(Array(report.functions).fill("core"));
  });

  await withCrate(`def atan2_add(x: F32, n: Nat) -> F32:
  F32.atan2(x, F32.from_nat(Nat.add(n, 1n)))
`, async (crate, kernel) => {
    const report = await roundtrip(engine, kernel, crate);
    expect(report.unread).toEqual([]);
    expect(report.outside).toEqual([]);
    expect(report.confirmed).toBe(report.equations);
    expect(Object.values(report.checkedBy ?? {})).toEqual(["core"]);
  });
}, 120_000);
