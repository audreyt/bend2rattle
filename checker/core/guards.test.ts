// not Bend: load the compiler, feed generated fixtures to the Bend guard laws and check the read-back result.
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

test("refuses dead-let overflow, constant-overflow ltb, and duplicate _fits_here guards", async () => {
  await withCrate("def id(n: Nat) -> Nat:\n  n\n", async (crate, kernel, spec) => {
    const header = spec.slice(0, spec.indexOf("unfoldable pub id"));
    const headerMul = header.replace("from RattleGenerated.Prelude use ", "from RattleGenerated.Prelude use ◌*◌, ");
    const guardedRt = `#[total]
pub fn id(n: u64) -> u64
    requires fits { specs.id_fits (n) ≡ true }
    ensures def_eq { result ≡ specs.id (n) }
{
    42u64
}
`;
    writeFileSync(join(crate, "src/kernel.rt"), guardedRt);

    const cases: [string, string][] = [
      // Finding 07 Case A: dead-let overflow makes id_fits identically false.
      ["dead-let overflow", `${header}unfoldable pub id : ℕ → ℕ\nid n = (let dead = (${LIMIT} + 0) in n)\n\nabbrev pub id_fits : ℕ → Bool\nid_fits n = (ltb (${LIMIT} + 0) ${LIMIT})\n`],
      // Relative: dead-let domain narrowing (not even overflowing for small n).
      ["dead-let narrowing", `${header}unfoldable pub id : ℕ → ℕ\nid n = (let dead = (n + 1) in n)\n\nabbrev pub id_fits : ℕ → Bool\nid_fits n = (ltb (n + 1) ${LIMIT})\n`],
      // Relative: transitive dead-let chain.
      ["transitive dead-let", `${header}unfoldable pub id : ℕ → ℕ\nid n = (let a = (n + 1) in (let b = a in n))\n\nabbrev pub id_fits : ℕ → Bool\nid_fits n = (ltb (n + 1) ${LIMIT})\n`],
      // Relative: constant-overflowing product without any let (0 * (2^32 * 2^32) + n == n by refl).
      ["zero-times-overflow-product", `${headerMul}unfoldable pub id : ℕ → ℕ\nid n = (((0) * ((4294967296) * (4294967296))) + (n))\n\nabbrev pub id_fits : ℕ → Bool\nid_fits n = (ltb ((4294967296) * (4294967296)) ${LIMIT})\n`],
      // Relative: symbolic + (2^64 - 1) + 1 always >= 2^64 without any let.
      ["zero-times-overflow-sum", `${headerMul}unfoldable pub id : ℕ → ℕ\nid n = (((0) * (((n) + (18446744073709551615)) + (1))) + (n))\n\nabbrev pub id_fits : ℕ → Bool\nid_fits n = (ltb (((n) + (18446744073709551615)) + (1)) ${LIMIT})\n`],
      // Finding 07 Case B: decoy id_fits_here shadows id_fits = false.
      ["duplicate id_fits_here", `${header}unfoldable pub id : ℕ → ℕ\nid n = n\n\nabbrev pub id_fits : ℕ → Bool\nid_fits n = false\n\nabbrev pub id_fits_here : ℕ → Bool\nid_fits_here n = (elim (true) [ true ↦ true | false ↦ false ])\n`],
      // Relative: 3x _here suffix.
      ["duplicate id_fits_here_here_here", `${header}unfoldable pub id : ℕ → ℕ\nid n = n\n\nabbrev pub id_fits : ℕ → Bool\nid_fits n = false\n\nabbrev pub id_fits_here_here_here : ℕ → Bool\nid_fits_here_here_here n = (elim (true) [ true ↦ true | false ↦ false ])\n`],
    ];

    for (const [label, badSpec] of cases) {
      writeFileSync(join(crate, "specs/Lib.antt"), badSpec);
      await bendSays(kernel, badSpec, ["id"], ["id_fits"], false, label.startsWith("duplicate") ? ["id_fits", label.split(" ")[1]!] : []);
      const coreRes = await checkSpecCore(engine, kernel, crate);
      expect(coreRes.errors.length + coreRes.fallback.length, `${label} must not pass core`).toBeGreaterThan(0);
      const rtRes = await roundtrip(engine, kernel, crate);
      expect(rtRes.unread.length, `${label} must not pass roundtrip`).toBeGreaterThan(0);
    }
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

test("confirms dead-let guards only when Bend proves each operand and branch by {==}", async () => {
  // 1. Dead lets in tail_pin shape, +, *, 2n+a, pattern/computed/ADT branches, nested & chained
  //    dead lets, recursion, a caller, an inlined helper, and a helper in LAWS.bend.
  const root = mkdtempSync(join(tmpdir(), "b2r-deadlet-honest-"));
  try {
    const kernel = join(root, "kernel.bend");
    const laws = join(root, "LAWS.bend");
    const crate = join(root, "crate");
    mkdirSync(crate);
    writeFileSync(kernel, `import Base

def is_zero(n: Nat) -> Bool:
  match n:
    case 0n: True{}
    case 1n+_: False{}

def big(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: 1n+big(p)

def side(a: Nat, b: Nat) -> Nat:
  x = big(a)
  big(b)

def dead_add(a: Nat, b: Nat) -> Nat:
  x = Nat.add(a, 5n)
  b

def dead_mul(a: Nat, b: Nat) -> Nat:
  x = Nat.mul(a, 5n)
  b

def dead_succ(a: Nat, b: Nat) -> Nat:
  x : Nat = 2n+a
  b

def dead_branch(c: Bool, a: Nat, b: Nat) -> Nat:
  match c:
    case True{}:
      x = big(a)
      big(b)
    case False{}:
      b

def dead_pick(n: Nat, a: Nat, +b: Nat) -> Nat:
  Bool.pick(Nat, is_zero(n), (x = big(a); b), b)

def dead_adt(m: Maybe<Nat>, b: Nat) -> Nat:
  match m:
    case None{}: b
    case Some{a}:
      x = big(a)
      b

def dead_chain(a: Nat, c: Nat) -> Nat:
  x = big(a)
  y = big(x)
  big(c)

def dead_in_dead(a: Nat, b: Nat, c: Nat) -> Nat:
  f : Unit -> Nat = u =>
    x = big(a)
    big(b)
  y = f(Unit{})
  big(c)

def rec_dead(n: Nat, +a: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p:
      x = big(a)
      rec_dead(p, a)

def caller(a: Nat, b: Nat) -> Nat:
  side(a, b)

def drop_it(A: Data, x: A, b: Nat) -> Nat:
  b

def dead_inlined(a: Nat, b: Nat) -> Nat:
  drop_it(Nat, big(a), b)
`);
    writeFileSync(laws, `import Base
import ./kernel.bend as K

def dead_helper(a: Nat, b: Nat) -> Nat:
  x = K.big(a)
  K.big(b)

law side_eq:
  for a: Nat
  for b: Nat
  {K.side(a, b) == K.big(b) : Nat}

law helper_eq:
  for a: Nat
  for b: Nat
  {dead_helper(a, b) == K.big(b) : Nat}
`);
    const made = Bun.spawnSync(["bun", join(REPO, "src/cli.ts"), "--structural", "--compiler-lock", join(REPO, "bend-compiler.lock.json"),
      "--crate-name", "deadlet_honest", "--kernel", kernel, "--laws", laws, "--laws-module", "--allow-unproved-laws", "--out", crate], { cwd: REPO, stderr: "pipe" });
    if (made.exitCode) throw new Error(made.stderr.toString());

    const honest = await roundtrip(engine, kernel, crate, { laws });
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBe(honest.equations);
    expect(honest.laws).toBe(2);
    expect(Object.values(honest.lawsCheckedBy ?? {})).toEqual(["core", "core"]);
    expect(readFileSync(join(crate, "roundtrip/Back.bend"), "utf8")).toContain("law dead_side_fits_");

    // Moving big(a) + big_fits(a) into the False branch of dead_branch must be refused
    // even when BOTH specs/Lib.antt and src/kernel.rt are forged.
    const specPath = join(crate, "specs/Lib.antt");
    const rtPath = join(crate, "src/kernel.rt");
    const honestSpec = readFileSync(specPath, "utf8");
    const honestRt = readFileSync(rtPath, "utf8");

    const badBranchSpec = honestSpec
      .replace("dead_branch c a b = (elim (c) [ true ↦ (let ", "dead_branch c a b = (elim (c) [ true ↦ (let ")
      .replace("| false ↦ b ])", "| false ↦ (let forged : ℕ = (big (a)) in b) ])")
      .replace("| false ↦ true ]", "| false ↦ (big_fits (a)) ]");
    expect(badBranchSpec).not.toBe(honestSpec);
    writeFileSync(specPath, badBranchSpec);
    const badBranchSpecRes = await roundtrip(engine, kernel, crate, { laws });
    expect(badBranchSpecRes.unread).toEqual([{ name: "dead_branch_fits", reason: "it asks for more than the function needs: big_fits" }]);

    const badBranchRt = honestRt.replace(
      /(pub fn dead_branch[\s\S]*?else \{\n\s*)b/,
      "$1let forged = big(a);\n        b",
    );
    expect(badBranchRt).not.toBe(honestRt);
    writeFileSync(rtPath, badBranchRt);
    const badBranchBothRes = await roundtrip(engine, kernel, crate, { laws });
    expect(badBranchBothRes.unread).toEqual([{ name: "dead_branch_fits", reason: "it asks for more than the function needs: big_fits" }]);
    writeFileSync(specPath, honestSpec);
    writeFileSync(rtPath, honestRt);

    // Moving big_fits(a) into the False branch of computed Bool.pick must also be refused.
    const badPickSpec = honestSpec
      .replace(
        "dead_pick n a b = (cond ((is_zero (n))) ((let b2r_local7 = (big (a)) in b)) (b))",
        "dead_pick n a b = (cond ((is_zero (n))) ((let b2r_local7 = (big (a)) in b)) ((let forged : ℕ = (big (a)) in b)))",
      )
      .replace(
        "dead_pick_fits n a b = (cond ((is_zero (n))) ((big_fits (a))) (true))",
        "dead_pick_fits n a b = (cond ((is_zero (n))) ((big_fits (a))) ((big_fits (a))))",
      );
    expect(badPickSpec).not.toBe(honestSpec);
    writeFileSync(specPath, badPickSpec);
    const badPickRes = await roundtrip(engine, kernel, crate, { laws });
    expect(badPickRes.unread).toEqual([{ name: "dead_pick_fits", reason: "it asks for more than the function needs: big_fits" }]);
    writeFileSync(specPath, honestSpec);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }

  // 2. Dead let with erased-only use and IO (tail_pin shape).
  await withCrate(`def big(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: 1n+big(p)

def take_erased(-x: Nat, b: Nat) -> Nat:
  b

def dead_erased(a: Nat, b: Nat) -> Nat:
  x = big(a)
  take_erased!(x, big(b))

def main() -> IO(Unit):
  IO.print(Nat.show(dead_erased(5n, 3n)))
`, async (crate, kernel) => {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBe(honest.equations);
  });
}, 120_000);

test("refuses a forged dead let beside an honest one for +, *, and calls, with or without kernel.rt forged", async () => {
  // 1. Addition (+): honest `x = Nat.add(a, 5n)` beside forged `a + 18446744073709551000`.
  await withCrate(`def side_add(a: Nat, b: Nat) -> Nat:
  x = Nat.add(a, 5n)
  b
`, async (crate, kernel, spec) => {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBe(honest.equations);

    const specPath = join(crate, "specs/Lib.antt");
    const rtPath = join(crate, "src/kernel.rt");
    const honestRt = readFileSync(rtPath, "utf8");

    const forgedSpec = spec
      .replace(
        /side_add a b = (\(let b2r_local\d+ : ℕ = \(\(a\) \+ \(5\)\) in b\))/,
        "side_add a b = (let forged : ℕ = ((a) + (18446744073709551000)) in $1)",
      )
      .replace(
        "side_add_fits a b = (ltb (((a) + (5))) (18446744073709551616))",
        "side_add_fits a b = (((ltb (((a) + (5))) (18446744073709551616))) && ((ltb (((a) + (18446744073709551000))) (18446744073709551616))))",
      );
    expect(forgedSpec).not.toBe(spec);
    writeFileSync(specPath, forgedSpec);
    const specOnly = await roundtrip(engine, kernel, crate);
    expect(specOnly.unread).toEqual([{ name: "side_add_fits", reason: "it asks for more than the function needs: ltb" }]);

    const forgedRt = honestRt.replace(
      /(let b2r_local\d+ = a \+ 5u64;)/,
      "let forged = a + 18446744073709551000u64;\n    $1",
    );
    expect(forgedRt).not.toBe(honestRt);
    writeFileSync(rtPath, forgedRt);
    const bothForged = await roundtrip(engine, kernel, crate);
    expect(bothForged.unread).toEqual([{ name: "side_add_fits", reason: "it asks for more than the function needs: ltb" }]);

    // Unreachable-arm trick: `let forged = (a + 18446744073709551000) in elim (true) [ true ↦ ... | false ↦ forged ]`.
    const hiddenSpec = spec
      .replace(
        /side_add a b = (\(let b2r_local\d+ : ℕ = \(\(a\) \+ \(5\)\) in b\))/,
        "side_add a b = (let forged : ℕ = ((a) + (18446744073709551000)) in (elim (true) [ true ↦ $1 | false ↦ forged ]))",
      )
      .replace(
        "side_add_fits a b = (ltb (((a) + (5))) (18446744073709551616))",
        "side_add_fits a b = (((ltb (((a) + (5))) (18446744073709551616))) && ((ltb (((a) + (18446744073709551000))) (18446744073709551616))))",
      );
    expect(hiddenSpec).not.toBe(spec);
    writeFileSync(specPath, hiddenSpec);
    const hiddenRes = await roundtrip(engine, kernel, crate);
    expect(hiddenRes.unread).toEqual([{ name: "side_add_fits", reason: "it asks for more than the function needs: ltb" }]);
  });

  // 2. Multiplication (*): honest `x = Nat.mul(a, 5n)` beside forged `a * 1000000000`.
  await withCrate(`def side_mul(a: Nat, b: Nat) -> Nat:
  x = Nat.mul(a, 5n)
  b
`, async (crate, kernel, spec) => {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBe(honest.equations);

    const specPath = join(crate, "specs/Lib.antt");
    const rtPath = join(crate, "src/kernel.rt");
    const honestRt = readFileSync(rtPath, "utf8");

    const forgedSpec = spec
      .replace(
        /side_mul a b = (\(let b2r_local\d+ : ℕ = \(\(a\) \* \(5\)\) in b\))/,
        "side_mul a b = (let forged : ℕ = ((a) * (1000000000)) in $1)",
      )
      .replace(
        "side_mul_fits a b = (ltb (((a) * (5))) (18446744073709551616))",
        "side_mul_fits a b = (((ltb (((a) * (5))) (18446744073709551616))) && ((ltb (((a) * (1000000000))) (18446744073709551616))))",
      );
    expect(forgedSpec).not.toBe(spec);
    writeFileSync(specPath, forgedSpec);
    const specOnly = await roundtrip(engine, kernel, crate);
    expect(specOnly.unread).toEqual([{ name: "side_mul_fits", reason: "it asks for more than the function needs: ltb" }]);

    const forgedRt = honestRt.replace(
      /(let b2r_local\d+ = a \* 5u64;)/,
      "let forged = a * 1000000000u64;\n    $1",
    );
    expect(forgedRt).not.toBe(honestRt);
    writeFileSync(rtPath, forgedRt);
    const bothForged = await roundtrip(engine, kernel, crate);
    expect(bothForged.unread).toEqual([{ name: "side_mul_fits", reason: "it asks for more than the function needs: ltb" }]);
  });

  // 3. Function call: honest `x = big(a)` beside forged `big(b)`.
  await withCrate(`def big(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: 1n+big(p)

def side_call(a: Nat, b: Nat) -> Nat:
  x = big(a)
  b
`, async (crate, kernel, spec) => {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(honest.outside).toEqual([]);
    expect(honest.confirmed).toBe(honest.equations);

    const specPath = join(crate, "specs/Lib.antt");
    const rtPath = join(crate, "src/kernel.rt");
    const honestRt = readFileSync(rtPath, "utf8");

    const forgedSpec = spec
      .replace(
        /side_call a b = (\(let b2r_local\d+ : ℕ = \(big \(a\)\) in b\))/,
        "side_call a b = (let forged : ℕ = (big (b)) in $1)",
      )
      .replace(
        "side_call_fits a b = (big_fits (a))",
        "side_call_fits a b = (((big_fits (a))) && ((big_fits (b))))",
      );
    expect(forgedSpec).not.toBe(spec);
    writeFileSync(specPath, forgedSpec);
    const specOnly = await roundtrip(engine, kernel, crate);
    expect(specOnly.unread).toEqual([{ name: "side_call_fits", reason: "it asks for more than the function needs: big_fits" }]);

    const forgedRt = honestRt.replace(
      /(let b2r_local\d+ = big\(a\);)/,
      "let forged = big(b);\n    $1",
    );
    expect(forgedRt).not.toBe(honestRt);
    writeFileSync(rtPath, forgedRt);
    const bothForged = await roundtrip(engine, kernel, crate);
    expect(bothForged.unread).toEqual([{ name: "side_call_fits", reason: "it asks for more than the function needs: big_fits" }]);
  });

  // 4. Forgery control on functions with NO dead let (both specs/Lib.antt and src/kernel.rt forged).
  await withCrate(`def bomb(n: Nat) -> Nat:
  Nat.add(n, 1000n)

def id(n: Nat) -> Nat:
  n

def add_one(a: Nat, b: Nat) -> Nat:
  Nat.add(a, 1n)
`, async (crate, kernel, spec) => {
    const honest = await roundtrip(engine, kernel, crate);
    expect(honest.unread).toEqual([]);
    expect(Object.values(honest.checkedBy ?? {})).toEqual(["core", "core", "core"]);

    const rtPath = join(crate, "src/kernel.rt");
    const specPath = join(crate, "specs/Lib.antt");
    const honestRt = readFileSync(rtPath, "utf8");

    const forgedCallSpec = spec.replace(
      "unfoldable pub id : ℕ → ℕ\nid n = n",
      "unfoldable pub id : ℕ → ℕ\nid n = (let dead = (bomb (n)) in n)\n\nabbrev pub id_fits : ℕ → Bool\nid_fits n = (bomb_fits (n))",
    );
    const forgedCallRt = honestRt.replace(
      /pub fn id\(n: u64\) -> u64\n    ensures def_eq \{ result ≡ specs\.id \(n\) \}\n\{\n    n\n\}/,
      "pub fn id(n: u64) -> u64\n    requires fits { specs.id_fits (n) ≡ true }\n    ensures def_eq { result ≡ specs.id (n) }\n{\n    let dead = bomb(n);\n    n\n}",
    );
    expect(forgedCallSpec).not.toBe(spec);
    expect(forgedCallRt).not.toBe(honestRt);
    writeFileSync(specPath, forgedCallSpec);
    writeFileSync(rtPath, forgedCallRt);
    const rCall = await roundtrip(engine, kernel, crate);
    expect(rCall.unread).toEqual([{ name: "id_fits", reason: "it asks for more than the function needs: bomb_fits" }]);

    writeFileSync(rtPath, honestRt);
    const forgedPiggySpec = spec
      .replace("add_one a b = ((a) + (1))", "add_one a b = (let dead : ℕ = ((b) + (18446744073709551615)) in ((a) + (1)))")
      .replace("add_one_fits a b = (ltb (((a) + (1))) (18446744073709551616))", "add_one_fits a b = (((ltb (((b) + (18446744073709551615))) (18446744073709551616))) && ((ltb (((a) + (1))) (18446744073709551616))))");
    const forgedPiggyRt = honestRt.replace(
      "a + 1u64",
      "{ let dead = b + 18446744073709551615u64; a + 1u64 }",
    );
    expect(forgedPiggySpec).not.toBe(spec);
    expect(forgedPiggyRt).not.toBe(honestRt);
    writeFileSync(specPath, forgedPiggySpec);
    writeFileSync(rtPath, forgedPiggyRt);
    const rPiggy = await roundtrip(engine, kernel, crate);
    expect(rPiggy.unread).toEqual([{ name: "add_one_fits", reason: "it asks for more than the function needs: ltb" }]);
  });
}, 120_000);

test("a guard cannot shadow true, false, or cond with let", async () => {
  await withCrate(`def no() -> Bool:
  False{}

def bad_cond(c: Bool, a: Bool, b: Bool) -> Bool:
  False{}

def add(a: Nat, b: Nat) -> Nat:
  Nat.add(a, b)
`, async (_crate, kernel, spec) => {
    const fns = ["k_no", "bad_cond", "add"];
    await bendSays(kernel, spec, fns, ["add_fits"], true, []);
    for (const [label, body] of [
      ["let shadows true with false", "(let true = false in true)"],
      ["let shadows true with helper", "(let true = k_no in true)"],
      ["let shadows cond with helper", "(let cond = bad_cond in (cond true true true))"],
    ] as const) {
      const changed = spec.replace(/add_fits a b = .*/, `add_fits a b = ${body}`);
      expect(changed, label).not.toBe(spec);
      await bendSays(kernel, changed, fns, ["add_fits"], false, []);
    }
  });
}, 120_000);

test("a false condition is data, a false guard result still rules out an input", async () => {
  const source = `def first_time(precise: Bool, ms: Nat, sec: Nat) -> Nat:
  Bool.pick(Nat, False{}, ms, Nat.add(Nat.mul(sec, 1000n), 999n))
`;
  await withCrate(source, async (crate, kernel, spec) => {
    const vars = ["first_time"], required = ["first_time_fits"];
    const fits = /^first_time_fits precise ms sec = (.*)$/m.exec(spec)![1]!;
    expect(fits).toStartWith("(cond (false) (true) ");
    await bendSays(kernel, spec, vars, required, true, []);
    const report = await checkSpecCore(engine, kernel, crate);
    expect(report.errors).toEqual([]);
    expect(report.fallback).toEqual([]);
    for (const [test, yes, no] of [["false", "true", "false"], ["true", "false", "true"], ["precise", "true", "false"]]) {
      const changed = spec.replace(fits, `(cond (${test}) (${yes}) (${no}))`);
      await bendSays(kernel, changed, vars, required, true, required);
      writeFileSync(join(crate, "specs/Lib.antt"), changed);
      expect((await checkSpecCore(engine, kernel, crate)).errors.length).toBeGreaterThan(0);
    }
  });
}, 120_000);
