import { expect, test } from "bun:test";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler, Source } from "../book.ts";
import { checkSpecCore } from "./spec.ts";
import { emitWholeFileProofs, parseSpecFile } from "./spec_common.ts";

const REPO = resolve(import.meta.dir, "../..");
const engine = await compiler();

function emitCrate(
  name: string,
  kernelPath: string,
  outDir: string,
  lawsPath?: string,
): void {
  const args = [
    "bun",
    join(REPO, "src/cli.ts"),
    "--structural",
    "--compiler-lock",
    join(REPO, "bend-compiler.lock.json"),
    "--crate-name",
    name,
    "--kernel",
    kernelPath,
    "--out",
    outDir,
  ];
  if (lawsPath) {
    args.push("--laws", lawsPath, "--laws-module", "--allow-unproved-laws");
  }
  const res = Bun.spawnSync(args, { cwd: REPO, stderr: "pipe", stdout: "pipe" });
  if (res.exitCode !== 0) {
    throw new Error(`cli.ts failed for ${name}: ${res.stderr.toString()}`);
  }
}

async function withExample(
  name: string,
  kernelRel: string,
  lawsRel: string | undefined,
  fn: (dir: string, kernelPath: string, lawsPath?: string) => Promise<void>,
) {
  const dir = mkdtempSync(join(tmpdir(), `b2r-core-ex-${name}-`));
  try {
    const kernelPath = join(REPO, kernelRel);
    const lawsPath = lawsRel ? join(REPO, lawsRel) : undefined;
    emitCrate(name, kernelPath, dir, lawsPath);
    await fn(dir, kernelPath, lawsPath);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

async function withInlineCrate(
  name: string,
  kernelCode: string,
  fn: (crateDir: string, kernelPath: string, workDir: string) => Promise<void>,
) {
  const root = mkdtempSync(join(tmpdir(), `b2r-core-neg-${name}-`));
  try {
    const kernelPath = join(root, `${name}.bend`);
    const crateDir = join(root, "crate");
    const workDir = join(root, "work");
    mkdirSync(workDir, { recursive: true });
    writeFileSync(kernelPath, kernelCode, "utf8");
    emitCrate(name, kernelPath, crateDir);
    await fn(crateDir, kernelPath, workDir);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}

// ---------------------------------------------------------------------------
// 1. All 5 examples: whole-file + every function, helper, and `_fits` guard.
// ---------------------------------------------------------------------------

test("checks the last digit even when one equation exceeds the chunk size", async () => {
  await withInlineCrate("long_line", "import Base\n\ndef keep(n: Nat) -> Nat:\n  n\n", async (dir, kernel, work) => {
    const spec = readFileSync(join(dir, "specs/Lib.antt"), "utf8");
    let term = "1".repeat(16);
    for (let i = 0; i < 10; i++) term = `(${term} + ${term})`;
    const text = `${spec}\nabbrev pub large : ℕ\nlarge = ${term} + 0\n`;
    const tree = parseSpecFile(text);
    const path = join(work, "Long.bend");
    const syntax = readFileSync(join(import.meta.dir, "syntax.bend"), "utf8");
    const source = new Source(engine, kernel);
    const prove = async (expected: string) => {
      writeFileSync(path, [syntax, ...emitWholeFileProofs(tree, expected)].join("\n"));
      await source.checkFile(path);
    };
    await prove(text);
    await expect(prove(text.slice(0, -2) + "1\n")).rejects.toThrow(/file_text/);
  });
}, 30_000);

test("checks transfer example (whole file, mirrors, functions, _fits guards)", async () => {
  await withExample("transfer", "examples/transfer/kernel.bend", "examples/transfer/LAWS.bend", async (dir, k, l) => {
    const r = await checkSpecCore(engine, k, dir, { lawsPath: l });
    expect(r.wholeFileChecked).toBe(true);
    expect(r.fallback).toEqual([]);
    expect(r.outside).toEqual([]);
    expect(r.errors).toEqual([]);
    expect(r.checked).toContain("transfer");
    expect(r.checked).toContain("sum");
    expect(r.checked).toContain("transfer_fits");
    expect(r.checked).toContain("sum_fits");
  });
});

test("checks laws example (whole file, L.Booking proof erasure, K + L defs)", async () => {
  await withExample("laws", "examples/laws/kernel.bend", "examples/laws/LAWS.bend", async (dir, k, l) => {
    const r = await checkSpecCore(engine, k, dir, { lawsPath: l });
    expect(r.wholeFileChecked).toBe(true);
    expect(r.fallback).toEqual([]);
    expect(r.outside).toEqual([]);
    expect(r.errors).toEqual([]);
    expect(r.checked.length).toBe(5);
  });
});

test("checks lists example (whole file, recursive ADTs, b2r_size_*, _fits guards)", async () => {
  await withExample("lists", "examples/lists/kernel.bend", "examples/lists/LAWS.bend", async (dir, k, l) => {
    const r = await checkSpecCore(engine, k, dir, { lawsPath: l });
    expect(r.wholeFileChecked).toBe(true);
    expect(r.fallback).toEqual([]);
    expect(r.outside).toEqual([]);
    expect(r.errors).toEqual([]);
    expect(r.checked).toContain("count_fits");
    expect(r.checked).toContain("plus_one_fits");
    expect(r.checked).toContain("times_fits");
    expect(r.checked).toContain("b2r_size_ListNat");
    expect(r.checked).toContain("b2r_size_Tree");
    expect(r.checked.length).toBe(17);
  });
});

test("checks checkin example (whole file, 5 ADTs, 12 functions)", async () => {
  await withExample("checkin", "examples/checkin/kernel.bend", "examples/checkin/LAWS.bend", async (dir, k, l) => {
    const r = await checkSpecCore(engine, k, dir, { lawsPath: l });
    expect(r.wholeFileChecked).toBe(true);
    expect(r.fallback).toEqual([]);
    expect(r.outside).toEqual([]);
    expect(r.errors).toEqual([]);
    expect(r.checked.length).toBe(12);
  });
});

test(
  "checks press example (chunked >10KB whole file, 14 ADTs, 72 fns, 19 lit_*, 2 b2r_size_*)",
  async () => {
    await withExample("press", "examples/press/press_kernel.bend", "examples/press/LAWS.bend", async (dir, k, l) => {
      const r = await checkSpecCore(engine, k, dir, { lawsPath: l });
      expect(r.wholeFileChecked).toBe(true);
      expect(r.fallback).toEqual([]);
      expect(r.outside).toEqual([]);
      expect(r.errors).toEqual([]);
      expect(r.checked.length).toBe(93);
    });
  },
  60_000,
);

// ---------------------------------------------------------------------------
// 2. All 3 spec forgeries (end-to-end AND direct AST forgery inside Bend!).
// ---------------------------------------------------------------------------

test("refuses lost_parentheses forgery (both end-to-end and forged CoreSpec.bend AST)", async () => {
  const kernel = `import Base

def area(x: Nat) -> Nat:
  Nat.mul(Nat.add(x, 1n), 2n)
`;
  await withInlineCrate("area", kernel, async (crateDir, kernelPath, workDir) => {
    // Honest version passes.
    const honest = await checkSpecCore(engine, kernelPath, crateDir, { workDir });
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.errors).toEqual([]);
    expect(honest.proofFile).toBeDefined();

    // Direct AST forgery in CoreSpec.bend: drop parens around `x + 1` in BOTH tree and expected text.
    const proofText = readFileSync(honest.proofFile!, "utf8");
    const sum = 'Op{"+", Pa{Nm{"x"}}, Pa{Nu{"1"}}}';
    const areaOld = `Eq{Ap{Nm{"area"}, Nm{"x"}}, Pa{Op{"*", Pa{Pa{${sum}}}, Pa{Nu{"2"}}}}}`;
    const areaNew = `Eq{Ap{Nm{"area"}, Nm{"x"}}, Pa{Op{"*", ${sum}, Pa{Nu{"2"}}}}}`;
    expect(proofText).toContain(areaOld);
    const forgedProof = proofText
      .replace(areaOld, areaNew)
      .replaceAll("area x = ((((x) + (1))) * (2))", "area x = ((x) + (1) * (2))");
    const forgedPath = join(workDir, "ForgedLostParens.bend");
    writeFileSync(forgedPath, forgedProof, "utf8");
    const src = new Source(engine, kernelPath);
    await expect(src.checkFile(forgedPath)).rejects.toThrow(/file_reads_ok/);

    // End-to-end forged specs/Lib.antt is also refused.
    const specPath = join(crateDir, "specs/Lib.antt");
    const specText = readFileSync(specPath, "utf8");
    writeFileSync(specPath, specText.replace("area x = ((((x) + (1))) * (2))", "area x = ((x) + (1) * (2))"), "utf8");
    const bad = await checkSpecCore(engine, kernelPath, crateDir);
    expect(bad.errors.length).toBeGreaterThan(0);
  });
});

test("refuses number_as_pattern forgery (both end-to-end and forged CoreSpec.bend AST)", async () => {
  const kernel = `import Base

def two(n: Nat) -> Nat:
  2n
`;
  await withInlineCrate("two", kernel, async (crateDir, kernelPath, workDir) => {
    const honest = await checkSpecCore(engine, kernelPath, crateDir, { workDir });
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.errors).toEqual([]);

    // Direct AST forgery: prepend `two 0 = 1` in both tree and expected text.
    const proofText = readFileSync(honest.proofFile!, "utf8");
    const oldEq = 'Eq{Ap{Nm{"two"}, Nm{"n"}}, Nu{"2"}}';
    const newEq = 'Eq{Ap{Nm{"two"}, Nu{"0"}}, Nu{"1"}}, Eq{Ap{Nm{"two"}, Nm{"n"}}, Nu{"2"}}';
    expect(proofText).toContain(oldEq);
    const forgedProof = proofText
      .replace(oldEq, newEq)
      .replace('    "two n = 2"', '    "two 0 = 1",\n    "two n = 2"')
      .replace("two n = 2\\n", "two 0 = 1\\ntwo n = 2\\n");
    const forgedPath = join(workDir, "ForgedNumPat.bend");
    writeFileSync(forgedPath, forgedProof, "utf8");
    const src = new Source(engine, kernelPath);
    await expect(src.checkFile(forgedPath)).rejects.toThrow(/mean_two|Bad/);

    // End-to-end forged specs/Lib.antt is also refused.
    const specPath = join(crateDir, "specs/Lib.antt");
    const specText = readFileSync(specPath, "utf8");
    writeFileSync(specPath, specText.replace("two n = 2\n", "two 0 = 1\ntwo n = 2\n"), "utf8");
    const bad = await checkSpecCore(engine, kernelPath, crateDir);
    expect(bad.errors.length).toBeGreaterThan(0);
  });
});

test("refuses constructor_as_input forgery (both end-to-end and forged CoreSpec.bend AST)", async () => {
  const kernel = `import Base

def two(n: Nat) -> Nat:
  2n
`;
  await withInlineCrate("two_ctor", kernel, async (crateDir, kernelPath, workDir) => {
    const honest = await checkSpecCore(engine, kernelPath, crateDir, { workDir });
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.errors).toEqual([]);

    // Direct AST forgery: `two zero = 2; two n = 1` + import `zero, suc`.
    const proofText = readFileSync(honest.proofFile!, "utf8");
    const oldEq = 'Eq{Ap{Nm{"two"}, Nm{"n"}}, Nu{"2"}}';
    const newEq = 'Eq{Ap{Nm{"two"}, Nm{"zero"}}, Nu{"2"}}, Eq{Ap{Nm{"two"}, Nm{"n"}}, Nu{"1"}}';
    const cmpLine = "from Rattle.core.specs.Traits.Cmp use text_eq";
    const cmpTree = 'ImpFrom{"Rattle.core.specs.Traits.Cmp", ["text_eq"]}';
    const forgedProof = proofText
      .replace(oldEq, newEq)
      .replace(cmpTree, `${cmpTree}, ImpFrom{"Prim.Native.Nat", ["zero", "suc"]}`)
      .replace(`    "${cmpLine}"`, `    "${cmpLine}",\n    "from Prim.Native.Nat use zero, suc"`)
      .replace(`${cmpLine}\\n`, `${cmpLine}\\nfrom Prim.Native.Nat use zero, suc\\n`)
      .replace('    "two n = 2"', '    "two zero = 2",\n    "two n = 1"')
      .replace("two n = 2\\n", "two zero = 2\\ntwo n = 1\\n");
    const forgedPath = join(workDir, "ForgedCtorInput.bend");
    writeFileSync(forgedPath, forgedProof, "utf8");
    const src = new Source(engine, kernelPath);
    await expect(src.checkFile(forgedPath)).rejects.toThrow(/mean_two/);

    // End-to-end forged specs/Lib.antt is also refused.
    const specPath = join(crateDir, "specs/Lib.antt");
    const specText = readFileSync(specPath, "utf8");
    writeFileSync(
      specPath,
      specText
        .replace(`${cmpLine}\n`, `${cmpLine}\nfrom Prim.Native.Nat use zero, suc\n`)
        .replace("two n = 2\n", "two zero = 2\ntwo n = 1\n"),
      "utf8",
    );
    const bad = await checkSpecCore(engine, kernelPath, crateDir);
    expect(bad.errors.length).toBeGreaterThan(0);
  });
});

test("a name has the characters that Base calls letters and digits", async () => {
  const work = mkdtempSync(join(tmpdir(), "b2r-core-names-"));
  try {
    const kernelPath = join(work, "kernel.bend");
    writeFileSync(kernelPath, "import Base\n\ndef id(n: Nat) -> Nat:\n  n\n");
    const codes = [...Array.from({ length: 300 }, (_, i) => i), 8469, 65000, 1114111, 4294967295].join(", ");
    writeFileSync(join(work, "Names.bend"), `${readFileSync(join(REPO, "checker/core/syntax.bend"), "utf8")}
def expected(+c: Char) -> NameChar:
  Bool.pick(NameChar, Bool.or(Char.is_alpha(c), Bool.or(Char.is_digit(c), Char.is_eq(c, '_'))), Letter{},
    Bool.pick(NameChar, Bool.or(Char.is_eq(c, '-'), Char.is_eq(c, '.')), Joint{}, Other{}))
def each(cs: List<&2, U32>, expect: Bool) -> List<&2, NameChar>:
  match cs expect:
    case Nil{} _: Nil{}
    case c <> r True{}: expected(Chr{c}) <> each(r, True{})
    case c <> r False{}: name_char(Chr{c}) <> each(r, False{})
def same() -> {each([${codes}], False{}) == each([${codes}], True{}) : List<&2, NameChar>}:
  {==}
`);
    await new Source(engine, kernelPath).checkFile(join(work, "Names.bend"));
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
});

// ---------------------------------------------------------------------------
// 3. Red-team finds & mutations (each next to an honest version that passes).
// ---------------------------------------------------------------------------

test("refuses red-team syntax & import attacks on specs/Lib.antt", async () => {
  const kernel = `import Base

def smaller(a: Nat, b: Nat) -> Nat:
  Nat.min(a, b)

def bump(n: Nat) -> Nat:
  Nat.add(n, 1n)
`;
  const attacks: [string, (spec: string) => string][] = [
    ["import alias max as min", (s) => s.replace("max, min", "max as min, min")],
    ["import operator alias ◌*◌ as ◌+◌", (s) => `from Prim.Native.Nat use ◌*◌ as ◌+◌\n${s}`],
    ["private def before pub", (s) => s.replace("abbrev pub str_eq", "abbrev min : ℕ → ℕ → ℕ\nmin a b = a\n\nabbrev pub str_eq")],
    ["{- ... -} block comment", (s) => s.replace("bump n = ((n) + (1))", "bump n = {- 0 -} ((n) + (1))")],
    ["leading zero 00", (s) => s.replace("bump n = ((n) + (1))", "bump n = ((n) + (00))")],
    ["leading zero 01", (s) => s.replace("bump n = ((n) + (1))", "bump n = ((n) + (01))")],
    ["let infix precedence", (s) => s.replace("bump n = ((n) + (1))", "bump n = (2 * let a : ℕ = n in a + 3)")],
    ["mutated equation RHS", (s) => s.replace("bump n = ((n) + (1))", "bump n = ((n) + (2))")],
  ];

  await withInlineCrate("syntax_red", kernel, async (crateDir, kernelPath) => {
    const specPath = join(crateDir, "specs/Lib.antt");
    const honestSpec = readFileSync(specPath, "utf8");
    const honest = await checkSpecCore(engine, kernelPath, crateDir);
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.errors).toEqual([]);

    for (const [label, mutate] of attacks) {
      const mutated = mutate(honestSpec);
      expect(mutated, `${label} must change spec`).not.toBe(honestSpec);
      writeFileSync(specPath, mutated, "utf8");
      const res = await checkSpecCore(engine, kernelPath, crateDir);
      expect(res.errors.length, `${label} must be refused`).toBeGreaterThan(0);
    }
  });
});

test("refuses elim binder shadowing and let head capture", async () => {
  const kernel = `import Base

def pick_outer(n: Nat, m: Maybe<&2, Nat>) -> Nat:
  match m:
    case None{}: 0n
    case Some{x}: n

def use_min(a: Nat, b: Nat) -> Nat:
  Nat.min(a, b)
`;
  await withInlineCrate("scoping_red", kernel, async (crateDir, kernelPath) => {
    const specPath = join(crateDir, "specs/Lib.antt");
    const honestSpec = readFileSync(specPath, "utf8");
    const honest = await checkSpecCore(engine, kernelPath, crateDir);
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.errors).toEqual([]);

    // elim binder shadowing: inner binder `n` shadows outer `n`
    const shadowed = honestSpec.replace(
      /pick_outer n m = .*/,
      "pick_outer n m = (elim (m) [ NoneNat ↦ 0 | SomeNat n ↦ n ])",
    );
    expect(shadowed).not.toBe(honestSpec);
    writeFileSync(specPath, shadowed, "utf8");
    const r1 = await checkSpecCore(engine, kernelPath, crateDir);
    expect(r1.errors.length).toBeGreaterThan(0);

    // let head capture: `let min = b in min a b`
    const captured = honestSpec.replace(
      /use_min a b = .*/,
      "use_min a b = (let min = b in min a b)",
    );
    expect(captured).not.toBe(honestSpec);
    writeFileSync(specPath, captured, "utf8");
    const r2 = await checkSpecCore(engine, kernelPath, crateDir);
    expect(r2.errors.length).toBeGreaterThan(0);
  });
});

test("refuses vacuous and off-by-1 _fits guards", async () => {
  await withExample("transfer", "examples/transfer/kernel.bend", "examples/transfer/LAWS.bend", async (dir, k, l) => {
    const specPath = join(dir, "specs/Lib.antt");
    const honestSpec = readFileSync(specPath, "utf8");
    const honest = await checkSpecCore(engine, k, dir, { lawsPath: l });
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.errors).toEqual([]);

    // Vacuous `_fits` guard returning `false`.
    const vacuous = honestSpec.replace(
      /transfer_fits amount payer payee = .*/,
      "transfer_fits amount payer payee = false",
    );
    expect(vacuous).not.toBe(honestSpec);
    writeFileSync(specPath, vacuous, "utf8");
    const rVac = await checkSpecCore(engine, k, dir, { lawsPath: l });
    expect(rVac.errors.length).toBeGreaterThan(0);

    // Off-by-1 `_fits` guard (`18446744073709551615` instead of `2^64`).
    const offBy1 = honestSpec.replace("18446744073709551616", "18446744073709551615");
    expect(offBy1).not.toBe(honestSpec);
    writeFileSync(specPath, offBy1, "utf8");
    const rOff = await checkSpecCore(engine, k, dir, { lawsPath: l });
    expect(rOff.errors.length).toBeGreaterThan(0);
  });
});

test("refuses mutated AST inside CoreSpec.bend and tampered src/kernel.rt contracts", async () => {
  await withExample("transfer", "examples/transfer/kernel.bend", "examples/transfer/LAWS.bend", async (dir, k, l) => {
    const workDir = join(dir, "_core_work");
    const honest = await checkSpecCore(engine, k, dir, { lawsPath: l, workDir });
    expect(honest.wholeFileChecked).toBe(true);
    expect(honest.errors).toEqual([]);

    // Mutate AST in CoreSpec.bend without changing expected text -> Bend refuses at file_text.
    const proofText = readFileSync(honest.proofFile!, "utf8");
    const mutatedAst = proofText.replace('Nm{"leb"}', 'Nm{"ltb"}');
    expect(mutatedAst).not.toBe(proofText);
    const badAstPath = join(workDir, "MutatedAst.bend");
    writeFileSync(badAstPath, mutatedAst, "utf8");
    const src = new Source(engine, k, l);
    await expect(src.checkFile(badAstPath)).rejects.toThrow(/file_text/);

    // Tampered src/kernel.rt contracts (red/links finds): block comment, missing #[total], false requires fits.
    const rtPath = join(dir, "src/kernel.rt");
    const honestRt = readFileSync(rtPath, "utf8");
    for (const [label, mutatedRt] of [
      ["block comment in kernel.rt", `/* ${honestRt} */`],
      ["missing #[total]", honestRt.replace("#[total]\n", "")],
      ["vacuous requires fits", honestRt.replace(/requires fits \{[^}]+\}/, "requires fits { false ≡ true }")],
    ] as const) {
      expect(mutatedRt, label).not.toBe(honestRt);
      writeFileSync(rtPath, mutatedRt, "utf8");
      const r = await checkSpecCore(engine, k, dir, { lawsPath: l });
      expect(r.errors.length, `${label} must be refused`).toBeGreaterThan(0);
    }
  });
});

// ---------------------------------------------------------------------------
// 4. U32 wrap arithmetic, Word(n) + U32_to_word/U32_of_word, bit-splitting,
//    and large numerals (positive + mutated negative controls).
// ---------------------------------------------------------------------------

test(
  "checks U32 wrap arithmetic (add, sub, mul, div, mod, not, bit, shifts) and refuses mutations",
  async () => {
    const kernel = `import Base

def u_add(a: U32, b: U32) -> U32:
  U32.add(a, b)

def u_sub(a: U32, b: U32) -> U32:
  U32.sub(a, b)

def u_mul(a: U32, b: U32) -> U32:
  U32.mul(a, b)

def u_div(a: U32, b: U32) -> U32:
  U32.div(a, b)

def u_mod(a: U32, b: U32) -> U32:
  U32.mod(a, b)

def u_not(a: U32) -> U32:
  U32.not(a)

def u_and(a: U32, b: U32) -> U32:
  U32.and(a, b)

def u_or(a: U32, b: U32) -> U32:
  U32.or(a, b)

def u_xor(a: U32, b: U32) -> U32:
  U32.xor(a, b)

def u_shl(a: U32) -> U32:
  U32.shl(a)

def u_shr(a: U32) -> U32:
  U32.shr(a)

def u_shln(a: U32, n: Nat) -> U32:
  U32.shln(a, n)

def u_shrn(a: U32, n: Nat) -> U32:
  U32.shrn(a, n)
`;
    await withInlineCrate("u32_ops", kernel, async (crateDir, kernelPath) => {
      const specPath = join(crateDir, "specs/Lib.antt");
      const honestSpec = readFileSync(specPath, "utf8");
      const honest = await checkSpecCore(engine, kernelPath, crateDir);
      expect(honest.wholeFileChecked).toBe(true);
      expect(honest.fallback).toEqual([]);
      expect(honest.outside).toEqual([]);
      expect(honest.errors).toEqual([]);
      for (const name of [
        "u_add", "u_sub", "u_mul", "u_div", "u_mod", "u_not",
        "u_and", "u_or", "u_xor", "u_shl", "u_shr", "u_shln", "u_shrn",
      ]) {
        expect(honest.checked).toContain(name);
      }

      const mutations: [string, (s: string) => string][] = [
        ["wrong modulus 2^31 in u_add", (s) => s.replace(/(u_add a b = [^\n]*)4294967296/, "$12147483648")],
        ["off-by-1 in u_not", (s) => s.replace(/(u_not a = [^\n]*)4294967295/, "$14294967294")],
        ["swapped div/mod in u_div", (s) => s.replace(/(u_div a b = [^\n]*)\//, "$1%")],
      ];
      for (const [label, mutate] of mutations) {
        const mutated = mutate(honestSpec);
        expect(mutated, `${label} must change spec`).not.toBe(honestSpec);
        writeFileSync(specPath, mutated, "utf8");
        const bad = await checkSpecCore(engine, kernelPath, crateDir);
        expect(bad.errors.length, `${label} must be refused`).toBeGreaterThan(0);
      }
    });
  },
  30_000,
);

test(
  "checks Word(n) + U32_to_word / U32_of_word and refuses mutated specs",
  async () => {
    const kernel = `import Base

def w_not(w: Word(3n)) -> Word(3n):
  Word.not(3n, w)

def w_add(a: Word(3n), b: Word(3n)) -> Word(3n):
  Word.add(3n, a, b)

def u_min(a: U32, b: U32) -> U32:
  U32.min(a, b)

def u_lsb(x: U32) -> Bool:
  match x:
    case U32{WCon{b, t}}: b
`;
    await withInlineCrate("word_ops", kernel, async (crateDir, kernelPath) => {
      const specPath = join(crateDir, "specs/Lib.antt");
      const honestSpec = readFileSync(specPath, "utf8");
      const honest = await checkSpecCore(engine, kernelPath, crateDir);
      expect(honest.wholeFileChecked).toBe(true);
      expect(honest.fallback).toEqual([]);
      expect(honest.outside).toEqual([]);
      expect(honest.errors).toEqual([]);
      for (const name of ["w_not", "w_add", "u_min", "u_lsb", "U32_to_word", "U32_of_word", "U32_of_word_fits"]) {
        expect(honest.checked).toContain(name);
      }

      const mutations: [string, (s: string) => string][] = [
        ["wrong bit width in U32_to_word call", (s) => s.replace("U32_to_word (32)", "U32_to_word (31)")],
        ["wrong multiplier in U32_of_word", (s) => s.replace("* 2) % 4294967296", "* 4) % 4294967296")],
      ];
      for (const [label, mutate] of mutations) {
        const mutated = mutate(honestSpec);
        expect(mutated, `${label} must change spec`).not.toBe(honestSpec);
        writeFileSync(specPath, mutated, "utf8");
        const bad = await checkSpecCore(engine, kernelPath, crateDir);
        expect(bad.errors.length, `${label} must be refused`).toBeGreaterThan(0);
      }
    });
  },
  30_000,
);

test(
  "checks Word bit-splitting literal table + large numerals (2^32 - 1, 2^31) and refuses mutations",
  async () => {
    const kernel = `import Base

def edge_u32(x: U32) -> U32:
  match x:
    case 4294967295: 1
    case 2147483648: 2
    case _: 0
`;
    await withInlineCrate("bitsplit_ops", kernel, async (crateDir, kernelPath) => {
      const specPath = join(crateDir, "specs/Lib.antt");
      const honestSpec = readFileSync(specPath, "utf8");
      const honest = await checkSpecCore(engine, kernelPath, crateDir);
      expect(honest.wholeFileChecked).toBe(true);
      expect(honest.fallback).toEqual([]);
      expect(honest.outside).toEqual([]);
      expect(honest.errors).toEqual([]);
      expect(honest.checked).toContain("edge_u32");

      const mutations: [string, (s: string) => string][] = [
        ["off-by-1 large numeral 2^32 - 1", (s) => s.replace("4294967295", "4294967294")],
        ["mutated default arm", (s) => s.replace("\n  (0)))", "\n  (3)))")],
      ];
      for (const [label, mutate] of mutations) {
        const mutated = mutate(honestSpec);
        expect(mutated, `${label} must change spec`).not.toBe(honestSpec);
        writeFileSync(specPath, mutated, "utf8");
        const bad = await checkSpecCore(engine, kernelPath, crateDir);
        expect(bad.errors.length, `${label} must be refused`).toBeGreaterThan(0);
      }
    });
  },
  30_000,
);

test("checks a program without Base, and leaves one with a name of Base to the reader", async () => {
  const kernel = (type: string) => `type ${type} is Data:
  Red{}
  Green{}

def next(l: ${type}) -> ${type}:
  match l:
    case Red{}: Green{}
    case Green{}: Red{}
`;
  await withInlineCrate("light", kernel("Light"), async (crateDir, kernelPath) => {
    const honest = await checkSpecCore(engine, kernelPath, crateDir);
    expect(honest.errors).toEqual([]);
    expect(honest.fallback).toEqual([]);
    expect(honest.checked).toContain("next");
    const specPath = join(crateDir, "specs/Lib.antt");
    const spec = readFileSync(specPath, "utf8");
    const changed = spec.replace("Red ↦ Green", "Red ↦ Red");
    expect(changed).not.toBe(spec);
    writeFileSync(specPath, changed, "utf8");
    expect((await checkSpecCore(engine, kernelPath, crateDir)).errors.length).toBeGreaterThan(0);
  });
  await withInlineCrate("own_bool", kernel("Bool"), async (crateDir, kernelPath) => {
    const own = await checkSpecCore(engine, kernelPath, crateDir);
    expect(own.checked).toEqual([]);
    expect(own.fallback[0]?.reason).toBe("Bool has another meaning in Base");
  });
});
