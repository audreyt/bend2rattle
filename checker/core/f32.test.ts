// not Bend: b2r's Bun harness translates a fixture and mutates the target before Bend checks it.
import { expect, test } from "bun:test";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkSpecCore } from "./spec.ts";

const REPO = resolve(import.meta.dir, "../..");
const engine = await compiler();

async function withCrate(kernelCode: string, fn: (at: { kernel: string; crate: string; work: string; spec: string }) => Promise<void>) {
  const root = mkdtempSync(join(tmpdir(), "b2r-core-f32-"));
  try {
    const at = { kernel: join(root, "floats.bend"), crate: join(root, "crate"), work: join(root, "work"), spec: join(root, "crate/specs/Lib.antt") };
    mkdirSync(at.work);
    writeFileSync(at.kernel, `import Base\n\n${kernelCode}`);
    const made = Bun.spawnSync([process.execPath, join(REPO, "src/cli.ts"), "--structural", "--compiler-lock", join(REPO, "bend-compiler.lock.json"),
      "--crate-name", "floats", "--kernel", at.kernel, "--out", at.crate], { cwd: REPO, env: process.env, stdin: "ignore", stderr: "pipe" });
    if (made.exitCode) throw new Error(made.stderr.toString());
    await fn(at);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}

const one = ["neg", "abs", "sqrt", "floor", "ceil", "trunc", "exp", "log", "log2", "log10", "sin", "cos", "tan", "asin", "acos", "atan", "sinh", "cosh", "tanh"];
const two = ["add", "sub", "mul", "div", "mod", "atan2", "pow"];
const comparisons = ["is_eq", "is_ne", "is_lt", "is_le", "is_gt", "is_ge"];
const def = (name: string, inputs: string, output: string, body: string) => `def ${name}(${inputs}) -> ${output}:\n  ${body}\n\n`;
const every = [
  ...one.map((op) => def(`f_${op}`, "a: F32", "F32", `F32.${op}(a)`)),
  ...two.map((op) => def(`f_${op}`, "a: F32, b: F32", "F32", `F32.${op}(a, b)`)),
  ...comparisons.map((op) => def(`f_${op}`, "a: F32, b: F32", "Bool", `F32.${op}(a, b)`)),
  def("f_literal", "", "F32", "1.5"),
  def("f_to_u32", "a: F32", "U32", "F32.to_u32(a)"),
  def("f_of_u32", "a: U32", "F32", "U32.to_f32(a)"),
  def("f_of_sum", "a: U32, b: U32", "F32", "U32.to_f32(U32.add(a, b))"),
  def("f_of_nat", "a: Nat", "F32", "F32.from_nat(a)"),
  def("f_both", "+a: F32, b: F32, c: F32", "Bool", "Bool.and(F32.is_lt(a, b), F32.is_gt(a, c))"),
].join("");

const isNaN = "(b2r_float.is_nan (a))";
const wide = "(b2r_convert.rounded b2r_float.binary64 (a))";
const changes: [string, (s: string) => string][] = [
  ["add for sub", (s) => s.replace("b2r_arith.sub", "b2r_arith.add")],
  ["sin for cos", (s) => s.replace("trig_model.cos", "trig_model.sin")],
  ["swapped sub", (s) => s.replace("b2r_arith.sub b2r_float.binary32 (a) (b)", "b2r_arith.sub b2r_float.binary32 (b) (a)")],
  ["swapped div", (s) => s.replace("b2r_arith.div b2r_float.binary32 (a) (b)", "b2r_arith.div b2r_float.binary32 (b) (a)")],
  ["swapped lt", (s) => s.replace("f_is_lt a b = (b2r_compare.lt (a) (b))", "f_is_lt a b = (b2r_compare.lt (b) (a))")],
  ["swapped gt", (s) => s.replace("f_is_gt a b = (b2r_compare.lt (b) (a))", "f_is_gt a b = (b2r_compare.lt (a) (b))")],
  ["swapped atan2", (s) => s.replace(/(f_atan2 a b = .*)/, (line) => line.replace(/\((a|b)\)/g, (_, v) => (v === "a" ? "(b)" : "(a)")))],
  ["le for lt", (s) => s.replace("f_is_lt a b = (b2r_compare.lt", "f_is_lt a b = (b2r_compare.le")],
  ["changed literal bits", (s) => s.replace("1069547520", "1069547521")],
  ["a NaN with other bits as a literal", (s) => s.replace("1069547520", "2143289345")],
  ["the one NaN as a literal", (s) => s.replace("1069547520", "2143289344")],
  ["a literal above 32 bits", (s) => s.replace("1069547520", "5364514816")],
  ["dropped NaN guard", (s) => s.replace(new RegExp(`f_exp a = \\(cond ${isNaN.replace(/[().]/g, "\\$&")} \\(a\\) (.*)\\)\n`), "f_exp a = $1\n")],
  ["NaN guard on another branch", (s) => s.replace(`f_exp a = (cond ${isNaN}`, `f_exp a = (cond (not ${isNaN})`)],
  ["rounded to 64 bits", (s) => s.replace("b2r_convert.rounded b2r_float.binary32 (b2r_core.exp_model.exp64", "b2r_convert.rounded b2r_float.binary64 (b2r_core.exp_model.exp64")],
  ["computed with 32 bits", (s) => s.replace(`exp_model.exp64 ${wide}`, `exp_model.exp64 ${wide.replace("64", "32")}`)],
  ["another rounding direction", (s) => s.replace("toward_negative", "toward_positive")],
  ["another range of to_u32", (s) => s.replace("1333788672", "1325400064")],
  ["a sum that does not wrap", (s) => s.replace(/(f_of_sum a b = .*b2r_integer\.pos \().*(\)\)\)\n)/, "$1((a) + (b))$2")],
  ["swapped import alias", (s) => s.replace("RattleIeee.Arithmetic as b2r_arith", "RattleIeee.Bits as b2r_arith")],
  ["renamed import", (s) => s.replace("use RattleIeee.Compare as b2r_compare", "use RattleIeee.Compare as b2r_order")],
  ["missing import", (s) => s.replace("use RattleIeee.Compare as b2r_compare\n", "")],
  ["an input with the name of the condition", (s) => s.replace(/f_exp a = .*/, (line) => line.replace("f_exp a", "f_exp cond").replaceAll("(a)", "(cond)"))],
  ["an input with the name of an operation", (s) => s.replace(/f_neg a = .*/, "f_neg b2r_float.neg = (b2r_float.canonicalize (b2r_float.neg (b2r_float.neg)))")],
  ["a let with the name of an operation", (s) => s.replace("f_abs a = ", "f_abs a = let b2r_float.with_sign = 1 in ")],
];

test("checks every operation of the F32 table, and refuses each changed specification", async () => {
  await withCrate(every, async ({ kernel, crate, work, spec }) => {
    const honest = readFileSync(spec, "utf8");
    const good = await checkSpecCore(engine, kernel, crate, { workDir: work });
    expect(good.errors).toEqual([]);
    expect(good.fallback).toEqual([]);
    expect(good.outside).toEqual([]);
    expect(good.checked.filter((name) => name.startsWith("f_"))).toHaveLength(one.length + two.length + comparisons.length + 6);

    for (const [label, change] of changes) {
      const changed = change(honest);
      expect(changed, `${label} must change the specification`).not.toBe(honest);
      writeFileSync(spec, changed);
      const core = await checkSpecCore(engine, kernel, crate);
      expect(core.errors.length + core.fallback.length, `${label} must not pass the core`).toBeGreaterThan(0);
      const all = await roundtrip(engine, kernel, crate);
      expect(all.unread.length, `${label} must not pass`).toBeGreaterThan(0);
    }
  });
}, 180_000);

test("Bend refuses forged proof files about F32", async () => {
  await withCrate(every, async ({ kernel, crate, work }) => {
    const good = await checkSpecCore(engine, kernel, crate, { workDir: work });
    const proof = readFileSync(good.proofFile!, "utf8");
    const row = (op: string, x = "a", y = "b") => `Ap{Ap{Nm{"${op}"}, Nm{"${x}"}}, Nm{"${y}"}}`;
    const forgeries: [string, (s: string) => string, RegExp][] = [
      ["another row than the file has", (s) => s.replace(row("#add"), row("#sub")), /file_text/],
      ["the file and the row changed together", (s) => s.replace(row("#sub"), row("#add")).replaceAll("f_sub a b = (b2r_arith.sub", "f_sub a b = (b2r_arith.add"), /mean_f_sub/],
      ["a swap in the file and the row", (s) => s.replace(row("#div"), row("#div", "b", "a")).replaceAll("div b2r_float.binary32 (a) (b)", "div b2r_float.binary32 (b) (a)"), /mean_f_div/],
      ["a NaN with other bits everywhere", (s) => s.replaceAll("1069547520", "2143289345"), /mean_f_literal/],
      ["the name of a row as a name of the file", (s) => s.replace(/Eq\{Ap\{Nm\{"f_neg"\}, Nm\{"a"\}\}, .*?\}\}\]/, 'Eq{Ap{Nm{"f_neg"}, Nm{"a"}}, Ap{Pa{Nm{"#neg"}}, Nm{"a"}}}]')
        .replaceAll(/f_neg a = \(b2r_float\.canonicalize \(b2r_float\.neg \(a\)\)\)/g, "f_neg a = (#neg) a"), /file_reads_ok/],
      ["a let that shadows false around F32.abs", (s) => s
        .replace(/Eq\{Ap\{Nm\{"f_abs"\}, Nm\{"a"\}\}, (Ap\{Nm\{"#abs"\}, Nm\{"a"\}\})\}/, 'Eq{Ap{Nm{"f_abs"}, Nm{"a"}}, Pa{Le{"false", None{}, Nm{"true"}, $1}}}')
        .replaceAll("f_abs a = (b2r_float.with_sign false (a))", "f_abs a = (let false = true in (b2r_float.with_sign false (a)))"), /file_f32_names_ok/],
      ["omitted definition in ranges_f32_ok", (s) => s.replace(/ranges_f32_ok\(spec\(\), \[[^\]]*\]\)/, "ranges_f32_ok(spec(), [])"), /file_ranges_ok/],
    ];
    for (const [label, forge, where] of forgeries) {
      const forged = forge(proof);
      expect(forged, `${label} must change the proof file`).not.toBe(proof);
      const path = join(work, "Forged.bend");
      writeFileSync(path, forged);
      await expect(new Source(engine, kernel).checkFile(path), label).rejects.toThrow(where);
    }
  });
}, 60_000);

test("the wide step proves the extracted product for every pair and the rotation for every input", async () => {
  await withCrate(`def halve(n: Nat, a: F32, b: F32, c: F32, d: F32, e: F32, f: F32, g: F32, h: F32) -> F32:
  match n:
    case 0n: a
    case 1n+p:
      halve(p, F32.mul(b, 0.5), F32.mul(c, 0.5), F32.mul(d, 0.5), F32.mul(e, 0.5),
        F32.mul(f, 0.5), F32.mul(g, 0.5), F32.mul(h, 0.5), F32.mul(a, 0.5))
def probe(x: F32) -> F32:
  halve(8n, x, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0)
`, async ({ kernel, crate, work, spec }) => {
    const honest = readFileSync(spec, "utf8");
    const core = await checkSpecCore(engine, kernel, crate, { workDir: work });
    expect(core.errors).toEqual([]);
    expect(core.outside).toEqual([]);
    expect(core.fallback).toEqual([]);
    expect(core.wholeFileChecked).toBe(true);
    expect(core.checked).toContain("halve_F32_mul");
    const all = await roundtrip(engine, kernel, crate);
    expect(all.unread).toEqual([]);
    expect(all.outside).toEqual([]);
    expect(all.checkedBy).toEqual({ halve: "core", probe: "core" });
    expect(all.confirmed).toBe(all.equations);

    // Change both the tree and its printed text. Even with the caller table
    // unchanged, run(d_helper(), [y, x]) must equal F32.mul(x, y), not division.
    if (!core.proofFile) throw new Error("missing checked product proof");
    const proof = readFileSync(core.proofFile, "utf8");
    const divided = proof.replace('Ap{Nm{"#mul"},', 'Ap{Nm{"#div"},');
    expect(divided).not.toBe(proof);
    // Every actual call supplies 0.5. A dispatch entry that ignores the
    // second operand would satisfy those calls, but not the two-input law.
    const specialized = proof.replace(": Ok{F32T{}, F32.mul(a0, a1)}", ": Ok{F32T{}, F32.mul(a0, 0.5)}");
    for (const [forged, reason] of [
      [divided.replaceAll("b2r_arith.mul b2r_float.binary32", "b2r_arith.div b2r_float.binary32"), /mean_halve_F32_mul/],
      [specialized, /dispatch_halve_F32_mul/],
    ] as const) {
      expect(forged).not.toBe(proof);
      const path = join(work, "WrongProduct.bend");
      writeFileSync(path, forged);
      await expect(new Source(engine, kernel).checkFile(path)).rejects.toThrow(reason);
    }

    for (const changed of [
      honest.replace("b2r_arith.mul", "b2r_arith.div"),
      honest.replaceAll("1056964608", "1048576000"), // correct helper, but 0.25 instead of 0.5
    ]) {
      expect(changed).not.toBe(honest);
      writeFileSync(spec, changed);
      const bad = await checkSpecCore(engine, kernel, crate);
      expect(bad.errors.length + bad.fallback.length).toBeGreaterThan(0);
      expect((await roundtrip(engine, kernel, crate)).unread.length).toBeGreaterThan(0);
    }
  });
}, 30_000);

const square = def("probe", "x0: F32", "F32", "F32.square(x0)");

test("F32.square proves self-multiplication and its caller in core", async () => {
  await withCrate(square, async ({ kernel, crate }) => {
    const report = await roundtrip(engine, kernel, crate);
    expect(report.unread).toEqual([]);
    expect(report.outside).toEqual([]);
    expect(report.checkedBy).toEqual({ F32_square: "core", probe: "core" });
    expect(report.equations).toBe(2);
    expect(report.confirmed).toBe(2);
  });
});

test("F32.square rejects doubling instead of squaring", async () => {
  await withCrate(square, async ({ kernel, crate, spec }) => {
    const original = readFileSync(spec, "utf8");
    const changed = original.replace("b2r_arith.mul b2r_float.binary32", "b2r_arith.add b2r_float.binary32");
    expect(changed).not.toBe(original);
    writeFileSync(spec, changed);
    const report = await roundtrip(engine, kernel, crate);
    expect(report.unread).toContainEqual({ name: "F32_square", reason: expect.stringMatching(/Bend rejected back_F32_square_1:/) });
    expect(report.confirmed).toBe(0);
  });
});

test("leaves a float taken apart into its bits to the reader", async () => {
  await withCrate(def("least", "a: F32, b: F32", "F32", "F32.min(a, b)"), async ({ kernel, crate }) => {
    const core = await checkSpecCore(engine, kernel, crate);
    expect(core.errors).toEqual([]);
    expect(core.fallback[0]?.reason).toBe("F32 taken apart into its bits");
    const all = await roundtrip(engine, kernel, crate);
    expect(all.unread).toEqual([]);
    expect(all.checkedBy).toEqual({ F32_min: "reader", least: "reader" });
  });
});

test("F32.round preserves the half tie through the float re-wrap", async () => {
  await withCrate(def("probe", "x0: F32", "F32", "F32.round(x0)"), async ({ kernel, crate, spec }) => {
    const honest = readFileSync(spec, "utf8");
    const good = await roundtrip(engine, kernel, crate);
    expect(good.unread).toEqual([]);
    expect(good.outside).toEqual([]);
    expect([good.functions, good.equations, good.confirmed, good.laws ?? 0]).toEqual([3, 4, 4, 0]);
    expect(good.checkedBy).toEqual({ F32_round_zero: "core", F32_round: "reader", probe: "reader" });
    const reason = "F32 taken apart into its bits";
    expect(Object.fromEntries((good.fallback ?? []).map(p => [p.name, p.reason]))).toEqual({ F32_round: reason, probe: reason });

    // is_ge reverses its operands: 0.5 <= fraction. With <, +0.5 rounds to zero instead of one.
    const strict = honest.replace("b2r_compare.le", "b2r_compare.lt");
    expect(strict).not.toBe(honest);
    writeFileSync(spec, strict);
    const bad = await roundtrip(engine, kernel, crate);
    expect(bad.outside).toEqual([]);
    const rejected = bad.unread.find(p => p.name === "back_F32_round_1");
    expect(rejected?.reason).toMatch(/^Bend rejected back_F32_round_1:/);
  });
}, 30_000);

test("reports outside for F32.bits and refuses false NaN-canonical laws", async () => {
  // Finding 02: F32.bits in kernel + false Bool law over all F32.
  const root = mkdtempSync(join(tmpdir(), "b2r-f32-bits-02-"));
  try {
    const kernel = join(root, "kernel.bend");
    const laws = join(root, "LAWS.bend");
    const crate = join(root, "crate");
    writeFileSync(kernel, "import Base\n\ndef check(+x: F32) -> Bool:\n  Bool.or(F32.is_eq(x, x), U32.is_eq(F32.bits(x), 2143289344))\n");
    writeFileSync(laws, "import Base\nimport ./kernel.bend as K\n\nlaw all_nans_canonical:\n  for +x: F32\n  {K.check(x) == True{} : Bool}\n");
    const made = Bun.spawnSync(["bun", join(REPO, "src/cli.ts"), "--structural", "--compiler-lock", join(REPO, "bend-compiler.lock.json"),
      "--crate-name", "nan_law", "--kernel", kernel, "--laws", laws, "--laws-module", "--allow-unproved-laws", "--out", crate], { cwd: REPO, stderr: "pipe" });
    if (made.exitCode) throw new Error(made.stderr.toString());

    const core = await checkSpecCore(engine, kernel, crate);
    expect(core.checked).not.toContain("b2r_f32_bits");
    expect(core.checked).not.toContain("check");

    const all = await roundtrip(engine, kernel, crate, { laws, proved: false });
    expect(all.unread).toEqual([]);
    expect(all.laws).toBe(0);
    expect(all.outside.map((p) => p.name)).toContain("back_check_1");
    expect(all.outside.map((p) => p.name)).toContain("law all_nans_canonical");

    // Mutating 2143289344 in b2r_f32_bits must still be rejected as unread (changed primitive model).
    const specPath = join(crate, "specs/Lib.antt");
    writeFileSync(specPath, readFileSync(specPath, "utf8").replace("2143289344 (b2r_bits.to_bits", "2143289345 (b2r_bits.to_bits"));
    const mutated = await roundtrip(engine, kernel, crate, { laws, proved: false });
    expect(mutated.unread.length).toBeGreaterThan(0);

    // Relative: F32.bits called directly in LAWS.bend on a kernel that never calls F32.bits.
    const kernel2 = join(root, "kernel2.bend");
    const laws2 = join(root, "LAWS2.bend");
    const crate2 = join(root, "crate2");
    writeFileSync(kernel2, "import Base\n\ndef keep(x: F32) -> F32:\n  x\n");
    writeFileSync(laws2, "import Base\nimport ./kernel2.bend as K\n\nlaw direct_bits:\n  for +x: F32\n  {Bool.or(F32.is_eq(K.keep(x), K.keep(x)), U32.is_eq(F32.bits(K.keep(x)), 2143289344)) == True{} : Bool}\n");
    const made2 = Bun.spawnSync(["bun", join(REPO, "src/cli.ts"), "--structural", "--compiler-lock", join(REPO, "bend-compiler.lock.json"),
      "--crate-name", "nan_law_direct", "--kernel", kernel2, "--laws", laws2, "--laws-module", "--allow-unproved-laws", "--out", crate2], { cwd: REPO, stderr: "pipe" });
    if (made2.exitCode) throw new Error(made2.stderr.toString());
    // Import b2r_f32_bits in src/laws.rt so contracts.ts parses it and exercises the law checker directly.
    const lawsRt2 = join(crate2, "src/laws.rt");
    writeFileSync(lawsRt2, readFileSync(lawsRt2, "utf8").replace("specs use\n        keep", "specs use\n        keep, b2r_f32_bits"));
    const all2 = await roundtrip(engine, kernel2, crate2, { laws: laws2, proved: false });
    expect(all2.unread).toEqual([]);
    expect(all2.laws).toBe(0);
    expect(all2.outside.map((p) => p.name)).toContain("law direct_bits");
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}, 60_000);
