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
    const made = Bun.spawnSync(["bun", join(REPO, "src/cli.ts"), "--structural", "--compiler-lock", join(REPO, "bend-compiler.lock.json"),
      "--crate-name", "floats", "--kernel", at.kernel, "--out", at.crate], { cwd: REPO, stderr: "pipe" });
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
  def("f_bits", "a: F32", "U32", "F32.bits(a)"),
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
  ["other bits of a NaN", (s) => s.replace("2143289344 (b2r_bits.to_bits", "2143289345 (b2r_bits.to_bits")],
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
    expect(good.checked).toContain("b2r_f32_bits");
    expect(good.checked.filter((name) => name.startsWith("f_"))).toHaveLength(one.length + two.length + comparisons.length + 7);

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
