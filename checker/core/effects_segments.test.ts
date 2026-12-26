import { expect, onTestFinished, test } from "bun:test";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkEffectsCore } from "./effects_core.ts";
import { parseExprTree, renderTree } from "./spec_common.ts";

const engine = await compiler();

const lists = (a: readonly number[], b: readonly number[]) => `def alpha() -> List<&2, Nat>:
  [${a.join("n, ")}n]

def beta() -> List<&2, Nat>:
  [${b.join("n, ")}n]

def relay() -> List<&2, Nat>:
  alpha()
`;
const large = lists(Array(224).fill(1), Array(224).fill(2));
// Four tails per list: 2 * (9 * (90 + 66 + 42 + 18) + 4 * 5) + 24 * 3 = 4000.
const atBudget = lists([...Array(24).fill(1000), ...Array(66).fill(1)], Array(90).fill(2));

function fixture(body = large) {
  const root = mkdtempSync(join(tmpdir(), "effects-pool-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const kernel = join(root, "kernel.bend");
  const dir = join(root, "crate");
  writeFileSync(kernel, `import Base

${body}

def keep(b: Bool) -> Bool:
  b
`);
  const emit = (...flags: string[]) => Bun.spawnSync([
    process.execPath, join(import.meta.dir, "../../src/cli.ts"), "--structural", "--kernel", kernel,
    "--crate-name", "pool", "--out", dir, ...flags,
  ], { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
  return { kernel, dir, emit };
}

function translated(body = large) {
  const { kernel, dir, emit } = fixture(body);
  const made = emit();
  expect(made.exitCode, made.stderr.toString()).toBe(0);
  return { kernel, dir };
}

test("a pooled chain and its callers keep reader witnesses beside the independent core proof", async () => {
  const { kernel, dir } = translated();
  const report = await roundtrip(engine, kernel, dir);
  expect(report.unread).toEqual([]);
  expect(report.outside).toEqual([]);
  expect(report.confirmed).toBe(4);
  expect(report.checkedBy).toEqual({ alpha: "reader", beta: "reader", relay: "reader", keep: "core" });
  expect(report.fallback).toEqual(["alpha", "beta", "relay"].map(name => ({ name, reason: "large pooled list literal" })));

  const source = new Source(engine, kernel);
  const core = await source.checkFile(join(dir, "roundtrip/EffectsCore.bend"));
  const reader = await source.checkFile(join(dir, "roundtrip/Back.bend"));
  for (const name of ["sig_match_keep", "def_eqs_keep", "mean_keep", "segment_closed", "segment_functions"]) {
    expect(core.tlds[name]?.$).toBe("Def");
  }
  for (const name of ["alpha", "beta", "relay"]) {
    expect(core.tlds[`mean_${name}`]).toBeUndefined();
    expect(reader.tlds[`back_${name}_1`]?.$).toBe("Def");
  }
  expect(reader.tlds.back_keep_1?.$).toBe("Def");
}, 30_000);

test("effects still proves the entire pool at exactly 4000 expanded characters", async () => {
  const { kernel, dir } = translated(atBudget);
  const proof = await checkEffectsCore(engine, kernel, dir);
  expect(proof.errors).toEqual([]);
  expect(proof.fallback).toEqual([]);
  expect(proof.checked).toEqual(expect.arrayContaining(["alpha", "beta", "relay", "keep"]));
}, 30_000);

test("at 4001 characters Bend checks the omitted bytes and refuses a hidden dependency", async () => {
  const { kernel, dir } = translated(atBudget.replace("[2n,", "[20n,"));
  const workDir = join(dir, "proof");
  const proof = await checkEffectsCore(engine, kernel, dir, { workDir });
  expect(proof.errors).toEqual([]);
  expect(proof.component).toEqual(["keep"]);
  expect(proof.checked.toSorted()).toEqual(["b2r_size_ListNat", "keep"]);
  expect(proof.equations).toBe(1);
  const original = readFileSync(join(workDir, "EffectsCore.bend"), "utf8");
  const forged = original.replace(/(DefDecl\{KUnfoldable\{\}, "lit_list_nat[^"]*".*?)Nu\{"1"\}/, '$1Nu{"3"}');
  expect(forged).not.toBe(original);
  const path = join(workDir, "Forged.bend");
  writeFileSync(path, forged);
  const source = new Source(engine, kernel);
  await expect(source.checkFile(path)).rejects.toThrow(/file_text/);

  // Make both expected texts agree with the new tree. Only closure should fail.
  const cross = "(let z : ListNat = alpha in b)";
  const changed = original.replace('Eq{Ap{Nm{"keep"}, Nm{"b"}}, Nm{"b"}}',
    `Eq{Ap{Nm{"keep"}, Nm{"b"}}, ${renderTree(parseExprTree(cross))}}`).replaceAll("keep b = b", `keep b = ${cross}`);
  writeFileSync(path, changed);
  await expect(source.checkFile(path)).rejects.toThrow(/segment_closed/);
}, 30_000);

test("a changed pool, independent function or prelude cannot pass mixed read-back", async () => {
  const { kernel, dir } = translated();
  const path = join(dir, "specs/Lib.antt");
  const original = readFileSync(path, "utf8");
  for (const [from, to, reason] of [
    ["ConNat (1)", "ConNat (3)", /back_alpha/],
    ["keep b = b", "keep b = false", /keep/],
    ["text_eq a b", "text_eq a a", /file_str_helpers_ok/],
  ] as const) {
    const changed = original.replace(from, to);
    expect(changed, from).not.toBe(original);
    writeFileSync(path, changed);
    const report = await roundtrip(engine, kernel, dir);
    expect(JSON.stringify(report.unread), from).toMatch(reason);
  }
}, 30_000);

test("a pooled IO call cannot strand the only witness for an implicit resume arm", async () => {
  const { kernel, dir } = translated(`def alpha() -> String:
  "${"a".repeat(192)}"

def beta() -> String:
  "${"b".repeat(192)}"

def ping() -> IO(Unit):
  IO.print(alpha())
`);
  const report = await roundtrip(engine, kernel, dir);
  expect(report.unread).toEqual([]);
  expect(report.outside).toEqual([]);
  expect(report.confirmed).toBe(4);
  expect(report.checkedBy).toEqual({ alpha: "reader", beta: "reader", ping: "reader", keep: "reader" });
}, 30_000);

test("require-core refuses only the pooled functions and their callers and publishes nothing", () => {
  const { dir, emit } = fixture();
  const strict = emit("--read-back", "--require-core");
  expect(strict.exitCode).toBe(1);
  const error = strict.stderr.toString();
  expect(error).toContain("--require-core wrote nothing");
  expect([...error.matchAll(/function (\w+): reader/g)].map(m => m[1]).sort()).toEqual(["alpha", "beta", "relay"]);
  expect(existsSync(dir)).toBe(false);
}, 30_000);
