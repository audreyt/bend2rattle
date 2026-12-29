// not Bend: b2r's own test drives the CLI and mutates AnTT; Bend checks the law.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { collectDefs, parseSpecFile } from "./spec_common.ts";

const kernel = `import Base

type ResultFn is Type:
  Keep{f: {0n == 0n : Nat} -> Nat}
def make(n: Nat) -> ResultFn:
  Keep{e => 1n+n}
def invoke(w: ResultFn) -> Nat:
  Keep{f} = w
  f({==})
def probe(n: Nat) -> Nat:
  invoke(make(n))
`;

const law = `
law projected_successor:
  for +n: Nat
  {run(d_probe(), "probe", [Ok{Num{}, n}]) == Ok{Num{}, (1n+n)} : Val}
def projected_successor(n):
  mean_probe(n)

law projected_record:
  for +n: Nat
  {run(d_invoke(), "invoke", [run(d_make(), "make", [Ok{Num{}, n}])]) == Ok{Num{}, (1n+n)} : Val}
def projected_record(n):
  {==}
`;

test("project closure after proof: the captured Nat survives erasure, dispatch and the guard", async () => {
  const root = mkdtempSync(join(tmpdir(), "proof-projection-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const file = join(root, "kernel.bend");
  const dir = join(root, "crate");
  writeFileSync(file, kernel);
  const made = Bun.spawnSync([process.execPath, join(import.meta.dir, "../../src/cli.ts"),
    "--structural", "--read-back", "--require-core", "--kernel", file, "--crate-name", "proofproj", "--out", dir],
    { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 20_000 });
  expect(made.exitCode, made.stderr.toString()).toBe(0);

  const engine = await compiler();
  const good = await roundtrip(engine, file, dir);
  expect(good.unread).toEqual([]);
  expect(good.outside).toEqual([]);
  expect(good.equations).toBe(3);
  expect(good.confirmed).toBe(good.equations);
  expect(good.checkedBy, JSON.stringify(good.fallback)).toEqual({ make: "core", invoke: "core", probe: "core" });
  const replay = join(dir, "roundtrip/Projection.bend");
  const proof = readFileSync(join(dir, "roundtrip/Back.bend"), "utf8") + law;
  writeFileSync(replay, proof);
  const book = await new Source(engine, file).checkFile(replay);
  for (const name of [
    "mean_make", "mean_apply_FnToNat", "mean_invoke", "mean_probe_fits",
    "projection_call_make", "projection_call_apply_FnToNat", "projection_call_invoke",
    "projected_successor", "projected_record",
  ]) {
    expect(book.tlds[name]?.$).toBe("Def");
  }

  // Keep the source, AnTT and reader hints intact. The projection proof
  // must notice a wrong call-table entry even when the dispatch itself is right.
  const forged = proof.replace("dec_FnToNat(a0)({==})", "0n");
  expect(forged).not.toBe(proof);
  writeFileSync(replay, forged);
  await expect(new Source(engine, file).checkFile(replay)).rejects.toThrow(/mean_invoke/);

  const path = join(dir, "specs/Lib.antt");
  const original = readFileSync(path, "utf8");
  const defs = collectDefs(parseSpecFile(original));
  for (const [name, from, to, reason] of [
    ["make", /\bn\b/, "0", /back_make/],                       // lost capture
    ["apply_FnToNat", /\b1\b/, "2", /back_make/],               // changed closure body
    ["invoke", /^[\s\S]+$/, "0", /back_invoke/],                // ignored field
    ["probe_fits", /\bn\b/, "0", /file_guards_ok/],             // guard checks another record
  ] as const) {
    const eq = defs.find(d => d.name === name)?.eqs[0];
    if (!eq) throw new Error(`missing ${name} equation`);
    const lhs = `${eq.rawL} = `;
    const changed = original.replace(lhs + eq.rawR, lhs + eq.rawR.replace(from, to));
    expect(changed, name).not.toBe(original);
    writeFileSync(path, changed);
    const bad = await roundtrip(engine, file, dir);
    expect(bad.confirmed, name).toBe(0);
    expect(JSON.stringify(bad.unread), name).toMatch(reason);
  }
}, 30_000);
