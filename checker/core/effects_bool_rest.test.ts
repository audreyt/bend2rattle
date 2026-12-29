// not Bend: b2r's Bun driver generates a real crate and mutates it; Bend checks the equations.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { checkEffectsCore } from "./effects_core.ts";
import { collectDefs, hasEl, parseSpecFile } from "./spec_common.ts";

const engine = await compiler();
const note = `import Base

def note(b: Bool) -> IO(Unit):
  match b:
    case True{}:
      IO.print("yes")
    case False{}:
      IO.print("no")
`;
const kernel = note + `def probe(probe_then: Bool, +a: Bool) -> IO(Bool):
  do IO<Bool>:
    u : Unit <- note(a)
    u : Unit <- note(a)
    u : Unit <- note(a)
    IO.pure(Bool, probe_then)
`;

function fixture(source: string) {
  const root = mkdtempSync(join(tmpdir(), "b2r-bool-rest-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const path = join(root, "kernel.bend");
  const dir = join(root, "crate");
  writeFileSync(path, source);
  const made = Bun.spawnSync([process.execPath, join(import.meta.dir, "../../src/cli.ts"),
    "--structural", "--kernel", path, "--crate-name", "shadow", "--out", dir],
  { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
  expect(made.exitCode, made.stderr.toString()).toBe(0);
  return { path, dir };
}

// For every s,a, decoding run(probe,[a,s]) must give K.probe(s,a) with
// v => Emit{Some{v}}. Unequal bits distinguish the print choice from the result.
test("a variable named probe_then survives branching Unit resumptions", async () => {
  const { path, dir } = fixture(kernel);
  const good = await roundtrip(engine, path, dir);
  expect(good.unread).toEqual([]);
  expect(good.outside).toEqual([]);
  expect(good.fallback ?? []).toEqual([]);
  expect(good.checkedBy).toEqual({ note: "core", probe: "core" });
  expect(good.equations).toBe(6);
  expect(good.confirmed).toBe(6);

  const spec = join(dir, "specs/Lib.antt");
  const text = readFileSync(spec, "utf8");
  const defs = collectDefs(parseSpecFile(text));
  const joins = defs.filter(d => d.name !== "probe" && d.sig.length === 3 &&
    d.sig[0] === "Bool" && d.sig[1] === "Bool" && d.eqs.some(eq => hasEl(eq.r)));
  expect(joins).toHaveLength(2);
  const back = join(dir, "roundtrip/Back.bend");
  const proof = await new Source(engine, path).checkFile(back);
  for (const law of ["mean_note", "mean_probe", ...joins.map(d => `def_eqs_${d.name}`)]) {
    expect(proof.tlds[law]?.$).toBe("Def");
  }

  // Keep spec() and the reader's choices intact; corrupt only the deferred run.
  const [first] = joins;
  if (!first) throw new Error("missing branching join");
  const h = first.name;
  const original = readFileSync(back, "utf8");
  const run = `run(d_${h}(), "${h}", [Ok{Boo{}, a1}, Ok{Boo{}, a0}])`;
  const forged = original.replace(run, `run(d_${h}(), "${h}", [Ok{Boo{}, a0}, Ok{Boo{}, a1}])`);
  expect(forged).not.toBe(original);
  writeFileSync(back, forged);
  await expect(new Source(engine, path).checkFile(back)).rejects.toThrow(/mean_probe/);
  writeFileSync(back, original);

  // Independently change one call in a resume equation, then lose the final bit.
  const replies = defs.filter(d => d.name.startsWith("resume_")).flatMap(d => d.eqs);
  for (const [pattern, replacement] of [
    [new RegExp(`\\b${h} \\((\\w+)\\) \\((\\w+)\\)`), `${h} ($2) ($1)`],
    [/\bEmitBool \(\w+\)/, "EmitBool (false)"],
  ] as const) {
    const rhs = replies.find(eq => pattern.test(eq.rawR))?.rawR ?? "";
    const changed = text.replace(rhs, rhs.replace(pattern, replacement));
    expect(changed, pattern.source).not.toBe(text);
    writeFileSync(spec, changed);
    const bad = await roundtrip(engine, path, dir);
    expect(bad.functions).toBe(2);
    expect(bad.confirmed).toBe(0);
    expect(bad.outside).toEqual([]);
    expect(bad.fallback ?? []).toEqual([]);
    expect(bad.unread.some(p => /Bend rejected back_probe|mean_probe/.test(p.reason)), pattern.source).toBe(true);
  }
}, 30_000);

test("a shorter chain keeps the payload in the second slot", async () => {
  const { path, dir } = fixture(note + `def carry(+flag: Bool, saved: Bool) -> IO(Bool):
  do IO<Bool>:
    first : Unit <- note(flag)
    last : Unit <- note(flag)
    IO.pure(Bool, saved)
`);
  const good = await roundtrip(engine, path, dir);
  expect(good.unread).toEqual([]);
  expect(good.outside).toEqual([]);
  expect(good.fallback ?? []).toEqual([]);
  expect(good.checkedBy).toEqual({ note: "core", carry: "core" });
  expect(good.equations).toBe(6);
  expect(good.confirmed).toBe(6);
}, 30_000);

test("a third independent capture stays outside the two-bit proof", async () => {
  const { path, dir } = fixture(kernel.replace("+a: Bool", "+a: Bool, b: Bool")
    .replace("note(a)\n    u : Unit <- note(a)", "note(a)\n    u : Unit <- note(b)"));
  const result = await checkEffectsCore(engine, path, dir);
  expect(result.errors).toEqual([]);
  expect(result.outside).toEqual([]);
  expect(result.wholeFileChecked).toBe(true);
  expect(result.checked).toEqual([]);
  expect(result.fallback).toContainEqual({ name: "probe", reason: "branching .then IO continuation" });
}, 30_000);
