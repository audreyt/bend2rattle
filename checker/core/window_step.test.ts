// not Bend: exercise b2r's CLI and independent core checker against real translations.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { checkEffectsCore } from "./effects_core.ts";

const engine = await compiler();
const signature = `import Base

def probe(x0: Window, x1: @_:Window -> @_:Nat -> IO(Unit), x2: Maybe<&1, Nat>) -> IO(Unit):
`;
const original = signature + `  App.next(Nat, x0, x1, x2)
`;

function translate(source: string, ...flags: string[]) {
  const root = mkdtempSync(join(tmpdir(), "b2r-window-step-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const kernel = join(root, "kernel.bend");
  const crate = join(root, "crate");
  writeFileSync(kernel, source);
  const result = Bun.spawnSync([
    process.execPath, join(import.meta.dir, "../../src/cli.ts"), "--structural",
    "--kernel", kernel, "--crate-name", "window_step", "--out", crate, ...flags,
  ], { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  return { kernel, crate, root };
}

test("App.next preserves arbitrary handle IDs and resumes with the Unit reply in strict read-back", async () => {
  const { kernel, crate } = translate(original, "--read-back", "--require-core");
  const source = new Source(engine, kernel);
  const book = await source.checkFile(join(crate, "roundtrip/Back.bend"));
  for (const law of ["mean_probe", "window_close_probe", "window_call_probe", "window_reply_probe"]) {
    expect(book.tlds[law]?.$).toBe("Def");
  }
}, 30_000);

async function rejectedTranslation(body: string, law: string) {
  const { root, crate } = translate(signature + body);
  const kernel = join(root, "original.bend");
  writeFileSync(kernel, original);
  const result = await checkEffectsCore(engine, kernel, crate);
  expect(result.fallback).toEqual([]);
  expect(result.checked).toEqual([]);
  expect(result.errors).toEqual([{ name: "probe", reason: expect.stringContaining(`Bend rejected ${law}:`) }]);
  return result.errors[0]?.reason;
}

test("App.next rejects a translation that passes zero instead of the Some payload", async () => {
  await rejectedTranslation(`  match x2:
    case None{}:
      Window.close(x0)
    case Some{n}:
      x1(x0, 0n)
`, "back_probe_2");
}, 30_000);

test("App.next rejects an exit after the close reply", async () => {
  const reason = await rejectedTranslation(`  match x2:
    case None{}:
      IO.bind(Unit, Unit, Window.close(x0), u => IO.exit(1))
    case Some{n}:
      x1(x0, n)
`, "back_probe_1_reply");
  expect(reason).toMatch(/expected : Emit\{answer0\}.*observed : Exit\{1\}/s);
}, 30_000);

test("App.next rejects an exit after the callback reply", async () => {
  const reason = await rejectedTranslation(`  match x2:
    case None{}:
      Window.close(x0)
    case Some{n}:
      IO.bind(Unit, Unit, x1(x0, n), u => IO.exit(1))
`, "back_probe_2_reply");
  expect(reason).toMatch(/expected : Emit\{answer0\}.*observed : Exit\{1\}/s);
}, 30_000);

const fold = `import Base

def probe(x0: App<Nat>, x1: List<&1, Event>, x2: Nat, x3: @_:Nat -> IO(Maybe<&1, Nat>)) -> IO(Maybe<&1, Nat>):
  App.fold(Nat, x0, x1, x2, x3)
`;

test("App.fold proves tick, both Maybe branches and the independent final reply in strict read-back", async () => {
  const { kernel, crate } = translate(fold, "--read-back", "--require-core");
  const book = await new Source(engine, kernel).checkFile(join(crate, "roundtrip/Back.bend"));
  const after = "AfterMaybeNatInMaybeNat";
  for (const name of ["back_probe_1", "fold_tick", "fold_none", "fold_some", "fold_reply",
    "file_handle_opaque", "mean_probe", ...[0, 1].map(i => `mean_resume_${after}_${after}${i}`)]) {
    expect(book.tlds[name]?.$, name).toBe("Def");
  }
}, 30_000);

// Mutate the actual equations, not the proposed proof. The first two
// substitutions agree on empty events or equal state and handle numbers.
for (const [fault, pattern, replacement, law] of [
  ["drops events", /\(x1\) \(x2\)/, "(NilEvent) (x2)", "fold_tick"],
  ["aliases the saved callback ID to the input state", /AfterMaybeNatInMaybeNat1 \(x3\)/,
    "AfterMaybeNatInMaybeNat1 ((FnNatToIOMaybeNatHandle (x2)))", "fold_tick"],
  ["calls rest on None", /NoneNat ↦ \(EmitMaybeNat \(NoneNat\)\)/,
    "NoneNat ↦ (CallFnNatToIOMaybeNatMaybeNat (x3) (0) (AfterMaybeNatInMaybeNat0))", "fold_none"],
  ["resets the Some payload", /\(b2r_local\d+\) \(AfterMaybeNatInMaybeNat0\)/,
    "(0) (AfterMaybeNatInMaybeNat0)", "fold_some"],
  ["discards the final reply", /EmitMaybeNat \(b2r_answer\)/, "EmitMaybeNat (NoneNat)", "fold_reply"],
] as const) {
  test(`App.fold rejects a translation that ${fault}`, async () => {
    const { kernel, crate } = translate(fold);
    const path = join(crate, "specs/Lib.antt");
    const spec = readFileSync(path, "utf8");
    const changed = spec.replace(pattern, replacement);
    expect(changed).not.toBe(spec);
    writeFileSync(path, changed);
    const result = await checkEffectsCore(engine, kernel, crate);
    expect(result.checked).toEqual([]);
    expect(result.fallback).toEqual([]);
    expect(result.errors).toEqual([{ name: "effects-core", reason: expect.stringContaining(law) }]);
  }, 30_000);
}
