// not Bend: exercise b2r's CLI and independent core checker against real translations.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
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
