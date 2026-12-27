import { expect, onTestFinished, test } from "bun:test";
import { copyFileSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { resolveAnTT } from "./antt_lock.ts";
import { sha256Hex } from "./loader.ts";
import { checkGraph, snapshot } from "./verify_graph.ts";
import type { AssuranceV1 } from "./verify_report.ts";

const story = join(import.meta.dir, "../examples/one_story");
const hasAnTT = Boolean(resolveAnTT());

function fixture() {
  const dir = mkdtempSync(join(tmpdir(), "mixed-mutants-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const read = (file: string) => readFileSync(join(story, file), "utf8");
  const write = (file: string, text: string) => writeFileSync(join(dir, file), text);
  mkdirSync(join(dir, "proofs"));
  for (const file of ["kernel.bend", "proofs/clients.json", "proofs/one.antt"]) {
    copyFileSync(join(story, file), join(dir, file));
  }
  const laws = read("LAWS.bend") + "\nlaw concrete:\n  {K.slots(K.Update{1n, K.Start{}}, False{}) == 1n : Nat}\n";
  write("LAWS.bend", laws);
  const edit = { name: "append", find: "Bool.pick(Nat, append, 1n+n, 1n)", replace: "Bool.pick(Nat, append, 1n, 1n+n)" };
  const run = (target: object, flags: string[] = []) => {
    write("mutations.json", JSON.stringify({ format: "b2r-mutations-v1", mutations: [{ ...edit, expect: target }] }));
    const p = Bun.spawnSync([process.execPath, join(import.meta.dir, "cli.ts"), "verify", "kernel.bend",
      "--proof", "antt", "--require-core", "--clients", "proofs", "--crate-name", "one_story",
      "--mutations", ".", ...flags], { cwd: dir, stdout: "pipe", stderr: "pipe", timeout: 90_000 });
    return { code: p.exitCode, out: p.stdout.toString(), error: p.stderr.toString() };
  };
  return { dir, write, laws, run };
}

test.if(hasAnTT)("a refuted probe is not obscured by a rejected bound induction proof", () => {
  const { run } = fixture();
  const p = run({ law: "concrete" });
  expect(p.code, p.error).toBe(0);
  const receipt: AssuranceV1 = JSON.parse(p.out);
  const result = receipt.mutations?.results[0];
  expect(result?.refuted).toMatchObject([{ name: "concrete", status: "refuted" }]);
  expect(result?.blocked).toMatchObject([{ name: "one_slot", status: "unproved",
    blockedBy: { file: "one.antt", theorem: "law-one_slot" } }]);
  expect(result?.rejected).toContainEqual(expect.objectContaining({
    file: "one.antt", declName: "law-one_slot", status: "unproved",
    diagnostic: { kind: "declaration-rejected", anttKind: "TypeMismatch" },
  }));
}, 95_000);

test.if(hasAnTT)("mutations retain nested law imports and the exact non-kernel bytes", () => {
  const { dir, write, laws, run } = fixture();
  mkdirSync(join(dir, "lib"));
  const constants = "import Base\n\ndef one() -> Nat:\n  1n\n";
  write("lib/constants.bend", constants);
  write("LAWS.bend", laws.replace(" as K\n", " as K\nimport ./lib/constants.bend as C\n")
    .replace("K.Update{1n, K.Start{}}", "K.Update{C.one(), K.Start{}}"));
  const p = run({ law: "concrete" });
  expect(p.code, p.error).toBe(0);
  const receipt: AssuranceV1 = JSON.parse(p.out);
  expect(receipt.translation.bendInputs["lib/constants.bend"]).toBe(sha256Hex(constants));
  expect(receipt.mutations?.results[0]?.refuted.map(r => r.name)).toEqual(["concrete"]);
}, 95_000);

test("a mutation cannot add imports, swap equal basenames or alter an imported source", () => {
  const { dir, write } = fixture();
  mkdirSync(join(dir, "sub"));
  const kernel = join(dir, "sub/kernel.bend");
  const body = "import Base\nimport ../kernel.bend as K\n";
  write("sub/kernel.bend", body);
  const before = readFileSync(join(dir, "kernel.bend"));
  const bendInputs = { "sub/kernel.bend": sha256Hex(body), "kernel.bend": sha256Hex(before) };
  const graph = snapshot({ kernel, bendInputs });
  expect(() => graph.stage(join(dir, "bad"), body.replace("../kernel", "../../other"))).toThrow(/import graph/);
  const staged = graph.stage(join(dir, "copy"), body + "# edit\n");
  expect(readFileSync(join(dir, "copy/kernel.bend"))).toEqual(before);
  expect(() => checkGraph(staged.bendInputs, { ...staged.bendInputs, "kernel.bend": sha256Hex(body) })).toThrow(/source graph/);
  write("kernel.bend", body);
  expect(graph.assertUnchanged).toThrow(/changed/);
});
