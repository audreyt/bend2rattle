// not Bend: b2r integration glue translates a kernel and replays its Bend proof against mutated AnTT equations.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { checkSpecCore } from "./spec.ts";
import { collectDefs, emitWholeFileProofs, parseSpecFile } from "./spec_common.ts";

const source = `import Base

type S is Data:
  SNat{}
  SOpt{s: S}
def M(s: S) -> Data:
  match s:
    case SNat{}: Nat
    case SOpt{i}: Maybe<&2, M(i)>
def id_m(-A: Data, x: A) -> A:
  x
def probe(s: S) -> Maybe<&2, M(s)>:
  match s:
    case SNat{}: Some{1n}
    case SOpt{i}: id_m(Maybe<&2, Maybe<&2, M(i)>>, Some{probe(i)})
`;

test("strict core preserves the projected Maybe and the recursive call's source index", async () => {
  const dir = mkdtempSync(join(tmpdir(), "b2r-indexed-maybe-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const kernel = join(dir, "kernel.bend");
  const crate = join(dir, "crate");
  writeFileSync(kernel, source);
  const result = Bun.spawnSync([
    process.execPath, join(import.meta.dir, "../../src/cli.ts"), "--structural", "--read-back", "--require-core",
    "--kernel", kernel, "--out", crate,
  ], { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  expect(result.stdout.toString()).toContain("ROUNDTRIP functions=2 equations=3 confirmed=3 core=2 reader=0 outside=0 unread=0");

  const proofDir = join(crate, "roundtrip");
  const proof = readFileSync(join(proofDir, "Back.bend"), "utf8");
  const path = join(crate, "specs/Lib.antt");
  const spec = readFileSync(path, "utf8");
  const refs = new Set(collectDefs(parseSpecFile(spec)).map(d => d.name).filter(n => proof.includes(`def d_${n}()`)));
  const syntax = (text: string) => emitWholeFileProofs(parseSpecFile(text), text, refs).join("\n");
  const original = syntax(spec);
  expect(proof).toContain(original);
  const engine = await compiler();
  const wrong = join(proofDir, "Wrong.bend");
  for (const changed of [
    // At SOpt(SNat) this loses Some(1) while retaining the correct union tag.
    spec.replace(/MMaybeM \(\w+\)/, "MMaybeM (NoneM)"),
    // Same target type MaybeM, even the same answer at SOpt(SNat).
    // At SOpt(SOpt(SNat)) the inner answer must carry MMaybeM, not MNat.
    spec.replace(/probe \(\w+\)(?=\))/, "probe (SNat)"),
  ]) {
    expect(changed).not.toBe(spec);
    writeFileSync(path, changed);
    const bad = await checkSpecCore(engine, kernel, crate);
    expect(bad.checked).toEqual([]);
    expect(bad.errors.map(e => e.name)).toContain("back_probe_2");
    // Retain the honest source laws. Change both the spec AST and its exact
    // file text so only the independent interpreter proof can catch the loss.
    writeFileSync(wrong, proof.replace(original, () => syntax(changed)));
    await expect(new Source(engine, kernel).checkFile(wrong)).rejects.toThrow(/mean_probe/);
  }

  // At either index the helper must also preserve an arbitrary inner Maybe,
  // not just the particular Some(probe(i)) reached by the producer.
  const dropped = proof.replace("enc_MaybeMaybeM(i, K.id_m(Maybe<&2, Maybe<&2, K.M(i)>>, x))",
    "enc_MaybeMaybeM(i, Some{None{}})");
  expect(dropped).not.toBe(proof);
  writeFileSync(wrong, dropped);
  await expect(new Source(engine, kernel).checkFile(wrong)).rejects.toThrow(/mean_indexed_id_m_MaybeMaybeM/);
}, 60_000);
