// not Bend: b2r's test glue translates a kernel and replays the Bend proof with changed AnTT equations.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { collectDefs, emitWholeFileProofs, isStrHelperDef, parseSpecFile } from "./spec_common.ts";

const source = `import Base

type Leaf is Data:
  Leaf{x: U32}
type Twin is Data:
  Twin{a: U32, b: U32}
def Cell(r: Nat, c: Nat) -> Data:
  match r c:
    case 0n 0n: Leaf
    case 1n+p 0n: Leaf
    case 0n 1n+q: Leaf
    case 1n+p 1n+q: Twin
def make(r: Nat, c: Nat, +x: U32) -> Cell(r, c):
  match r c:
    case 0n 0n: Leaf{x}
    case 1n+p 0n: Leaf{U32.inc(x)}
    case 0n 1n+q: Leaf{x}
    case 1n+p 1n+q: Twin{x, 7}
def total(r: Nat, c: Nat, m: Cell(r, c)) -> U32:
  match r c:
    case 0n 0n:
      Leaf{x} = m
      x
    case 1n+p 0n:
      Leaf{x} = m
      x
    case 0n 1n+q:
      Leaf{x} = m
      x
    case 1n+p 1n+q:
      Twin{a, b} = m
      U32.add(a, b)
def probe(+r: Nat, +c: Nat, x: U32) -> U32:
  total(r, c, make(r, c, x))
`;

test("Cell keeps both Nat indices even where the two off-diagonal fibres are Leaf", async () => {
  const root = mkdtempSync(join(tmpdir(), "b2r-indexed-cells-"));
  onTestFinished(() => rmSync(root, { recursive: true, force: true }));
  const kernel = join(root, "kernel.bend");
  const crate = join(root, "crate");
  writeFileSync(kernel, source);
  const built = Bun.spawnSync([
    process.execPath, join(import.meta.dir, "../../src/cli.ts"), "--structural", "--read-back", "--require-core",
    "--kernel", kernel, "--out", crate,
  ], { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
  expect(built.exitCode, built.stderr.toString()).toBe(0);
  expect(built.stdout.toString()).toContain("ROUNDTRIP functions=3 equations=9 confirmed=9 core=3 reader=0 outside=0 unread=0");

  const engine = await compiler();
  const dir = join(crate, "roundtrip");
  const proof = readFileSync(join(dir, "Back.bend"), "utf8");
  const path = join(crate, "specs/Lib.antt");
  const spec = readFileSync(path, "utf8");
  const syntax = (text: string) => {
    const file = parseSpecFile(text);
    const refs = new Set(collectDefs(file).filter(d => !isStrHelperDef(d)).map(d => d.name));
    return emitWholeFileProofs(file, text, refs).join("\n");
  };
  const original = syntax(spec);
  expect(proof).toContain(original);
  // Addition cannot distinguish these two decoded records, but inversion must.
  const wrong = join(dir, "Wrong.bend");
  const exchanged = proof.replace("K.Twin{B.u32_from_bin(x), B.u32_from_bin(y)}",
    "K.Twin{B.u32_from_bin(y), B.u32_from_bin(x)}");
  expect(exchanged).not.toBe(proof);
  writeFileSync(wrong, exchanged);
  await expect(new Source(engine, kernel).checkFile(wrong)).rejects.toThrow(/\bdec_enc_Cell\b/);

  // Swap the producer arguments in both probe and its guard. Both tags
  // still fit; at (1n, 0n, 0) the wrong program returns 0 instead of 1.
  const reversed = spec.replaceAll("make (r) (c)", "make (c) (r)");
  expect(reversed.match(/make \(c\) \(r\)/g)).toHaveLength(2);
  writeFileSync(path, reversed);
  const bad = await roundtrip(engine, kernel, crate);
  expect(bad.unread).toContainEqual({ name: expect.stringMatching(/^(probe|core)$/), reason: expect.any(String) });
  expect(bad.confirmed).toBe(0);

  // Keep all source laws and the model. Rerender the entire changed file,
  // so discovery, stale file text or a mismatched guard cannot be the veto.
  writeFileSync(wrong, proof.replace(original, () => syntax(reversed)));
  await expect(new Source(engine, kernel).checkFile(wrong)).rejects.toThrow(/\bmean_probe\b/);
}, 60_000);
