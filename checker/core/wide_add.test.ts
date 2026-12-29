// not Bend: b2r's Bun harness emits real crates and replays the Bend proof below.
import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";

// Specialize the checked meaning to a successor. All eight operands refer
// to the same incoming state; even the last addition uses the old a.
const step = `
law rotate_step:
  for +p: Nat
  for +a: U32
  for +b: U32
  for +c: U32
  for +d: U32
  for +e: U32
  for +f: U32
  for +g: U32
  for +h: U32
  {val_to_bin(run(d_turn(), "turn", [
    Ok{Big{}, B.u32_to_bin(h)}, Ok{Big{}, B.u32_to_bin(g)},
    Ok{Big{}, B.u32_to_bin(f)}, Ok{Big{}, B.u32_to_bin(e)},
    Ok{Big{}, B.u32_to_bin(d)}, Ok{Big{}, B.u32_to_bin(c)},
    Ok{Big{}, B.u32_to_bin(b)}, Ok{Big{}, B.u32_to_bin(a)}, Ok{Num{}, 1n+p}]))
    == Ok{Big{}, B.u32_to_bin(K.turn(p, U32.add(b, 1), U32.add(c, 2),
      U32.add(d, 3), U32.add(e, 4), U32.add(f, 5), U32.add(g, 6),
      U32.add(h, 7), U32.add(a, 8)))} : Val}
def rotate_step(p, a, b, c, d, e, f, g, h):
  mean_turn(1n+p, a, b, c, d, e, f, g, h)
`;

const kernel = `import Base

def turn(n: Nat, a: U32, b: U32, c: U32, d: U32, e: U32, f: U32, g: U32, h: U32) -> U32:
  match n:
    case 0n: a
    case 1n+p:
      turn(p, U32.add(b, 1), U32.add(c, 2), U32.add(d, 3), U32.add(e, 4),
        U32.add(f, 5), U32.add(g, 6), U32.add(h, 7), U32.add(a, 8))
def probe(x: U32) -> U32:
  turn(8n, x, 0, 0, 0, 0, 0, 0, 0)
`;

function emit(candidate: string, ...flags: string[]) {
  const dir = mkdtempSync(join(tmpdir(), "b2r-wide-add-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const original = join(dir, "kernel.bend");
  const input = join(dir, "candidate.bend");
  const crate = join(dir, "crate");
  writeFileSync(original, kernel);
  writeFileSync(input, candidate);
  const made = Bun.spawnSync([process.execPath, join(import.meta.dir, "../../src/cli.ts"),
    "--structural", "--kernel", input, "--out", crate, ...flags], { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe" });
  expect(made.exitCode, made.stderr.toString()).toBe(0);
  return { original, crate, stdout: made.stdout.toString() };
}

test("the core proves the extracted adder and a whole simultaneous rotation", async () => {
  const { original, crate, stdout } = emit(kernel, "--read-back", "--require-core");
  // Two source functions, but also a separate equation for the extracted sum.
  expect(stdout).toContain("ROUNDTRIP functions=2 equations=4 confirmed=4 core=2 reader=0 outside=0 unread=0");
  const back = join(crate, "roundtrip");
  const replay = join(back, "Rotate.bend");
  writeFileSync(replay, readFileSync(join(back, "Back.bend"), "utf8") + step);
  const book = await new Source(await compiler(), original).checkFile(replay);
  for (const name of ["sig_match_turn_U32_add", "def_eqs_turn_U32_add", "mean_turn_U32_add", "mean_probe", "rotate_step"]) {
    expect(book.tlds[name]?.$).toBe("Def");
  }
});

test("a well-typed translation interchanging the last two input lanes fails the step", async () => {
  const wrong = kernel.replace("U32.add(h, 7), U32.add(a, 8)", "U32.add(a, 7), U32.add(h, 8)");
  expect(wrong).not.toBe(kernel);
  const { original, crate } = emit(wrong);
  const report = await roundtrip(await compiler(), original, crate);
  expect(report.unread).toContainEqual({ name: "turn", reason: expect.stringMatching(/Bend rejected back_turn_/) });
  expect(report.confirmed).toBe(0);
});

for (const [label, from, to, rejection] of [
  ["31-bit wrap", "4294967296", "2147483648", /unsupported % at U32/],
  ["repeated first operand", "arg1", "arg0", /Bend rejected back_turn_U32_add_/],
] as const) {
  test(`the helper fails independently of its callers: ${label}`, async () => {
    const { original, crate } = emit(kernel);
    const path = join(crate, "specs/Lib.antt");
    const spec = readFileSync(path, "utf8");
    const wrong = spec.replace(/(turn_U32_add arg0 arg1 = )([^\n]+)/,
      (_, lhs, rhs: string) => lhs + rhs.replace(from, to));
    expect(wrong).not.toBe(spec);
    writeFileSync(path, wrong);
    const report = await roundtrip(await compiler(), original, crate);
    expect(report.unread).toContainEqual({ name: "turn_U32_add", reason: expect.stringMatching(rejection) });
    expect(report.confirmed).toBe(0);
  });
}

test("a wider helper contract is not evidence of a U32 operation", async () => {
  const { original, crate } = emit(kernel);
  const path = join(crate, "src/kernel.rt");
  const rt = readFileSync(path, "utf8");
  const wrong = rt.replace(/(pub fn turn_u32_add\([^)]*\) -> )u32/, "$1u64");
  expect(wrong).not.toBe(rt);
  writeFileSync(path, wrong);
  const report = await roundtrip(await compiler(), original, crate);
  expect(report.unread).toContainEqual({ name: "core", reason: "wrong U32.add contract for turn_U32_add" });
  expect(report.confirmed).toBe(0);
});
