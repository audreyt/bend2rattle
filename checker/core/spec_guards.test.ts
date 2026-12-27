import { expect, onTestFinished, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, Source } from "../book.ts";
import { checkSpecCore } from "./spec.ts";

const pack = (product: string) => `import Base

def pack(q: Nat, r: Nat) -> Nat:
  match q:
    case 0n: Nat.add(65n, r)
    case 1n+p: Nat.add(${product}, Nat.add(65n, r))
`;
// How many successors fit in Bend's stack depends on the shape and varies
// between runs. Each literal here is at most about half of what still passed.
const sides = [
  ["right", pack("Nat.mul(Nat.add(65n, p), 256n)"), "(256)"],
  ["left", pack("Nat.mul(128n, Nat.add(65n, p))"), "(128)"],
] as const;

// The commands give Bend a deeper stack than a test has.
function run(script: string, args: readonly string[]) {
  const { exitCode, stdout, stderr } = Bun.spawnSync([process.execPath, join(import.meta.dir, "../..", script), ...args],
    { stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 12_000 });
  return { exitCode, stdout: stdout.toString(), stderr: stderr.toString() };
}

function emit(source: string, flags: readonly string[] = []) {
  const dir = mkdtempSync(join(tmpdir(), "b2r-guards-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const kernel = join(dir, "kernel.bend");
  const crate = join(dir, "crate");
  writeFileSync(kernel, source);
  const { exitCode, stdout, stderr } = run("src/cli.ts", ["--structural", ...flags, "--kernel", kernel, "--out", crate]);
  expect(exitCode, stderr).toBe(0);
  return { kernel, crate, stdout, work: join(dir, "work") };
}

for (const [side, source] of sides) {
  test(`core proves a product with the literal on the ${side}`, () => {
    const { stdout } = emit(source, ["--read-back", "--require-core"]);
    expect(stdout).toContain("CHECKED pack: core");
    expect(stdout).toContain("ROUNDTRIP functions=1 equations=2 confirmed=2 core=1 reader=0 outside=0 unread=0");
  });
}

test("core proves guards that reuse, choose, subtract from or pass on such a Nat", () => {
  const { stdout } = emit(`import Base

def next(x: Nat) -> Nat:
  Nat.add(x, 1n)

def reuse(p: Nat, r: Nat) -> Nat:
  +x = Nat.mul(Nat.add(65n, p), 64n)
  Nat.add(x, Nat.add(x, r))

def choose(+p: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_lt(p, 9n), Nat.mul(Nat.add(65n, p), 64n), p)

def less(p: Nat) -> Nat:
  Nat.add(Nat.sub(Nat.mul(Nat.add(65n, p), 64n), 3n), 1n)

def pass(p: Nat) -> Nat:
  next(Nat.mul(Nat.add(65n, p), 64n))
`, ["--read-back", "--require-core"]);
  expect(stdout).toContain("ROUNDTRIP functions=5 equations=5 confirmed=5 core=5 reader=0 outside=0 unread=0");
});

const swapInputs = (line: string) => line.replace(/^(.*suc b2r_local0 ↦)(.*)$/, (_, head: string, body: string) =>
  head + body.replace(/\b(?:b2r_local0|r)\b/g, (v) => (v === "r" ? "b2r_local0" : "r")));

for (const [side, source, literal] of sides) {
  for (const [change, line, edit] of [
    ["another literal", "pack", (s: string) => s.replace(literal, "(127)")],
    ["exchanged inputs", "pack", swapInputs],
    ["another literal in the guard", "pack_fits", (s: string) => s.replace(literal, "(127)")],
    ["exchanged inputs in the guard", "pack_fits", swapInputs],
  ] as const) {
    test(`read-back rejects ${change}, with the literal on the ${side}`, () => {
      const { kernel, crate } = emit(source);
      const path = join(crate, "specs/Lib.antt");
      const spec = readFileSync(path, "utf8");
      const changed = spec.split("\n").map((l) => (l.startsWith(`${line} q r = `) ? edit(l) : l)).join("\n");
      expect(changed).not.toBe(spec);
      writeFileSync(path, changed);
      const { exitCode, stdout, stderr } = run("checker/roundtrip.ts", ["--kernel", kernel, "--out", crate]);
      expect(exitCode).toBe(1);
      expect(stdout).toContain("confirmed=0");
      expect(stderr).toMatch(line === "pack" ? /UNREAD pack: Bend rejected back_pack_2/ : /UNREAD core: .*file_guards_ok/);
    });
  }
}

test("Bend rejects a binary guard that states another product than the specification", async () => {
  const { kernel, crate, work } = emit(pack("Nat.mul(Nat.add(65n, p), 64n)"));
  const engine = await compiler();
  const honest = await checkSpecCore(engine, kernel, crate, { workDir: work });
  expect(honest.errors).toEqual([]);
  expect(honest.checked).toEqual(["pack", "pack_fits"]);
  const proof = readFileSync(honest.proofFile!, "utf8");
  const forged = proof.replaceAll("B.nat_to_bin(64n)", "B.nat_to_bin(63n)").replaceAll("BL.bin_to_nat_nat_to_bin(64n)", "BL.bin_to_nat_nat_to_bin(63n)");
  expect(forged).not.toBe(proof);
  const path = join(work, "Forged.bend");
  writeFileSync(path, forged);
  await expect(new Source(engine, kernel).checkFile(path)).rejects.toThrow(/mean_pack_fits/);
});
