// not Bend: writes small projects and runs the command line on them.
import { afterAll, expect, test } from "bun:test";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

const root = join(import.meta.dir, "../..");
const work = mkdtempSync(join(tmpdir(), "b2r-law-aliases-"));
afterAll(() => rmSync(work, { recursive: true, force: true }));

// Both modules have a `step`, so that a mixed-up alias still names something.
const kernel = `import Base

type Mark is Data:
  Low{}
  High{}

def step(+n: Nat) -> Nat:
  Nat.add(n, 1n)

def mark(n: Nat) -> Mark:
  match n:
    case 0n:
      Low{}
    case 1n+p:
      High{}
`;
const other = `import Base

def step(+n: Nat) -> Nat:
  Nat.add(n, n)
`;
const laws = (k: string, o: string) => `import Base
import ./kernel.bend as ${k}
import ./other.bend as ${o}

law both_steps:
  for +n: Nat
  {${o}.step(${k}.step(n)) == Nat.add(${k}.step(n), ${k}.step(n)) : Nat}

law marks_a_step:
  for +n: Nat
  {${k}.mark(${k}.step(n)) == ${k}.High{} : ${k}.Mark}
`;

// K and L are also the names that read-back gives to the kernel and to LAWS.bend.
test.each([["K", "M"], ["K", "L"], ["L", "K"], ["L", "M"], ["M", "K"], ["M", "L"]])(
  "the core reads laws that import the kernel as %s and another module as %s", (k, o) => {
    const dir = mkdtempSync(join(work, `${k}${o}-`));
    writeFileSync(join(dir, "kernel.bend"), kernel);
    writeFileSync(join(dir, "other.bend"), other);
    writeFileSync(join(dir, "LAWS.bend"), laws(k, o));
    const p = Bun.spawnSync([process.execPath, join(root, "src/cli.ts"), "--structural", "--read-back", "--require-core",
      "--allow-unproved-laws", "--kernel", "kernel.bend", "--laws", "LAWS.bend", "--crate-name", "aliases", "--out", "out"],
    { cwd: dir, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 60_000 });
    expect(p.exitCode, p.stderr.toString()).toBe(0);
  }, 65_000);
