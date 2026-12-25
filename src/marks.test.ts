import { describe, expect, test } from "bun:test";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { emitRattleCrate } from "./emit_rattle.ts";
import { extractIrModule, type IrModule } from "./ir.ts";
import { loadVerifiedBendBundle } from "./loader.ts";
import { mentions } from "./preconditions.ts";

const compilerLockPath = join(import.meta.dir, "../bend-compiler.lock.json");

async function translate(source: string, structural = true) {
  const dir = mkdtempSync(join(tmpdir(), "b2r-marks-"));
  try {
    const kernelPath = join(dir, "kernel.bend");
    writeFileSync(kernelPath, `import Base\n\n${source}\n`);
    const bundle = await loadVerifiedBendBundle({ compilerLockPath, kernelPath, structural });
    const ir = extractIrModule(bundle, { structural });
    const { files } = emitRattleCrate(bundle, ir, { crateName: "tiny" });
    // The manifest records the source, which the mark is part of.
    return { ir, rattle: files.filter((f) => !f.relPath.endsWith("manifest.json")) };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

/** The marked calls as `caller -> callee`, and every let as `definition: bindings`. */
function marks(ir: IrModule) {
  const bang: string[] = [];
  const lets: string[] = [];
  for (const d of ir.defs) {
    mentions(d.body, (e) => {
      if (e.kind === "Call" && e.bang) bang.push(`${d.shortName} -> ${e.fn}`);
      if (e.kind === "Let") lets.push(`${d.shortName}: ${e.bindings.length}${e.parallel ? " parallel" : ""}`);
      return false;
    });
  }
  return { bang, lets, parallel: lets.filter((l) => l.endsWith(" parallel")) };
}

const slow = "def slow(n: Nat) -> Nat:\n  Nat.add(n, 1n)\n";
const fork = (call: string) =>
  "def gmark(+d: Nat) -> U32:\n  match d:\n    case 0n:\n      3\n    case 1n+p:\n      a b = gmark(p) gmark(p)\n      U32.add(a, b)\n" +
  `def probe(+n: Nat) -> U32:\n  x = ${call}(n)\n  y = gmark(n)\n  U32.add(x, y)`;

describe("source marks", () => {
  test("carries `!` and a parallel let into the IR", async () => {
    const { ir } = await translate(fork("gmark!"));
    expect(marks(ir)).toMatchObject({ bang: ["probe -> gmark"], parallel: ["gmark: 2 parallel"] });
    expect([ir.lostMarks, ir.shared]).toEqual([undefined, undefined]);
  });

  test("writes the same Rattle files with and without `!`", async () => {
    const [marked, plain] = await Promise.all([translate(fork("gmark!")), translate(fork("gmark"))]);
    expect(marks(plain.ir).bang).toEqual([]);
    expect(marked.rattle).toEqual(plain.rattle);
  });

  test("keeps `!` on the copy of a function for one type, and on an instance of a template", async () => {
    const generic = await translate("def pick(-A: Data, x: A) -> A:\n  x\ndef probe(n: Nat) -> Nat:\n  pick!(Nat, n)");
    expect(marks(generic.ir).bang).toEqual(["probe -> pick.Nat"]);
    const template = await translate(`${slow}def twice(~f: Nat -> Nat, x: Nat) -> Nat:\n  f(f(x))\ndef probe(n: Nat) -> Nat:\n  twice!(x => slow(x), n)`);
    expect(marks(template.ir).bang).toEqual(["probe -> twice~0"]);
  });

  test("names the function of a `!` call that leaves no call", async () => {
    const expanded = `${slow}def apply(f: Nat -> Nat, x: Nat) -> Nat:\n  f(x)\ndef probe(n: Nat) -> Nat:\n  apply!(x => slow(x), n)`;
    for (const structural of [true, false]) {
      const { ir } = await translate(expanded, structural);
      expect([marks(ir).bang, ir.lostMarks]).toEqual([[], ["apply"]]);
    }
    const native = await translate("def probe(n: Nat) -> Nat:\n  Nat.add!(n, 1n)");
    expect(native.ir.lostMarks).toEqual(["Nat.add"]);
  });

  test("marks only a let of the source, and keeps what is left of it in one let", async () => {
    // Two arguments that are computed once each make a let with two names.
    const made = await translate(`${slow}def both(-A: Data, x: A, y: A, f: A -> A -> A) -> A:\n  f(x, y)\n` +
      "def probe(+n: Nat) -> Nat:\n  both(Nat, slow(n), slow(n), a => b => Nat.add(a, b))");
    expect(marks(made.ir).lets).toEqual(["probe: 2"]);
    // A constant is not bound: its value stands where the name was.
    const constant = `${slow}def three() -> Nat:\n  3n\ndef probe(n: Nat) -> Nat:\n  a b = slow(n) three()\n  Nat.add(a, b)`;
    expect(marks((await translate(constant)).ir).lets).toEqual(["probe: 1 parallel"]);
    expect(marks((await translate(constant, false)).ir).lets).toEqual(["probe: 2 parallel"]);
  });

  test("keeps the module from before the cells, where a fork is still one let", async () => {
    const { ir } = await translate(
      "@unsafe\ndef launch(+d: Nat, +i: U32, +buf: Array<U32>) -> Array<U32>:\n  match d:\n    case 0n:\n      Array.set(U32, buf, i, 7)\n" +
      "    case 1n+p:\n      +k = U32.mul(i, 2)\n      l r = launch(p, k, buf) launch(p, U32.add(k, 1), buf)\n      Array.join(U32, l, r)\n" +
      "def probe() -> Array<U32>:\n  launch!(2n, 0, Array.new(U32, 2n, 0))");
    expect(marks(ir.shared!)).toMatchObject({ bang: ["probe -> launch"], parallel: ["launch: 2 parallel"] });
    expect(ir.shared!.defByName.get("launch")).toBe(ir.shared!.defs.find((d) => d.shortName === "launch"));
    // The cells go from one call to the next, so there the calls are in order.
    expect(marks(ir)).toMatchObject({ bang: ["probe.with_cells -> launch.with_cells"], parallel: [] });
  });

  test("takes the mark off a parallel let whose values the host puts in order", async () => {
    const stored = `type Wrap is Type:\n  Hold{f: Nat -> Nat}\ndef make(f: Nat -> Nat) -> Wrap:\n  Hold{x => f(x)}\n${slow}` +
      "def run(w: Wrap, +n: Nat) -> Nat:\n  match w:\n    case Hold{f}:\n      f(n)\n";
    const { ir } = await translate(`${stored}def probe(w: Wrap, +n: Nat) -> Nat:\n  a b = run!(w, n) slow(n)\n  Nat.add(a, b)`);
    // The call goes to a copy of `run` that takes the caller's stack.
    expect(marks(ir)).toMatchObject({ bang: ["probe -> run.into.Nat"], parallel: [] });
  });
});
