import { describe, expect, test } from "bun:test";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { gpuKernels } from "./gpu.ts";
import { planKernel } from "./gpu_plan.ts";
import { canonical } from "./gpu_prims.ts";
import { prune } from "./gpu_terms.ts";
import { extractIrModule, type IrExpr } from "./ir.ts";
import { loadVerifiedBendBundle } from "./loader.ts";

const compilerLockPath = join(import.meta.dir, "../bend-compiler.lock.json");

async function translate(source: string, structural = true) {
  const dir = mkdtempSync(join(tmpdir(), "b2r-gpu-"));
  try {
    const kernelPath = join(dir, "kernel.bend");
    writeFileSync(kernelPath, `import Base\n\n${source}\n`);
    const bundle = await loadVerifiedBendBundle({ compilerLockPath, kernelPath, structural });
    return extractIrModule(bundle, { structural });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

const gmark = "def gmark(+d: Nat) -> U32:\n  match d:\n    case 0n:\n      3\n    case 1n+p:\n      a b = gmark(p) gmark(p)\n      U32.add(a, b)\n";
const launch = "@unsafe\ndef launch(+d: Nat, +i: U32, +buf: Array<U32>) -> Array<U32>:\n  match d:\n    case 0n:\n      Array.set(U32, buf, i, 7)\n" +
  "    case 1n+p:\n      +k = U32.mul(i, 2)\n      l r = launch(p, k, buf) launch(p, U32.add(k, 1), buf)\n      Array.join(U32, l, r)\n";
/** A caller for each function, so that each is the function after a `!`. */
const marked = (calls: Readonly<Record<string, string>>) =>
  Object.entries(calls).map(([name, call]) => `def go.${name}${call.replace(`${name}(`, `${name}!(`)}`).join("\n");

describe("the kernels of a module", () => {
  test("makes one for each function after `!`, from the module before the cells", async () => {
    const ir = await translate(`${gmark}${launch}def twice(+n: Nat) -> U32:\n  x = gmark!(n)\n  y = gmark!(n)\n  U32.add(x, y)\n` +
      "def probe(+n: Nat) -> U32:\n  twice!(n)\ndef grid() -> Array<U32>:\n  launch!(2n, 0, Array.new(U32, 2n, 0))");
    const { kernels, refused } = gpuKernels(ir);
    expect(kernels.map((k) => k.fn).sort()).toEqual(["gmark", "launch", "twice"]);
    expect(refused).toEqual([]);
  });

  test("lays out the arguments, the answer and a task in words", async () => {
    const ir = await translate(`${gmark}${launch}type Stats is Data:\n  Stat0{}\n  Stats{sols: U32, nodes: U32}\n` +
      "type Both is Data:\n  Both{left: Stats, on: Bool, x: F32}\n" +
      "def keep(b: Both, s: Stats, n: Nat) -> Both:\n  b\n" +
      marked({ gmark: "(+n: Nat) -> U32:\n  gmark(n)", launch: "() -> Array<U32>:\n  launch(2n, 0, Array.new(U32, 2n, 0))", keep: "(b: Both, s: Stats, n: Nat) -> Both:\n  keep(b, s, n)" }));
    const layouts = new Map(gpuKernels(ir).kernels.map((k) => [k.fn, k.layout]));
    // A type with two constructors has a tag and the fields of the wider one; an array is where it starts and how long it is.
    expect(layouts.get("keep")).toMatchObject({ args: 5 + 3 + 1, answer: 5, task: 6 + 9, heap: false });
    expect(layouts.get("gmark")).toMatchObject({ args: 1, answer: 1, task: 7, heap: false });
    expect(layouts.get("launch")).toMatchObject({ args: 4, answer: 2, task: 10, heap: true });
    for (const { node, answer } of layouts.values()) expect(node).toBeGreaterThanOrEqual(Math.max(answer, 10));
  });

  test("binds the heap and its shadow only for a kernel with arrays", async () => {
    const { kernels } = gpuKernels(await translate(`${gmark}${launch}` +
      marked({ gmark: "(+n: Nat) -> U32:\n  gmark(n)", launch: "() -> Array<U32>:\n  launch(2n, 0, Array.new(U32, 2n, 0))" })));
    for (const k of kernels) {
      expect(k.wgsl).toContain("@compute @workgroup_size(64)\nfn step(");
      expect(k.wgsl).toContain("@compute @workgroup_size(1)\nfn reset(");
      expect([7, 8].map((binding) => k.wgsl.includes(`@binding(${binding})`))).toEqual([k.layout.heap, k.layout.heap]);
      expect(k.approximate).toBe(false);
    }
  });

  test("says that a kernel rounds only when it computes with F32", async () => {
    const { kernels } = gpuKernels(await translate("def half(x: F32) -> F32:\n  F32.mul(x, 0.5)\ndef bits(x: F32) -> U32:\n  F32.bits(x)\n" +
      marked({ half: "(x: F32) -> F32:\n  half(x)", bits: "(x: F32) -> U32:\n  bits(x)" })));
    expect(new Map(kernels.map((k) => [k.fn, k.approximate]))).toEqual(new Map([["half", true], ["bits", false]]));
  });

  test("refuses what a GPU cannot do, and names it", async () => {
    const ir = await translate("type Expr is Data:\n  Lit{v: U32}\n  Neg{a: Expr}\n" +
      "def eval(e: Expr) -> U32:\n  match e:\n    case Lit{v}:\n      v\n    case Neg{a}:\n      U32.sub(0, eval(a))\n" +
      "def wave(x: F32) -> F32:\n  F32.sin(x)\n" +
      "def old.fin(r: Array<U32> & U32) -> U32:\n  (b, x) = r\n  x\ndef old(buf: Array<U32>) -> U32:\n  old.fin(Array.atomic.add(buf, 0, 1))\n" +
      "def bump(buf: Array<U32>) -> Array<U32>:\n  Array.set.fin(U32, Array.atomic.add(buf, 0, 1))\n" +
      "def trade(buf: Array<U32>) -> Array<U32> & U32:\n  Array.atomic.cas(buf, 0, 1, 2)\n" +
      "def left(a: Array<U32>) -> U32:\n  match a:\n    case ALeaf{x}:\n      x\n    case ANode{xs, ys}:\n      left(xs)\n" +
      "def nest(a: Array<Array<U32>>) -> Array<Array<U32>>:\n  a\n" +
      marked({ eval: "(e: Expr) -> U32:\n  eval(e)", wave: "(x: F32) -> F32:\n  wave(x)", old: "(buf: Array<U32>) -> U32:\n  old(buf)",
        bump: "(buf: Array<U32>) -> Array<U32>:\n  bump(buf)", trade: "(buf: Array<U32>) -> Array<U32> & U32:\n  trade(buf)",
        left: "(a: Array<U32>) -> U32:\n  left(a)", nest: "(a: Array<Array<U32>>) -> Array<Array<U32>>:\n  nest(a)" }));
    const { kernels, refused } = gpuKernels(ir);
    expect(kernels.map((k) => k.fn)).toEqual(["bump"]);
    const reasons = new Map(refused.map((r) => [r.fn, r.reason]));
    expect(reasons.get("eval")).toContain("recursive type Expr");
    expect(reasons.get("wave")).toContain("F32.sin");
    expect(reasons.get("old")).toBe("it uses the old value of an atomic");
    expect(reasons.get("trade")).toContain("Array.atomic.cas");
    expect(reasons.get("left")).toContain("halves");
    expect(reasons.get("nest")).toContain("wider than one word");
    expect(refused).toHaveLength(6);
  });

  test("refuses a `!` whose call is gone, and a module that is not structural", async () => {
    const slow = "def slow(n: Nat) -> Nat:\n  Nat.add(n, 1n)\n";
    const lost = gpuKernels(await translate(`${slow}def apply(f: Nat -> Nat, x: Nat) -> Nat:\n  f(x)\ndef probe(n: Nat) -> Nat:\n  apply!(x => slow(x), n)`));
    expect([lost.kernels, lost.refused.map((r) => r.fn)]).toEqual([[], ["apply"]]);
    const plain = gpuKernels(await translate(`${slow}def probe(n: Nat) -> Nat:\n  slow!(n)`, false));
    expect([plain.kernels, plain.refused.map((r) => r.fn)]).toEqual([[], ["slow"]]);
    expect(plain.refused[0]!.reason).toContain("--structural");
  });

  test("finds a parameter that has the name of a definition", async () => {
    const ir = await translate("def st() -> U32:\n  7\ndef grow(st: U32) -> U32:\n  U32.add(st, 1)\n" +
      "def deep(st: Nat) -> U32:\n  match st:\n    case 0n:\n      0\n    case 1n+p:\n      U32.add(1, deep(p))\n" +
      "def probe(n: Nat) -> U32:\n  U32.add(grow!(st()), deep!(n))");
    // The body says st_2 or the like, and the parameter is still called st.
    for (const fn of ["grow", "deep"]) expect(ir.defByName.get(fn)!.params[0]!.rustName).not.toBe("st");
    const { kernels, refused } = gpuKernels(ir);
    expect([kernels.map((k) => k.fn).sort(), refused]).toEqual([["deep", "grow"], []]);
  });

  test("makes segments of a function whose copies would be too large", async () => {
    const nest = (n: number, leaf: string, wrap: (inner: string) => string) => Array.from({ length: n }).reduce<string>((inner) => wrap(inner), leaf);
    const mid = `def mid(+x: U32) -> U32:\n  ${nest(30, "x", (inner) => `U32.add(x, ${inner})`)}\n`;
    const wide = (calls: number) => `${mid}def wide(+x: U32) -> U32:\n  ${nest(calls - 1, "mid(x)", (inner) => `U32.or(mid(x), ${inner})`)}\ndef probe(x: U32) -> U32:\n  wide!(x)`;
    const flat = async (calls: number) => {
      const { defs } = planKernel(await translate(wide(calls)), "wide");
      return [defs.get("mid")!.flat, defs.get("wide")!.flat];
    };
    expect([await flat(2), await flat(16)]).toEqual([[true, true], [false, false]]);
  });

  test("runs as a function what recurses only by its last call, and as segments what needs a stack", async () => {
    const ir = await translate(`${gmark}def count(+n: Nat, +a: U32) -> U32:\n  match n:\n    case 0n:\n      a\n    case 1n+p:\n      count(p, U32.add(a, 1))\n` +
      "def deep(n: Nat) -> U32:\n  match n:\n    case 0n:\n      0\n    case 1n+p:\n      U32.add(1, deep(p))\n" +
      "def all(+n: Nat) -> U32:\n  U32.add(count(n, 0), U32.add(deep(n), gmark(n)))\ndef probe(+n: Nat) -> U32:\n  all!(n)");
    const { defs } = planKernel(ir, "all");
    const shape = (name: string) => [defs.get(name)!.flat, defs.get(name)!.loops];
    expect([shape("count"), shape("deep"), shape("gmark"), shape("all")]).toEqual([[true, true], [false, false], [false, false], [false, false]]);
  });
});

describe("the parts of a kernel", () => {
  const call = (fn: string, ...args: IrExpr[]): IrExpr => ({ kind: "Call", fn, args });
  const name = (x: string): IrExpr => ({ kind: "Var", name: x });

  test("drops a let that nothing uses, and with it the only use of another", () => {
    const body = call("g", name("kept"));
    const lets: IrExpr = { kind: "Let", bindings: [{ name: "a", value: call("write") }, { name: "kept", value: call("f") }, { name: "b", value: call("h", name("a")) }], body };
    expect(prune(lets)).toEqual({ kind: "Let", bindings: [{ name: "kept", value: call("f") }], body });
    expect(prune({ kind: "Let", bindings: [{ name: "a", value: call("write") }], body: { kind: "U32Lit", value: 3 } })).toEqual({ kind: "U32Lit", value: 3 });
  });

  test("has one NaN, as the words from wasm do", () => {
    expect([0x7fc00001, 0xffc00000, 0x7f800001, 0x7f800000, 0xff800000, 0x3f800000].map(canonical))
      .toEqual([0x7fc00000, 0x7fc00000, 0x7fc00000, 0x7f800000, 0xff800000, 0x3f800000]);
  });
});
