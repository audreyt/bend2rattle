import { describe, expect, test } from "bun:test";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { gpuKernels } from "./gpu.ts";
import { planKernel } from "./gpu_plan.ts";
import { canonical, primitive } from "./gpu_prims.ts";
import { prune } from "./gpu_terms.ts";
import { extractIrModule, type IrExpr } from "./ir.ts";
import { loadVerifiedBendBundle } from "./loader.ts";
import { runtimeName } from "./names.ts";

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
    // A type with two constructors has a tag and the fields of the wider one; a Nat is two words; an array is where it starts and how long it is.
    expect(layouts.get("keep")).toMatchObject({ args: 5 + 3 + 2, answer: 5, task: 6 + 10, heap: false });
    expect(layouts.get("gmark")).toMatchObject({ args: 2, answer: 1, task: 8, heap: false });
    expect(layouts.get("launch")).toMatchObject({ args: 5, answer: 2, task: 11, heap: true });
    for (const { node, answer } of layouts.values()) expect(node).toBeGreaterThanOrEqual(Math.max(answer, 10));
  });

  test("binds the heap and shadow for arrays but not for scalar values", async () => {
    const { kernels } = gpuKernels(await translate(`${gmark}${launch}` +
      marked({ gmark: "(+n: Nat) -> U32:\n  gmark(n)", launch: "() -> Array<U32>:\n  launch(2n, 0, Array.new(U32, 2n, 0))" })));
    for (const k of kernels) {
      expect(k.wgsl).toContain("@compute @workgroup_size(64)\nfn step(");
      expect(k.wgsl).toContain("@compute @workgroup_size(1)\nfn reset(");
      expect([7, 8].map((binding) => k.wgsl.includes(`@binding(${binding})`))).toEqual([k.layout.heap, k.layout.heap]);
      expect(k.approximate).toBe(false);
    }
  });

  test("carries both words in a list of Nat but refuses two-word array items", async () => {
    const ir = await translate(`def total(xs: List<&2, Nat>, acc: Nat) -> Nat:
  match xs:
    case Nil{}: acc
    case x <> rest: total(rest, Nat.add(acc, x))

def sum_list(xs: List<&2, Nat>) -> Nat:
  total!(xs, 0n)

def keep(a: Array<Nat>) -> Array<Nat>:
  a

def copy_array(a: Array<Nat>) -> Array<Nat>:
  keep!(a)`);
    const { kernels, refused } = gpuKernels(ir);
    expect(kernels.map((k) => k.fn)).toEqual(["total"]);
    expect(kernels[0]?.layout).toMatchObject({ args: 3, answer: 2, heap: true, heapOut: false, shadow: false });
    expect(kernels[0]?.wgsl).toMatch(/n_add\(\w+, \w+, \w+, \w+\)/);
    expect(refused).toEqual([{ fn: "keep", reason: expect.stringContaining("wider than one word") }]);
  });

  test("emits the high word of a Nat divisor and guards overflow", async () => {
    const { kernels, refused } = gpuKernels(await translate(
      "def quotient(n: Nat, d: Nat) -> Nat:\n  Nat.div(Nat.mul(n, 3n), d)\n" +
      marked({ quotient: "(n: Nat, d: Nat) -> Nat:\n  quotient(n, d)" })));
    expect(refused).toEqual([]);
    const [kernel] = kernels;
    expect(kernel?.layout).toMatchObject({ args: 4, answer: 2, heap: false });
    expect(kernel?.wgsl).toContain("fn n_divmod(");
    expect(kernel?.wgsl).toMatch(/n_div\([^,\n]+, [^,\n]+, a\d+, a\d+\)/);
    expect(kernel?.wgsl).toContain("if (hi < hi0) { fail(1u); }");
  });

  test("says that a kernel rounds only when it computes with F32", async () => {
    const { kernels } = gpuKernels(await translate("def half(x: F32) -> F32:\n  F32.mul(x, 0.5)\ndef wave(x: F32) -> F32:\n  F32.sin(x)\ndef bits(x: F32) -> U32:\n  F32.bits(x)\n" +
      marked({ half: "(x: F32) -> F32:\n  half(x)", wave: "(x: F32) -> F32:\n  wave(x)", bits: "(x: F32) -> U32:\n  bits(x)" })));
    expect(new Map(kernels.map((k) => [k.fn, k.approximate]))).toEqual(new Map([["half", true], ["wave", true], ["bits", false]]));
    expect(kernels.find((k) => k.fn === "wave")!.wgsl).toContain("fn f_sin(");
    expect(kernels.find((k) => k.fn === "half")!.wgsl).not.toContain("fn f_sin(");
  });

  test("refuses what a GPU cannot do, and names it", async () => {
    const ir = await translate("def old.fin(r: Array<U32> & U32) -> U32:\n  (b, x) = r\n  x\ndef old(buf: Array<U32>) -> U32:\n  old.fin(Array.atomic.add(buf, 0, 1))\n" +
      "def bump(buf: Array<U32>) -> Array<U32>:\n  Array.set.fin(U32, Array.atomic.add(buf, 0, 1))\n" +
      "def trade(buf: Array<U32>) -> Array<U32> & U32:\n  Array.atomic.cas(buf, 0, 1, 2)\n" +
      "def left(a: Array<U32>) -> U32:\n  match a:\n    case ALeaf{x}:\n      x\n    case ANode{xs, ys}:\n      left(xs)\n" +
      "def nest(a: Array<Array<U32>>) -> Array<Array<U32>>:\n  a\n" +
      marked({ old: "(buf: Array<U32>) -> U32:\n  old(buf)",
        bump: "(buf: Array<U32>) -> Array<U32>:\n  bump(buf)", trade: "(buf: Array<U32>) -> Array<U32> & U32:\n  trade(buf)",
        left: "(a: Array<U32>) -> U32:\n  left(a)", nest: "(a: Array<Array<U32>>) -> Array<Array<U32>>:\n  nest(a)" }));
    const { kernels, refused } = gpuKernels(ir);
    expect(kernels.map((k) => k.fn)).toEqual(["bump"]);
    const reasons = new Map(refused.map((r) => [r.fn, r.reason]));
    expect(reasons.get("old")).toBe("it uses the old value of an atomic");
    expect(reasons.get("trade")).toContain("Array.atomic.cas");
    expect(reasons.get("left")).toContain("halves");
    expect(reasons.get("nest")).toContain("wider than one word");
    expect(refused).toHaveLength(4);
  });

  test("reads the tree tag on every turn of a resumable tail loop", async () => {
    const ir = await translate(`type Tree is Data:
  Leaf{value: Nat}
  Branch{left: Tree, right: Tree}

def first(t: Tree) -> Nat:
  match t:
    case Leaf{v}: v
    case Branch{l, _}: first(l)

def probe(t: Tree) -> Nat:
  first!(t)`);
    const { kernels, refused } = gpuKernels(ir);
    expect(refused).toEqual([]);
    const [kernel] = kernels;
    expect(kernel?.layout).toMatchObject({ args: 1, answer: 2, heap: true, heapOut: false, shadow: false });
    const loop = kernel?.wgsl.split("ran_loop = true;")[1]?.split("fn run()")[0];
    expect(loop).toMatch(/loop \{\s*let (\w+) = heap_get\(\w+\);\s*if \(\1 == 0u\)/);
    expect(kernel?.wgsl).not.toMatch(/loc_have|f_fma_exact/);
  });

  test("runs recursive types in the GPU heap, including mutual cycles and arrays of recursive values", async () => {
    const ir = await translate("type Expr is Data:\n  Lit{v: U32}\n  Neg{a: Expr}\n" +
      "type Even is Data:\n  EZ{}\n  ES{o: Odd}\n" +
      "type Odd is Data:\n  OS{e: Even}\n" +
      "def eval(e: Expr) -> U32:\n  match e:\n    case Lit{v}:\n      v\n    case Neg{a}:\n      U32.sub(0, eval(a))\n" +
      "def mk_expr(v: U32) -> Expr:\n  Neg{Lit{v}}\n" +
      "def bump_even(e: Even) -> Even:\n  ES{OS{e}}\n" +
      "def put_expr(a: Array<Expr>, v: U32) -> Array<Expr>:\n  Array.set(Expr, a, 0, Lit{v})\n" +
      marked({ eval: "(e: Expr) -> U32:\n  eval(e)", mk_expr: "(v: U32) -> Expr:\n  mk_expr(v)",
        bump_even: "(e: Even) -> Even:\n  bump_even(e)", put_expr: "(a: Array<Expr>, v: U32) -> Array<Expr>:\n  put_expr(a, v)" }));
    const { kernels, refused } = gpuKernels(ir);
    expect(refused).toEqual([]);
    const layouts = new Map(kernels.map((k) => [k.fn, k.layout]));
    expect(layouts.get("eval")).toMatchObject({ args: 1, answer: 1, heap: true, heapOut: false, shadow: false });
    expect(layouts.get("mk_expr")).toMatchObject({ args: 1, answer: 1, heap: true, heapOut: true, shadow: false });
    expect(layouts.get("bump_even")).toMatchObject({ args: 1, answer: 1, heap: true, heapOut: true, shadow: false });
    expect(layouts.get("put_expr")).toMatchObject({ args: 3, answer: 2, heap: true, heapOut: true, shadow: true });
  });

  test("runs dependent unions and known closures on the GPU, and refuses unknown host functions", async () => {
    const ir = await translate("def Pick(b: Bool) -> Data:\n  match b:\n    case True{}:\n      U32\n    case False{}:\n      Bool\n" +
      "def read_pick(b: Bool, v: Pick(b)) -> U32:\n  match b:\n    case True{}:\n      v\n    case False{}:\n      Bool.to_u32(v)\n" +
      "def addk(a: U32, b: U32) -> U32:\n  U32.add(a, b)\n" +
      "def run_fs(fs: List<&1, U32 -> U32>, x: U32) -> U32:\n  match fs:\n    case Nil{}:\n      x\n    case f <> r:\n      run_fs(r, f(x))\n" +
      "def use_pick(x: U32) -> U32:\n  read_pick!(True{}, x)\n" +
      "def use_fs(k: U32, x: U32) -> U32:\n  run_fs!([addk(k), y => U32.mul(y, 3)], x)\n");
    const { kernels, refused } = gpuKernels(ir);
    expect(refused).toEqual([]);
    expect(kernels.map((k) => k.fn).sort()).toEqual(["read_pick", "run_fs"]);
    // An unknown function parameter with no known closures is still refused.
    const unknown = await translate("def ext(fs: List<&1, U32 -> U32>, x: U32) -> U32:\n  match fs:\n    case Nil{}:\n      x\n    case f <> r:\n      ext(r, f(x))\n" +
      "def go(fs: List<&1, U32 -> U32>, x: U32) -> U32:\n  ext!(fs, x)\n");
    expect(gpuKernels(unknown).kernels).toEqual([]);
    expect(gpuKernels(unknown).refused[0]!.reason).toContain("function");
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
    const { kernels } = gpuKernels(ir);
    const wgsl = kernels[0]!.wgsl;
    expect(wgsl).toContain("fn pause()");
    expect(wgsl).toContain("const YIELD = 0xfffffffeu;");
    expect(wgsl).toContain("if (pc == HALT || dead || (!returning && steps >= limit) || tick()) { break; }");
    const loopTick = wgsl.slice(wgsl.indexOf("fn loop_tick()"), wgsl.indexOf("fn push("));
    expect(loopTick).toContain("steps >= stop_at");
    expect(loopTick).not.toContain("atomicLoad");
  });

  test("never collides with writer names in WGSL planning or codegen", async () => {
    const ir = await translate(
      "def sum_gpu(+b2r_gpu0: U32, n: Nat) -> U32:\n  match n:\n    case 0n: b2r_gpu0\n    case 1n+p: U32.add(sum_gpu(b2r_gpu0, p), b2r_gpu0)\n" +
      "def wgsl_names(+P: U32, +S: U32, +ctl: U32, +tin: U32, +tout: U32, +ain: U32, +aout: U32, +nodes: U32, +heap: U32, +shadow: U32, +pc: U32, +fp: U32, +sp: U32, +steps: U32, +limit: U32, +stop_at: U32, +dead: U32, +returning: U32, +forking: U32, +cur: U32, +y_node: U32, +y_cap: U32, +kid_gen: U32, +t_parent: U32, +t_slot: U32, +t_id: U32, +t_gen: U32, +t_solo: U32, +t_width: U32, +ret: U32, +loc_at: U32, +loc_sz: U32, +loc_live: U32, +loc_have: U32, +loc_in: U32, +b2r_gpu0: U32, +b2r_gpu1: U32, +def0: U32, +s0: U32, +t0: U32, +v0: U32, +a0: U32, +r0: U32, +m0: U32, +n0: U32, +k0: U32) -> U32:\n" +
      "  U32.add(U32.add(U32.add(P, S), U32.add(ctl, tin)), U32.add(U32.add(tout, ain), U32.add(aout, U32.add(nodes, U32.add(heap, U32.add(shadow, U32.add(pc, U32.add(fp, U32.add(sp, U32.add(steps, U32.add(limit, U32.add(stop_at, U32.add(dead, U32.add(returning, U32.add(forking, U32.add(cur, U32.add(y_node, U32.add(y_cap, U32.add(kid_gen, U32.add(t_parent, U32.add(t_slot, U32.add(t_id, U32.add(t_gen, U32.add(t_solo, U32.add(t_width, U32.add(ret, U32.add(loc_at, U32.add(loc_sz, U32.add(loc_live, U32.add(loc_have, U32.add(loc_in, U32.add(b2r_gpu0, U32.add(b2r_gpu1, U32.add(def0, U32.add(s0, U32.add(t0, U32.add(v0, U32.add(a0, U32.add(r0, U32.add(m0, U32.add(n0, k0)))))))))))))))))))))))))))))))))))))))))\n" +
      "def step(+x: U32) -> U32:\n  U32.add(x, 1)\n" +
      "def pause(+x: U32) -> U32:\n  U32.add(x, 2)\n" +
      "def run(+x: U32) -> U32:\n  U32.add(step(x), pause(x))\n" +
      "def probe(+x: U32, n: Nat) -> U32:\n  U32.add(sum_gpu!(x, n), U32.add(run!(x), wgsl_names!(x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x)))");
    const plan = planKernel(ir, "sum_gpu");
    const param = plan.root.def.params[0]!.rustName;
    expect(param).toBe("b_b2r_gpu0");
    // Synthetic let bindings in named() use runtimeName and never share a name with the parameter.
    const bodyText = JSON.stringify(plan.root.body);
    expect(bodyText).toContain('"bindings":[{"name":"b2r_gpu0 runtime"');
    expect(bodyText).toContain('{"kind":"Var","name":"b_b2r_gpu0"}');
    const { kernels, refused } = gpuKernels(ir);
    expect(refused).toEqual([]);
    expect(kernels.map((k) => k.fn).sort()).toEqual(["run", "sum_gpu", "wgsl_names"]);
  });

  test("packs flat parameters past 255 words into one array, and refuses what exceeds WGSL or stack limits", async () => {
    const types = "type W8 is Data:\n  W8{a0: U32, a1: U32, a2: U32, a3: U32, a4: U32, a5: U32, a6: U32, a7: U32}\n" +
      "type W32 is Data:\n  W32{b0: W8, b1: W8, b2: W8, b3: W8}\n" +
      "type W128 is Data:\n  W128{c0: W32, c1: W32, c2: W32, c3: W32}\n" +
      "type W512 is Data:\n  W512{d0: W128, d1: W128, d2: W128, d3: W128}\n" +
      "type W2048 is Data:\n  W2048{e0: W512, e1: W512, e2: W512, e3: W512}\n" +
      "type W4096 is Data:\n  W4096{f0: W2048, f1: W2048}\n" +
      "type W16384 is Data:\n  W16384{g0: W4096, g1: W4096, g2: W4096, g3: W4096}\n";
    const mks = "def mk8(+x: U32) -> W8:\n  W8{x, x, x, x, x, x, x, x}\n" +
      "def mk32(+x: U32) -> W32:\n  W32{mk8(x), mk8(x), mk8(x), mk8(x)}\n" +
      "def mk128(+x: U32) -> W128:\n  W128{mk32(x), mk32(x), mk32(x), mk32(x)}\n" +
      "def mk512(+x: U32) -> W512:\n  W512{mk128(x), mk128(x), mk128(x), mk128(x)}\n" +
      "def mk2048(+x: U32) -> W2048:\n  W2048{mk512(x), mk512(x), mk512(x), mk512(x)}\n" +
      "def mk4096(+x: U32) -> W4096:\n  W4096{mk2048(x), mk2048(x)}\n";
    const ir = await translate(types + mks +
      "def first256(a: W128, b: W128) -> U32:\n  match a:\n    case W128{W32{W8{x, _, _, _, _, _, _, _}, _, _, _}, _, _, _}:\n      match b:\n        case W128{W32{W8{y, _, _, _, _, _, _, _}, _, _, _}, _, _, _}:\n          U32.add(x, y)\n" +
      "def ok(+x: U32) -> U32:\n  first256(mk128(x), mk128(1))\n" +
      "def deep_entry(a: W512, b: W512) -> U32:\n  0\n" +
      "def too_many(a: W4096, b: W4096, c: U32) -> U32:\n  c\n" +
      "def call_many(+x: U32) -> U32:\n  too_many(mk4096(x), mk4096(1), x)\n" +
      "def huge_val(a: W16384) -> U32:\n  0\n" +
      marked({ ok: "(+x: U32) -> U32:\n  ok(x)", deep_entry: "(a: W512, b: W512) -> U32:\n  deep_entry(a, b)",
        call_many: "(+x: U32) -> U32:\n  call_many(x)", huge_val: "(a: W16384) -> U32:\n  huge_val(a)" }));
    const { kernels, refused } = gpuKernels(ir);
    expect(kernels.map((k) => k.fn)).toEqual(["ok"]);
    expect(kernels[0]!.wgsl).toContain("array<u32, 256>");
    const reasons = new Map(refused.map((r) => [r.fn, r.reason]));
    expect(reasons.get("deep_entry")).toContain("stack");
    expect(reasons.get("call_many")).toContain("8193 words");
    expect(reasons.get("huge_val")).toContain("16384 words");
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
    const strict: IrExpr = { kind: "Let", strict: true, bindings: [{ name: "a", value: call("write") }], body: { kind: "U32Lit", value: 3 } };
    expect(prune(strict)).toEqual(strict);
    const par: IrExpr = { kind: "Let", parallel: true, bindings: [{ name: "a", value: call("w1") }, { name: "b", value: call("w2", name("a")) }], body: name("b") };
    expect(prune(par)).toEqual({ kind: "Let", parallel: true, bindings: [{ name: "b", value: call("w2", name("a")) }], body: name("b") });
  });

  test("evaluates Bool.pick strictly in WGSL across flat, loop, and suspending kernels", async () => {
    const ir = await translate(
      "def read0(p: Array<U32> & U32) -> U32:\n  (_, v) = p\n  v\n" +
      "def set_rec(n: Nat, a: Array<U32>, v: U32) -> Array<U32>:\n  match n:\n    case 0n: Array.set(U32, a, 0, v)\n    case 1n+p: set_rec(p, a, v)\n" +
      "@unsafe\ndef pick_flat(p: Array<U32> & Array<U32>, c: Bool) -> U32:\n  (+a1, a2) = p\n" +
      "  a1b = Bool.pick(Array<U32>, c, Array.set(U32, a1, 0, 111), Array.set(U32, a1, 0, 222))\n  read0(Array.get(U32, Array.join(U32, a1b, a2), 0))\n" +
      "@unsafe\ndef pick_susp(p: Array<U32> & Array<U32>, c: Bool, +n: Nat) -> U32:\n  (+a1, a2) = p\n" +
      "  a1b = Bool.pick(Array<U32>, c, set_rec(n, a1, 111), set_rec(n, a1, 222))\n  read0(Array.get(U32, Array.join(U32, a1b, a2), 0))\n" +
      "def k_flat(a: Array<U32>, c: Bool) -> U32:\n  pick_flat(Array.fork(U32, a), c)\n" +
      "def k_susp(a: Array<U32>, c: Bool, +n: Nat) -> U32:\n  pick_susp(Array.fork(U32, a), c, n)\n" +
      marked({ k_flat: "(a: Array<U32>, c: Bool) -> U32:\n  k_flat(a, c)", k_susp: "(a: Array<U32>, c: Bool, +n: Nat) -> U32:\n  k_susp(a, c, n)" }));
    const { kernels, refused } = gpuKernels(ir);
    expect(refused).toEqual([]);
    const byName = new Map(kernels.map((k) => [k.fn, k.wgsl]));
    const fnText = (wgsl: string, marker: string) => {
      const at = wgsl.indexOf(marker);
      return wgsl.slice(at, wgsl.indexOf("\n}\n", at));
    };
    const flatBody = fnText(byName.get("k_flat")!, "// pick_flat");
    expect(flatBody).toContain("select(");
    expect(flatBody.indexOf("111u")).toBeLessThan(flatBody.indexOf("222u"));
    expect(flatBody.indexOf("222u")).toBeLessThan(flatBody.indexOf("select("));
    expect(flatBody).not.toContain("} else {");
    const suspWgsl = byName.get("k_susp")!;
    const suspSegs = suspWgsl.slice(suspWgsl.indexOf("fn s1()"), suspWgsl.indexOf("fn run()"));
    expect(suspSegs).toContain("select(");
  });

  test("has one NaN, as the words from wasm do", () => {
    expect([0x7fc00001, 0xffc00000, 0x7f800001, 0x7f800000, 0xff800000, 0x3f800000].map(canonical))
      .toEqual([0x7fc00000, 0x7fc00000, 0x7fc00000, 0x7f800000, 0xff800000, 0x3f800000]);
  });

  test("only the private bit constructor can turn a word into a canonical F32", () => {
    expect(primitive(runtimeName("F32.of_bits"), ["bits"])).toBe("f_fix(bits)");
    expect(() => primitive("F32.of_bits", ["bits"])).toThrow("it uses F32.of_bits, which a GPU does not round as Bend does");
    expect(() => primitive("constructor", [])).toThrow("it uses constructor, which is not an operation on words");
  });

  test("gates FMA refinement on a runtime probe from uniform words", async () => {
    const { kernels } = gpuKernels(await translate("def root(x: F32) -> F32:\n  F32.sqrt(x)\n" + marked({ root: "(x: F32) -> F32:\n  root(x)" })));
    const { wgsl } = kernels[0]!;
    expect(wgsl.match(/struct Params \{ ([^\n]+) \}/)?.[1]?.split(", ").map((field) => field.split(":")[0])).toEqual([
      "want", "taskCap", "nodeCap", "heapCap", "stepCap", "slice", "stopYield", "work", "zero0", "zero1", "zero2", "zero3",
    ]);
    expect(wgsl.match(/fn f_fix\(/g)).toHaveLength(1);
    expect(wgsl).toContain("f_exact = f_fma_exact();");
    expect(wgsl).toContain("^ P.zero0)");
    expect(wgsl).toContain("(f_exact |");
  });
});
