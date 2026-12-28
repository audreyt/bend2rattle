// Build a module with --wasm and call it from JavaScript. This needs rustc and its
// wasm32-unknown-unknown target. differential.ts --wasm compares answers with Bend;
// here is what those inputs do not reach.
import { afterAll, beforeAll, expect, test } from "bun:test";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

const SOURCE = `import Base

def square(+n: Nat) -> Nat:
  Nat.mul(n, n)

def same(xs: List<&2, Nat>) -> List<&2, Nat>:
  xs

def join(xs: List<&2, Nat>, ys: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      ys
    case x <> rest:
      x <> join(rest, ys)

def echo(s: String) -> String:
  s

def lopsided(a: Array<Nat>) -> Array<Nat>:
  ANode{ALeaf{1n}, a}

def second(r: Array<Nat> & Nat) -> Nat:
  (a, x) = r
  x

def beside(a: Array<Nat>, +i: U32) -> Nat:
  second(Array.get(Nat, ANode{ALeaf{1n}, a}, i))

def put(a: Array<Nat>, +i: U32, v: Nat) -> Array<Nat>:
  Array.set(Nat, a, i, v)

def add3(a: U32, b: U32, c: U32) -> U32:
  (a + b + c : U32)

def spin(+n: Nat, +i: U32, a: Array<U32>) -> Array<U32>:
  match n:
    case 0n:
      Array.set(U32, a, i, i)
    case 1n+p:
      spin(p, U32.inc(i), Array.set(U32, a, i, i))

def count_down(+n: Nat, +acc: Nat) -> Nat:
  match n:
    case 0n:
      acc
    case 1n+p:
      count_down(p, Nat.add(acc, 1n))
`;

// Two names for one array, so that it lives in the store of blocks: n writes through one, then n reads.
const SHARED = `import Base

def bump(+n: Nat, +i: U32, p: Array<U32> & Array<U32>) -> Array<U32>:
  match n:
    case 0n:
      (x, y) = p
      Array.join(U32, x, y)
    case 1n+q:
      (x, y) = p
      bump(q, U32.inc(i), (Array.set(U32, x, i, U32.mul(i, 3)), y))

def total(+n: Nat, +i: U32, acc: U32, w: Array<U32> & U32) -> U32:
  match n:
    case 0n:
      (b, v) = w
      U32.add(acc, v)
    case 1n+p:
      (b, v) = w
      total(p, U32.inc(i), U32.add(acc, v), Array.get(U32, b, i))

def run(+d: Nat, +n: Nat) -> U32:
  total(n, 0, 0, (bump(n, 0, Array.fork(U32, Array.new(U32, d, 0))), 0))
`;

type List = { readonly $: "Nil" } | { readonly $: "Con"; readonly head: number; readonly tail: List };
interface Module {
  readonly square: (n: number) => number;
  readonly same: (xs: unknown) => List;
  readonly join: (xs: List, ys: List) => List;
  readonly echo: (s: string) => string;
  readonly lopsided: (a: readonly number[]) => readonly number[];
  readonly beside: (a: readonly number[], i: number) => number;
  readonly put: (a: readonly number[], i: number, v: number) => readonly number[];
  readonly add3: (a: number, b: number, c?: number) => unknown;
  readonly spin: (n: number, i: number, a: readonly number[]) => readonly number[];
  readonly count_down: (n: number, acc: number) => number;
}

const numbers = (length: number): List => {
  let list: List = { $: "Nil" };
  for (let i = 0; i < length; i++) list = { $: "Con", head: i, tail: list };
  return list;
};

const dir = mkdtempSync(join(tmpdir(), "b2r-wasm-"));
const translate = async (out: string, env: Record<string, string> = {}, more: readonly string[] = [], kernel = "kernel.bend") => {
  const child = Bun.spawn([process.execPath, join(import.meta.dir, "../src/cli.ts"), "--structural", "--wasm",
    "--kernel", join(dir, kernel), "--out", join(dir, out), ...more],
  { env: { ...process.env, ...env }, stdin: "ignore", stdout: "pipe", stderr: "pipe" });
  const [errors, code] = await Promise.all([new Response(child.stderr).text(), child.exited]);
  return { code, errors };
};
let K: Module;

beforeAll(async () => {
  writeFileSync(join(dir, "kernel.bend"), SOURCE);
  const { code, errors } = await translate("built");
  if (code !== 0) throw new Error(errors);
  K = (await import(join(dir, "built/wasm/index.js"))).default;
}, 60_000);
afterAll(() => rmSync(dir, { recursive: true, force: true }));

test("retained lists advance in isolation and close on a trap, not an invalid JS argument", async () => {
  const { retain } = await import(join(dir, "built/wasm/index.js"));
  const left = retain.same(numbers(2));
  const right = retain.same(numbers(3));
  const first = left.snapshot();
  left.step.join(numbers(3));
  expect(first).toEqual(numbers(2));
  expect(left.snapshot()).toEqual(K.join(numbers(2), numbers(3)));
  expect(left.read.same()).toEqual(left.snapshot());
  expect(() => left.step.join({ $: "Con", head: -1, tail: numbers(2) })).toThrow(/Nat/);
  expect(left.snapshot()).toEqual(K.join(numbers(2), numbers(3)));
  left.close();
  expect(() => left.snapshot()).toThrow(/closed/);
  const deep = retain.same(numbers(300_000));
  expect(() => deep.step.join(numbers(1))).toThrow();
  expect(() => deep.read.same()).toThrow(/closed/);
  expect(right.snapshot()).toEqual(numbers(3));
  right.close();
}, 30_000);

test("stops at a product above 2^64 instead of giving a wrong one, and then goes on", () => {
  expect(() => K.square(2 ** 40)).toThrow("square stopped");
  expect(K.square(12)).toBe(144);
});

test("goes on after recursions that were too deep", () => {
  // Each leaves the stack pointer where it stopped, so a second or third would break the instance for good.
  for (let i = 0; i < 5; i++) expect(() => K.join(numbers(300_000), numbers(1))).toThrow("join stopped");
  expect(K.join(numbers(1), numbers(1))).toEqual({ $: "Con", head: 0, tail: numbers(1) });
});

test("turns tail self-calls into loops so deep tail recursion does not overflow the stack", () => {
  expect(K.spin(100_000, 0, [0, 0, 0, 0])).toEqual([100_000, 99_997, 99_998, 99_999]);
  expect(K.count_down(100_000, 0)).toBe(100_000);
});

test("carries a Nat that needs more than 32 bits", () => {
  const list: List = { $: "Con", head: 2 ** 53 - 1, tail: { $: "Nil" } };
  expect(K.same(list)).toEqual(list);
});

test("refuses an answer that a JavaScript number cannot hold", () => {
  expect(() => K.square(2 ** 27 + 1)).toThrow(RangeError);
});

test("carries a list that is longer than the stack is deep", () => {
  const length = 300_000;
  let seen = 0;
  for (let rest = K.same(numbers(length)); rest.$ === "Con"; rest = rest.tail) {
    if (rest.head !== length - 1 - seen) throw new Error(`item ${seen} is ${rest.head}`);
    seen++;
  }
  expect(seen).toBe(length);
});

test("replaces half a surrogate pair, as Bend does", () => {
  expect(K.echo("水\ud800🦀")).toBe("水\ufffd🦀");
});

test("refuses an array that is no longer divided in halves", () => {
  expect(K.lopsided([2])).toEqual([1, 2]);
  expect(() => K.lopsided([2, 3])).toThrow("halves differ");
  expect(() => K.lopsided([2, 3, 4])).toThrow(TypeError);
});

test("reads an array of unequal halves as the tree that it is", () => {
  // Over [2, 3] the size is that of the left side, 2. So index 1 goes right, and right again.
  expect([0, 1, 2, 3].map((i) => K.beside([2, 3], i))).toEqual([1, 3, 1, 3]);
  expect([0, 1].map((i) => K.beside([2], i))).toEqual([1, 2]);
});

test("writes into a large array, at an index past its end as well", () => {
  const items = Array.from({ length: 4096 }, (_, i) => i);
  expect(K.put(items, 5, 7)).toEqual(items.with(5, 7));
  expect(K.put(items, 4097, 7)).toEqual(items.with(1, 7));
  expect(K.put([9], 12, 7)).toEqual([7]);
});

test("changes a shared array where it is, without a copy", async () => {
  writeFileSync(join(dir, "shared.bend"), SHARED);
  expect(await translate("shared", {}, [], "shared.bend")).toEqual({ code: 0, errors: "" });
  const call = /"name":"run","call":(\d+)/.exec(readFileSync(join(dir, "shared/wasm/index.js"), "utf8"))?.[1];
  const { instance } = await WebAssembly.instantiate(readFileSync(join(dir, "shared/wasm/index.wasm")));
  const wasm = instance.exports as Record<string, (n?: number) => number> & { readonly memory: WebAssembly.Memory };
  // index.js does not show the memory, so pass the two Nats as it would: 2^20 items, 1000 writes and reads.
  const at = wasm.b2r_room!(4) >>> 0;
  new Uint32Array(wasm.memory.buffer, at, 4).set([20, 0, 1000, 0]);
  expect(wasm[`b2r_call${call}`]!()).toBe(1);
  expect(new Uint32Array(wasm.memory.buffer, wasm.b2r_answer!() >>> 0, 1)[0]).toBe(3 * (999 * 1000) / 2);
  // The block is 4 MiB, and memory never shrinks. A second block at any time would show.
  expect(wasm.memory.buffer.byteLength).toBeLessThan(8 * 2 ** 20);
}, 60_000);

test("refuses a value of another type", () => {
  expect(() => K.same({ $: "Cons", head: 1, tail: { $: "Nil" } })).toThrow("expected ListNat (Nil, Con)");
  expect(() => K.same({ $: "Con", head: -1, tail: { $: "Nil" } })).toThrow("expected a Nat");
});

test("takes arguments some at a time", () => {
  const rest = K.add3(1, 2);
  if (typeof rest !== "function") throw new Error("not a function");
  expect(rest(3)).toBe(6);
});

test("writes nothing without a Rust compiler", async () => {
  const { code, errors } = await translate("none", { RUSTC: join(dir, "no-rustc") });
  expect(code).toBe(1);
  expect(errors).toContain("rustup");
  expect(existsSync(join(dir, "none"))).toBe(false);
});

test("--check compares the sources without compiling them", async () => {
  expect(await translate("built", { RUSTC: join(dir, "no-rustc") }, ["--check"])).toEqual({ code: 0, errors: "" });
  writeFileSync(join(dir, "built/wasm/index.js"), "");
  expect((await translate("built", {}, ["--check"])).errors).toContain("wasm/index.js");
});

test("compiles and runs user functions, types, and locals named after Rust and glue internals", async () => {
  const source = `import Base

type Later is Data:
  Later{x: U32}
type Async is Data:
  Async{x: U32}
type GpuOptions is Data:
  GpuOptions{x: U32}
type Promise is Data:
  Promise{x: U32}
type AbortSignal is Data:
  AbortSignal{x: U32}
type Shelf is Data:
  Shelf{x: U32}
type Place is Data:
  Place{x: U32}
type Wire is Data:
  Wire{x: U32}
type Flat is Data:
  Flat{x: U32}
type Words is Data:
  Words{x: U32}

def wants(+b2r_gpu0: U32, +b2r_local0: U32, +b2r_v: U32, +b2r_items: U32, +b2r_at: U32, +b2r_length: U32, +b2r_size: U32, +b2r_old: U32, +b2r_loop0: U32, +b2r_next0: U32, +b2r_unused: U32, +rt_list_get_nat: U32) -> U32:
  U32.add(U32.add(U32.add(b2r_gpu0, b2r_local0), U32.add(b2r_v, b2r_items)), U32.add(U32.add(b2r_at, b2r_length), U32.add(U32.add(b2r_size, b2r_old), U32.add(U32.add(b2r_loop0, b2r_next0), U32.add(b2r_unused, rt_list_get_nat)))))

def ask(+x: U32) -> U32:
  U32.add(x, 1)

def bang(+x: U32) -> U32:
  U32.add(x, 2)

def unfit(+x: U32) -> U32:
  U32.add(x, 3)

def call(+x: U32) -> U32:
  U32.add(x, 4)

def kernel(+x: U32) -> U32:
  U32.add(x, 5)

def wider(+x: U32) -> U32:
  U32.add(x, 6)

def put_items(+x: U32) -> U32:
  U32.add(x, 7)

def b2r_room(+x: U32) -> U32:
  U32.add(x, 8)

def b2r_answer(+x: U32) -> U32:
  U32.add(x, 9)

def b2r_call0(+x: U32) -> U32:
  U32.add(x, 10)

def a0(+a0: U32) -> U32:
  U32.add(a0, 11)

def snd_u32(p: Array<U32> & U32) -> U32:
  (_, v) = p
  v

def shared_wants(p: Array<U32> & Array<U32>, +x: U32) -> U32:
  (l, r) = p
  snd_u32(Array.get(U32, Array.join(U32, Array.set(U32, l, 0, x), r), 0))

def run_shared(a: Array<U32>, +x: U32) -> U32:
  shared_wants!(Array.fork(U32, a), x)

def probe(l: Later, a: Async, g: GpuOptions, p: Promise, s: AbortSignal, sh: Shelf, pl: Place, wi: Wire, fl: Flat, wo: Words, +x: U32) -> U32:
  U32.add(wants!(x, x, x, x, x, x, x, x, x, x, x, x),
    U32.add(ask!(x), U32.add(bang!(x), U32.add(unfit!(x), U32.add(call!(x),
    U32.add(kernel!(x), U32.add(wider!(x), U32.add(put_items!(x),
    U32.add(b2r_room!(x), U32.add(b2r_answer!(x), U32.add(b2r_call0!(x), a0!(x))))))))))))
`;
  writeFileSync(join(dir, "collide.bend"), source);
  expect(await translate("collide", {}, [], "collide.bend")).toEqual({ code: 0, errors: "" });
  const mod = (await import(join(dir, "collide/wasm/index.js"))).default;
  const wrap = (tag: string) => ({ $: tag, x: 1 });
  expect(mod.probe(wrap("Later"), wrap("Async"), wrap("GpuOptions"), wrap("Promise"), wrap("AbortSignal"),
    wrap("Shelf"), wrap("Place"), wrap("Wire"), wrap("Flat"), wrap("Words"), 1)).toBe(12 + 11 + 66);
  expect(mod.run_shared([0, 0], 42)).toBe(42);
}, 60_000);

test("evaluates only the taken branch of literal matches and lazy ifs over shared arrays", async () => {
  const source = `import Base

def read0(p: Array<U32> & U32) -> U32:
  (_, v) = p
  v

def after(a1: Array<U32>, a2: Array<U32>) -> U32:
  read0(Array.get(U32, Array.join(U32, a1, a2), 0))

def upd_u32(a: Array<U32>, x: U32) -> Array<U32>:
  match x:
    case 0: Array.set(U32, a, 0, 111)
    case 1: Array.set(U32, a, 0, 222)
    case _: a

def upd_nat(a: Array<U32>, n: Nat) -> Array<U32>:
  match n:
    case 10n: Array.set(U32, a, 0, 111)
    case 20n: Array.set(U32, a, 0, 222)
    case _: a

def upd_str(a: Array<U32>, s: String) -> Array<U32>:
  match s:
    case "x": Array.set(U32, a, 0, 111)
    case "y": Array.set(U32, a, 0, 222)
    case _: a

def apply_u(f: U32 -> U32, x: U32, a: Array<U32>) -> Array<U32>:
  match x:
    case 0: Array.set(U32, a, 0, f(111))
    case 1: Array.set(U32, a, 0, f(222))
    case _: a

def id_u(n: U32) -> U32:
  n

def sum_pair(p: Nat & Nat) -> Nat:
  (q, r) = p
  Nat.add(q, r)

def f_u32(p: Array<U32> & Array<U32>, x: U32) -> U32:
  (a1, a2) = p
  after(upd_u32(a1, x), a2)

def f_nontail(p: Array<U32> & Array<U32>, x: U32) -> U32:
  (a1, a2) = p
  a1b = apply_u(id_u, x, a1)
  after(a1b, a2)

def f_nat(p: Array<U32> & Array<U32>, n: Nat) -> U32:
  (a1, a2) = p
  after(upd_nat(a1, n), a2)

def f_str(p: Array<U32> & Array<U32>, s: String) -> U32:
  (a1, a2) = p
  after(upd_str(a1, s), a2)

def f_divmod(p: Array<U32> & Array<U32>, n: Nat, d: Nat) -> Nat:
  (a1, a2) = p
  s = sum_pair(Nat.divmod(n, d))
  v = after(Array.set(U32, a1, 0, 9), a2)
  Nat.add(s, U32.to_nat(v))

def t_u32(a: Array<U32>, x: U32) -> U32: f_u32(Array.fork(U32, a), x)
def t_nontail(a: Array<U32>, x: U32) -> U32: f_nontail(Array.fork(U32, a), x)
def t_nat(a: Array<U32>, n: Nat) -> U32: f_nat(Array.fork(U32, a), n)
def t_str(a: Array<U32>, s: String) -> U32: f_str(Array.fork(U32, a), s)
def t_divmod(a: Array<U32>, n: Nat, d: Nat) -> Nat: f_divmod(Array.fork(U32, a), n, d)
`;
  writeFileSync(join(dir, "lit_shared.bend"), source);
  expect(await translate("lit_shared", {}, [], "lit_shared.bend")).toEqual({ code: 0, errors: "" });
  const mod = (await import(join(dir, "lit_shared/wasm/index.js"))).default;
  expect(mod.t_u32([7, 7], 0)).toBe(111);
  expect(mod.t_u32([7, 7], 1)).toBe(222);
  expect(mod.t_u32([7, 7], 99)).toBe(7);
  expect(mod.t_nontail([7, 7], 0)).toBe(111);
  expect(mod.t_nontail([7, 7], 1)).toBe(222);
  expect(mod.t_nontail([7, 7], 99)).toBe(7);
  expect(mod.t_nat([7, 7], 10)).toBe(111);
  expect(mod.t_nat([7, 7], 20)).toBe(222);
  expect(mod.t_nat([7, 7], 99)).toBe(7);
  expect(mod.t_str([7, 7], "x")).toBe(111);
  expect(mod.t_str([7, 7], "y")).toBe(222);
  expect(mod.t_str([7, 7], "z")).toBe(7);
  expect(mod.t_divmod([7, 7], 5, 0)).toBe(14);
  expect(mod.t_divmod([7, 7], 7, 2)).toBe(13);
}, 60_000);

test("does not duplicate zero-argument array producers, array literals, or curried array arguments", async () => {
  const source = `import Base

def fresh() -> Array<U32>:
  Array.new(U32, 1n, 0)

def fresh_wrap() -> Array<U32> & U32:
  (Array.new(U32, 1n, 0), 1)

def fresh_indirect() -> Array<U32>:
  fresh()

def snd_u32(p: Array<U32> & U32, v: U32) -> U32:
  (_, _) = p
  v

def after_get(a1: Array<U32>, p: Array<U32> & U32) -> U32:
  (a2, v) = p
  snd_u32(Array.get(U32, Array.join(U32, a1, a2), 0), v)

def use_pair(p: Array<U32> & Array<U32>) -> U32:
  (a1, a2) = p
  after_get(Array.set(U32, a1, 0, 42), Array.get(U32, a2, 0))

def fst_arr(p: Array<U32> & U32) -> Array<U32>:
  (a, _) = p
  a

@unsafe
def mk_user() -> Array<U32> -> U32:
  +a => use_pair((a, a))

def use_ho(f: Array<U32> -> U32, a: Array<U32>) -> U32:
  f(a)

@unsafe
def unpack_fn_pair(p: Array<U32> & (U32 -> U32)) -> U32:
  (+a, f) = p
  U32.add(use_pair((a, a)), f(0))

def id_u(n: U32) -> U32:
  n

@unsafe
def t_fresh() -> U32:
  +a = fresh()
  use_pair((a, a))

@unsafe
def t_indirect() -> U32:
  +a = fresh_indirect()
  use_pair((a, a))

@unsafe
def t_wrap() -> U32:
  +p = fresh_wrap()
  use_pair((fst_arr(p), fst_arr(p)))

@unsafe
def t_ctr_fresh() -> U32:
  +p = {(fresh(), 0) : Array<U32> & U32}
  use_pair((fst_arr(p), fst_arr(p)))

@unsafe
def t_leaf() -> U32:
  +a = {ALeaf{0} : Array<U32>}
  use_pair((a, a))

@unsafe
def t_node() -> U32:
  +a = {ANode{ALeaf{0}, ALeaf{0}} : Array<U32>}
  use_pair((a, a))

@unsafe
def t_curried() -> U32:
  mk_user()(Array.new(U32, 1n, 0))

@unsafe
def t_ho_fresh() -> U32:
  use_ho(+a => use_pair((a, a)), fresh())

@unsafe
def t_fn_pair() -> U32:
  unpack_fn_pair((Array.new(U32, 1n, 0), id_u))
`;
  writeFileSync(join(dir, "once.bend"), source);
  expect(await translate("once", {}, [], "once.bend")).toEqual({ code: 0, errors: "" });
  const mod = (await import(join(dir, "once/wasm/index.js"))).default;
  for (const fn of ["t_fresh", "t_indirect", "t_wrap", "t_ctr_fresh", "t_leaf", "t_node", "t_curried", "t_ho_fresh", "t_fn_pair"]) {
    expect(mod[fn]()).toBe(42);
  }
}, 60_000);

test("rejects Nat values above 2^53 - 1 on both input and output, including inside containers", async () => {
  const source = `import Base

type Hold is Data:
  Hold{n: Nat}

def inc(n: Nat) -> Nat:
  Nat.add(n, 1n)

def add2(n: Nat) -> Nat:
  Nat.add(n, 2n)

def hold_inc(b: Hold) -> Hold:
  match b:
    case Hold{n}: Hold{Nat.add(n, 1n)}

def list_inc(xs: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}: []
    case Con{h, t}: Nat.add(h, 1n) <> list_inc(t)

def arr_inc_pair(p: Array<Nat> & Nat) -> Array<Nat>:
  (a1, v) = p
  Array.set(Nat, a1, 0, Nat.add(v, 1n))

def arr_inc(a: Array<Nat>) -> Array<Nat>:
  arr_inc_pair(Array.get(Nat, a, 0))

def opt_inc(o: Maybe<Nat>) -> Maybe<Nat>:
  match o:
    case None{}: None{}
    case Some{n}: Some{Nat.add(n, 1n)}
`;
  writeFileSync(join(dir, "nat53.bend"), source);
  expect(await translate("nat53", {}, [], "nat53.bend")).toEqual({ code: 0, errors: "" });
  const mod = (await import(join(dir, "nat53/wasm/index.js"))).default;
  const MAX = Number.MAX_SAFE_INTEGER;
  const OVER = 2 ** 53;
  // Direct Nat: MAX - 1 -> MAX succeeds; MAX -> 2^53 and MAX -> 2^53 + 1 throw RangeError; input 2^53 throws TypeError.
  expect(mod.inc(MAX - 1)).toBe(MAX);
  expect(() => mod.inc(MAX)).toThrow(RangeError);
  expect(() => mod.add2(MAX)).toThrow(RangeError);
  expect(() => mod.inc(OVER)).toThrow(TypeError);
  expect(() => mod.inc(OVER + 2)).toThrow(TypeError);
  // Record
  expect(mod.hold_inc({ $: "Hold", n: MAX - 1 })).toEqual({ $: "Hold", n: MAX });
  expect(() => mod.hold_inc({ $: "Hold", n: MAX })).toThrow(RangeError);
  expect(() => mod.hold_inc({ $: "Hold", n: OVER })).toThrow(TypeError);
  // List
  expect(mod.list_inc({ $: "Con", head: MAX - 1, tail: { $: "Nil" } })).toEqual({ $: "Con", head: MAX, tail: { $: "Nil" } });
  expect(() => mod.list_inc({ $: "Con", head: MAX, tail: { $: "Nil" } })).toThrow(RangeError);
  expect(() => mod.list_inc({ $: "Con", head: OVER, tail: { $: "Nil" } })).toThrow(TypeError);
  // Array
  expect(mod.arr_inc([MAX - 1, 0])).toEqual([MAX, 0]);
  expect(() => mod.arr_inc([MAX, 0])).toThrow(RangeError);
  expect(() => mod.arr_inc([OVER, 0])).toThrow(TypeError);
  // Option
  expect(mod.opt_inc({ $: "Some", value: MAX - 1 })).toEqual({ $: "Some", value: MAX });
  expect(() => mod.opt_inc({ $: "Some", value: MAX })).toThrow(RangeError);
  expect(() => mod.opt_inc({ $: "Some", value: OVER })).toThrow(TypeError);
}, 60_000);

test("compiles and runs user types named Vec and other Rust prelude or support names with --read-back", async () => {
  const source = `import Base

type Vec is Data:
  Vec{x: Nat}
type Box is Data:
  Box{x: Nat}
type usize is Data:
  Usize{x: Nat}
type std is Data:
  Std{x: Nat}
type core is Data:
  Core{x: Nat}
type Clone is Data:
  MkC{x: Nat}
type From is Data:
  MkF{x: Nat}
type TryFrom is Data:
  MkTF{x: Nat}
type Option is Data:
  MkO{x: Nat}
type Model is Data:
  MkM{x: Nat}
type FloatCast is Data:
  MkFC{x: Nat}

def fst_arr(p: Array<Nat> & Nat) -> Nat:
  (_, v) = p
  v

def use_arr(a: Array<Nat>, v: Nat) -> Nat:
  fst_arr(Array.swap(Nat, Array.new(Nat, 1n, fst_arr(Array.get(Nat, a, 0))), 0, v))

def mix(v: Vec, b: Box, u: usize, s: std, c: core, cl: Clone, fr: From, tf: TryFrom, o: Option, m: Model, fc: FloatCast, a: Array<Nat>) -> Nat:
  match v:
    case Vec{x1}:
      match b:
        case Box{x2}:
          match u:
            case Usize{x3}:
              match s:
                case Std{x4}:
                  match c:
                    case Core{x5}:
                      match cl:
                        case MkC{x6}:
                          match fr:
                            case MkF{x7}:
                              match tf:
                                case MkTF{x8}:
                                  match o:
                                    case MkO{x9}:
                                      match m:
                                        case MkM{x10}:
                                          match fc:
                                            case MkFC{x11}:
                                              Nat.add(use_arr(a, x1), Nat.add(x2, Nat.add(x3, Nat.add(x4, Nat.add(x5, Nat.add(x6, Nat.add(x7, Nat.add(x8, Nat.add(x9, Nat.add(x10, x11))))))))))
`;
  writeFileSync(join(dir, "prelude.bend"), source);
  expect(await translate("prelude", {}, ["--read-back"], "prelude.bend")).toEqual({ code: 0, errors: "" });
  const mod = (await import(join(dir, "prelude/wasm/index.js"))).default;
  const w = (tag: string, x: number) => ({ $: tag, x });
  expect(mod.mix(w("Vec", 1), w("Box", 2), w("Usize", 3), w("Std", 4), w("Core", 5),
    w("MkC", 6), w("MkF", 7), w("MkTF", 8), w("MkO", 9), w("MkM", 10), w("MkFC", 11), [100, 0])).toBe(165);
}, 60_000);
