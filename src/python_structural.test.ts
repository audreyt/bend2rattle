// not Bend: integration tests that run b2r's Python output on structural values.
import { expect, test } from "bun:test";
import { existsSync, mkdtempDisposableSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { extractIrModule, type IrDef, type IrExpr, type IrModule, type IrPrimitiveOp } from "./ir.ts";
import { defaultLock, loadVerifiedBendBundle } from "./loader.ts";
import { pythonCommand, pythonModule, pythonPath } from "./python.ts";

const cli = join(import.meta.dir, "cli.ts");
const python = Bun.which(pythonCommand());
const lib = run([process.env.RUSTC ?? "rustc", "--print", "target-libdir", "--target=wasm32-unknown-unknown"]);
const hasWasm = lib.success && existsSync(lib.stdout.toString().trim());

function run(cmd: string[]) {
  try {
    return Bun.spawnSync(cmd, { stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 60_000 });
  } catch (error) {
    return { success: false, exitCode: 127, stdout: Buffer.alloc(0), stderr: Buffer.from(String(error)) };
  }
}

function emit(dir: string, source: string, ...extra: string[]) {
  const kernel = join(dir, "sample.bend");
  const crate = join(dir, "crate");
  writeFileSync(kernel, `import Base\n\n${source}`);
  const result = run([process.execPath, cli, "--structural", "--python", "--kernel", kernel, "--out", crate, ...extra]);
  return { crate, path: join(crate, pythonPath), result };
}

// `refused` holds only if the call raises one of these, so a wrong answer or a crash of another kind fails.
const helpers = `# not Bend: exercise the Python ABI of one generated module.
import runpy, sys
module = runpy.run_path(sys.argv[1])
F = module['FUNCTIONS']
assert sys.getrecursionlimit() == 1000

def refused(kind, name, *args):
    try:
        answer = F[name](*args)
    except kind as error:
        assert type(error) is not RecursionError or kind is RecursionError
        return True
    raise AssertionError((name, answer))

def chain(items):
    out = {'$': 'Nil'}
    for item in reversed(items):
        out = {'$': 'Con', 'head': item, 'tail': out}
    return out

def items(value):
    out = []
    while value['$'] == 'Con':
        assert list(value) == ['$', 'head', 'tail']
        out.append(value['head'])
        value = value['tail']
    assert value == {'$': 'Nil'}
    return out
`;

/** Emit a kernel, then run a script on it. The script fails by an assertion. */
function check(source: string, script: string) {
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-python-data-"));
  const { result, path } = emit(work.path, source);
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  const probe = run([python!, "-I", "-S", "-B", "-c", `${helpers}\n${script}`, path]);
  expect(probe.exitCode, probe.stderr.toString()).toBe(0);
}

async function lower(source: string): Promise<IrModule> {
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-python-ir-"));
  const kernelPath = join(work.path, "sample.bend");
  writeFileSync(kernelPath, `import Base\n\n${source}`);
  return extractIrModule(await loadVerifiedBendBundle({ compilerLockPath: defaultLock, kernelPath, structural: true }), { structural: true });
}

const data = `type Tree is Data:
  Leaf{}
  Node{left: Tree, value: Nat, right: Tree}

type Shape is Data:
  Wire.Dot{}
  Wire.Box{name: String, corner: Char, size: U32, filled: Bool}

def same(t: Tree) -> Tree:
  t

def flip(t: Tree) -> Tree:
  match t:
    case Leaf{}: Leaf{}
    case Node{l, v, r}: Node{flip(r), v, flip(l)}

def total(t: Tree) -> Nat:
  match t:
    case Leaf{}: 0n
    case Node{l, v, r}: Nat.add(total(l), Nat.add(v, total(r)))

def rename(s: Shape, prefix: String) -> Shape:
  match s:
    case Wire.Dot{}: Wire.Dot{}
    case Wire.Box{name, corner, size, filled}: Wire.Box{prefix ++ name, corner, U32.add(size, 1), Bool.not(filled)}

def first(xs: List<Nat>) -> Maybe<&1, Nat>:
  match xs:
    case Nil{}: None{}
    case Con{h, _}: Some{h}

def parse(n: Nat) -> Nat | String:
  match n:
    case 0n: Inr{"zero"}
    case 1n+p: Inl{p}

def swap(p: Nat & Bool) -> Bool & Nat:
  (a, b) = p
  (b, a)

def bits(w: Word(3n)) -> Word(3n):
  w

def join(xs: List<String>) -> String:
  match xs:
    case Nil{}: ""
    case Con{h, t}: h ++ join(t)

def proved(+n: Nat) -> &m: Nat -> {m == n : Nat}:
  (n, {==})
`;

test.if(Boolean(python))("records, unions, trees, tuples, words, texts and proofs cross in the shape of the Wasm host", () => {
  check(data, `
leaf = {'$': 'Leaf'}
tree = {'$': 'Node', 'left': {'$': 'Node', 'left': leaf, 'value': 1, 'right': leaf}, 'value': 2, 'right': leaf}
before = repr(tree)
assert F['flip'](tree) == {'$': 'Node', 'left': leaf, 'value': 2, 'right': {'$': 'Node', 'left': leaf, 'value': 1, 'right': leaf}}
assert F['flip'](tree) != tree and repr(tree) == before
assert F['total'](tree) == 3
box = {'$': 'Wire.Box', 'name': '水🦀', 'corner': 0x1f980, 'size': 2**32 - 1, 'filled': False}
assert F['rename'](box, 'a "\\\\') == {'$': 'Wire.Box', 'name': 'a "\\\\水🦀', 'corner': 0x1f980, 'size': 0, 'filled': True}
assert F['rename']({'$': 'Wire.Dot'}, '') == {'$': 'Wire.Dot'}
assert F['first'](chain([7, 8])) == {'$': 'Some', 'value': 7} and F['first'](chain([])) == {'$': 'None'}
assert F['parse'](0) == {'$': 'Inr', 'value': 'zero'} and F['parse'](5) == {'$': 'Inl', 'value': 4}
assert F['swap']({'$': 'Tuple', 'fst': 3, 'snd': True}) == {'$': 'Tuple', 'fst': True, 'snd': 3}
word = {'$': 'WNil'}
for bit in (True, False, True):
    word = {'$': 'WCon', 'head': bit, 'tail': word}
assert F['bits'](word) == word and F['bits'](word) is not word
assert F['join'](chain(['a', '', '水'])) == 'a水'
assert F['proved'](4)['fst'] == 4 and set(F['proved'](4)) <= {'$', 'fst', 'snd'} and F['proved'](4).get('snd') is None
# A constructor is known by the name in its declaration, not by how that ends.
refused(ValueError, 'rename', {'$': 'Dot'}, '')
refused(ValueError, 'rename', {**box, '$': 'Box'}, '')
refused(ValueError, 'rename', {**box, '$': 'Wire.Dot'}, '')
refused(ValueError, 'rename', {**box, 'corner': 0xd800}, '')
refused(TypeError, 'rename', {**box, 'corner': 'x'}, '')
refused(TypeError, 'rename', {**box, 'filled': 1}, '')
refused(OverflowError, 'rename', {**box, 'size': 2**32}, '')
refused(ValueError, 'rename', {**box, 'name': '\\ud800'}, '')
refused(TypeError, 'rename', box, b'')
refused(TypeError, 'swap', (3, True))
`);
}, 60_000);

test.if(Boolean(python))("malformed, nested and cyclic input is refused; shared input is not, and answers share nothing", () => {
  check(data, `
leaf = {'$': 'Leaf'}
for bad in [None, [], (), 'Leaf', {}, {'$': None}, {'$': ['Leaf']}, {'$': 'leaf'}, {'$': 'Nil'}, {'$': 'Leaf', 'value': 1},
            {'$': 'Node', 'left': leaf, 'value': 1}, {'$': 'Node', 'left': leaf, 'value': 1, 'rigth': leaf},
            {'$': 'Node', 'left': leaf, 'value': 1, 'right': leaf, 'extra': 0},
            {'$': 'Node', 'left': leaf, 'value': 1, 'right': None},
            {'$': 'Node', 'left': {'$': 'Node', 'left': leaf, 'value': True, 'right': leaf}, 'value': 1, 'right': leaf},
            {'$': 'Node', 'left': leaf, 'value': -1, 'right': leaf}, {'$': 'Node', 'left': leaf, 'value': 2**48, 'right': leaf}]:
    refused((TypeError, ValueError, OverflowError), 'total', bad)
class Sub(dict):
    pass
refused(TypeError, 'total', Sub(leaf))
loop = {'$': 'Node', 'left': leaf, 'value': 1, 'right': leaf}
loop['right'] = {'$': 'Node', 'left': loop, 'value': 1, 'right': leaf}
refused(ValueError, 'total', loop)
refused(ValueError, 'flip', loop)
endless = {'$': 'Con', 'head': 1}
endless['tail'] = endless
refused(ValueError, 'first', endless)
twice = {'$': 'Node', 'left': leaf, 'value': 1, 'right': leaf}
for _ in range(10):
    twice = {'$': 'Node', 'left': twice, 'value': 1, 'right': twice}
assert F['total'](twice) == 2**11 - 1
answer = F['same'](twice)
assert answer == twice and answer['left'] is not answer['right'] and answer['left'] is not twice['left']
answer['left']['value'] = 99
assert answer['right']['value'] == 1 and twice['left']['value'] == 1 and F['same'](twice)['left']['value'] == 1
refused(TypeError, 'total')
refused(TypeError, 'total', leaf, leaf)
`);
}, 60_000);

const long = `type Tree is Data:
  Leaf{}
  Node{left: Tree, right: Tree}

def sum(xs: List<Nat>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{h, t}: Nat.add(h, sum(t))

def sum_to(xs: List<Nat>, acc: Nat) -> Nat:
  match xs:
    case Nil{}: acc
    case Con{h, t}: sum_to(t, Nat.add(acc, h))

def more(xs: List<Nat>) -> List<Nat>:
  match xs:
    case Nil{}: []
    case Con{h, t}: Nat.add(h, 1n) <> more(t)

def crossed(n: Nat, a: U32, b: U32) -> U32 & U32:
  match n:
    case 0n: (a, b)
    case 1n+p: crossed(p, b, a)

def depth(t: Tree) -> Nat:
  match t:
    case Leaf{}: 0n
    case Node{l, r}: Nat.add(1n, Nat.max(depth(l), depth(r)))

def grow(n: Nat, t: Tree) -> Tree:
  match n:
    case 0n: t
    case 1n+p: grow(p, Node{t, Leaf{}})

def shout(s: String) -> String:
  match s:
    case SNil{}: "!"
    case SCon{h, t}: SCon{h, shout(t)}

def wraps(+x: Nat) -> Nat:
  Nat.add(sum([x, 1n]), sum_to([x], 1n))
`;

test.if(Boolean(python))("long lists, long texts, deep trees and long tail calls need no deeper Python stack", () => {
  check(long, `
n = 30000
xs = chain(list(range(n)))
assert F['sum'](xs) == F['sum_to'](xs, 0) == n * (n - 1) // 2
assert F['sum'](chain([1, 2])) != F['sum'](chain([1, 3]))
assert items(F['more'](xs)) == list(range(1, n + 1))
# Both arguments change at once.
assert F['crossed'](3, 1, 10) == {'$': 'Tuple', 'fst': 10, 'snd': 1}
assert F['crossed'](100000, 1, 10) == {'$': 'Tuple', 'fst': 1, 'snd': 10}
tree, left = F['grow'](n, {'$': 'Leaf'}), 0
assert F['depth'](tree) == n
while tree['$'] == 'Node':
    tree, left = tree['left'], left + 1
assert left == n
assert F['shout']('é' * n) == 'é' * n + '!' and F['shout']('') == '!'
assert F['wraps'](4) == 10
# Overflow deep inside stops the call, and leaves nothing behind.
refused(OverflowError, 'sum', chain([1] * 5000 + [2**48 - 1]))
assert F['sum'](xs) == n * (n - 1) // 2
assert sys.getrecursionlimit() == 1000
`);
}, 60_000);

const arrays = `def fill(d: Nat, +i: U32, v: U32) -> Array<U32> & U32:
  a = Array.new(U32, d, 7)
  a[i] <- v
  a[i]

def nested(rows: Array<Array<Bool>>) -> Array<Array<Bool>>:
  rows

def value(p: Array<U32> & U32) -> U32:
  (a, n) = p
  n

def change(p: Array<U32> & Array<U32>, v: U32) -> Array<U32> & U32:
  (x, y) = p
  (x[0] <- v, value(y[0]))

def seen(a: Array<U32>, v: U32) -> Array<U32> & U32:
  change(Array.fork(U32, a), v)

def apart(p: Array<U32> & Array<U32>) -> Array<U32> & U32:
  (x, y) = p
  (x[0] <- 9, value(y[0]))

def copied(a: Array<U32>) -> Array<U32> & U32:
  apart(Array.clone(U32, a))
`;

test.if(Boolean(python))("arrays are lists, copied at the edge; shared handles see each other's writes and clones do not", () => {
  check(arrays, `
assert F['fill'](3, 2, 5) == {'$': 'Tuple', 'fst': [7, 7, 5, 7, 7, 7, 7, 7], 'snd': 5}
# An index wraps at the length, as in Bend.
assert F['fill'](2, 6, 5)['fst'] == [7, 7, 5, 7]
assert len(F['fill'](14, 0, 1)['fst']) == 1 << 14
refused(OverflowError, 'fill', 40, 0, 0)
rows = [[True, False], [True], [False, False, True, True], [False]]
answer = F['nested'](rows)
assert answer == rows and all(a is not b for a, b in zip(answer, rows))
row = [True]
answer = F['nested']([row, row])
assert answer == [[True], [True]] and answer[0] is not answer[1]
for bad in ([], [[]], [[True, True, True]], [[True], [True], [True]], ([True],), [(True,)], [[1]], [None], {'$': 'ALeaf', 'value': [True]}):
    refused((TypeError, ValueError), 'nested', bad)
given = [1, 2]
assert F['seen'](given, 5) == {'$': 'Tuple', 'fst': [5, 2], 'snd': 5}
assert F['copied'](given) == {'$': 'Tuple', 'fst': [9, 2], 'snd': 1}
assert given == [1, 2]
assert set(F) >= {'seen', 'copied'} and not any('with_cells' in name for name in F)
assert all('cells' in module['UNAVAILABLE'][name] for name in module['UNAVAILABLE'])
`);
}, 60_000);

test.if(Boolean(python))("the direct store of shared cells answers as the lowered list does", async () => {
  const ir = await lower(`${arrays}
def pick(p: Array<U32> & Array<U32>, n: Nat) -> Array<U32>:
  (x, y) = p
  y[0] <- U32.from_nat(n)

def copies(n: Nat, a: Array<U32>) -> Array<U32>:
  match n:
    case 0n: a
    case 1n+p: copies(p, pick(Array.clone(U32, a), 5n))

def share(p: Array<U32> & Array<U32>, n: Nat) -> Array<U32> & Array<U32>:
  (x, y) = p
  (x, copies(n, y))

def run(n: Nat, a: Array<U32>) -> Array<U32> & Array<U32>:
  share(Array.fork(U32, a), n)
`);
  expect(ir.cellStore).toBeDefined();
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-python-cells-"));
  const [direct, listed] = ["direct.py", "listed.py"].map((name) => join(work.path, name)) as [string, string];
  writeFileSync(direct, pythonModule(ir));
  // Without its description the store is a datatype like any other.
  const { cellStore: _, ...plain } = ir;
  writeFileSync(listed, pythonModule(plain));
  expect(await Bun.file(direct).text()).not.toBe(await Bun.file(listed).text());
  const probe = run([python!, "-I", "-S", "-B", "-c", `${helpers}
G = runpy.run_path(sys.argv[2])['FUNCTIONS']
assert list(F) == list(G)
for name, args in [('seen', ([1, 2], 5)), ('copied', ([1, 2],)), ('run', (0, [1, 2])), ('run', (40, [1, 2, 3, 4]))]:
    assert F[name](*args) == G[name](*args), name
assert F['run'](0, [1, 2]) == {'$': 'Tuple', 'fst': [1, 2], 'snd': [1, 2]}
assert F['run'](3000, [1, 2]) == {'$': 'Tuple', 'fst': [1, 2], 'snd': [5, 2]}
`, direct, listed]);
  expect(probe.exitCode, probe.stderr.toString()).toBe(0);
}, 60_000);

test.if(Boolean(python))("more nested branches than Python can indent, in and out of tail position", async () => {
  const ir = await lower(`def coded(x: U32) -> U32:
  x

def search(n: Nat, x: U32) -> U32:
  match n:
    case 0n: x
    case 1n+p: search(p, x)
`);
  // The frontend cuts long tables of literals. Expanded calls can still nest like this.
  const [coded, search] = [ir.defByName.get("coded")!, ir.defByName.get("search")!];
  const u32 = (value: number): IrExpr => ({ kind: "U32Lit", value });
  const use = (name: string): IrExpr => ({ kind: "Var", name });
  const prim = (op: IrPrimitiveOp, ...args: IrExpr[]): IrExpr => ({ kind: "Prim", op, args });
  const when = (cond: IrExpr, thenBranch: IrExpr, elseBranch: IrExpr): IrExpr => ({ kind: "If", resultType: { kind: "U32" }, cond, thenBranch, elseBranch });
  const [x, y] = [use(coded.params[0]!.rustName), use(search.params[1]!.rustName)];
  let table: IrExpr = u32(7);
  for (let i = 150; i > 0; i--) table = when(prim("U32.is_eq", x, u32(i)), u32(i + 1000), table);
  let descent: IrExpr = { kind: "Call", fn: "search", args: [use("p"), prim("U32.sub", y, u32(1))] };
  for (let i = 149; i >= 0; i--) descent = when(prim("U32.is_gt", y, u32(i)), descent, u32(i + 1000));
  const bodies = new Map<string, IrExpr>([
    ["coded", table],
    ["search", { kind: "Match", scrutinee: use(search.params[0]!.rustName), arms: [
      { pattern: { kind: "NatZero" }, body: y }, { pattern: { kind: "NatSucc", bind: "p" }, body: descent },
    ] }],
  ]);
  const defs = ir.defs.map((d) => ({ ...d, body: bodies.get(d.shortName)! }));
  const inner: IrDef = { ...coded, shortName: "inner", body: prim("U32.add", prim("U32.add", table, x), table) };
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-python-deep-"));
  const path = join(work.path, "kernel.py");
  writeFileSync(path, pythonModule({ ...ir, defs: [...defs, inner] }));
  const probe = run([python!, "-I", "-S", "-B", "-c", `${helpers}
assert [F['coded'](x) for x in (0, 1, 75, 150, 151)] == [7, 1001, 1075, 1150, 7]
assert [F['inner'](x) for x in (0, 1, 75, 150, 151)] == [14, 2003, 2225, 2450, 165]
assert [F['search'](5, x) for x in (0, 1, 75, 149, 150, 153, 154)] == [1000, 1001, 1075, 1149, 1149, 1149, 149]
assert F['search'](30000, 30100) == 1149 and F['search'](100, 30100) == 30000
refused(OverflowError, 'inner', 2**32)
`, path]);
  expect(probe.exitCode, probe.stderr.toString()).toBe(0);
}, 60_000);

test.if(Boolean(python))("long chains of definitions and mutual tail calls keep the Python stack short", async () => {
  const ir = await lower(`def step(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: p
`);
  const step = ir.defByName.get("step")!;
  const n: IrExpr = { kind: "Var", name: step.params[0]!.rustName };
  const call = (fn: string, arg: IrExpr): IrExpr => ({ kind: "Call", fn, args: [arg] });
  const nat = (value: bigint): IrExpr => ({ kind: "NatLit", value });
  const add = (a: IrExpr, b: IrExpr): IrExpr => ({ kind: "Prim", op: "Nat.add", args: [a, b] });
  const on = (shortName: string, zero: IrExpr, more: IrExpr): IrDef => ({ ...step, shortName, body: { kind: "Match", scrutinee: n, arms: [
    { pattern: { kind: "NatZero" }, body: zero }, { pattern: { kind: "NatSucc", bind: "p" }, body: more },
  ] } });
  const p: IrExpr = { kind: "Var", name: "p" };
  const defs: IrDef[] = [on("plain0", nat(0n), p), on("deep0", nat(0n), add(call("deep0", p), nat(1n)))];
  for (let i = 1; i <= 1200; i++) {
    defs.push({ ...step, shortName: `plain${i}`, body: add(call(`plain${i - 1}`, n), nat(1n)) });
    defs.push(on(`deep${i}`, call(`deep${i - 1}`, nat(1n)), add(call(`deep${i}`, p), nat(1n))));
  }
  defs.push(on("even", nat(1n), call("odd", p)), on("odd", nat(0n), call("even", p)));
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-python-chain-"));
  const path = join(work.path, "kernel.py");
  writeFileSync(path, pythonModule({ ...ir, defs, defByName: new Map(defs.map((d) => [d.shortName, d])) }));
  const probe = run([python!, "-I", "-S", "-B", "-c", `${helpers}
assert F['plain1200'](3) == 1202 and F['plain1200'](4) == 1203
assert F['deep1200'](5) == 1205 and F['deep0'](20000) == 20000
assert F['even'](200000) == 1 and F['even'](200001) == 0 and F['odd'](200001) == 1
refused(OverflowError, 'plain1200', 2**48 - 1)
`, path]);
  expect(probe.exitCode, probe.stderr.toString()).toBe(0);
}, 60_000);

test.if(Boolean(python))("F32 inside of data goes through the F32 runtime", () => {
  check(`def keep(xs: List<F32>) -> List<F32>:
  xs

def half() -> F32:
  0.5
`, `
import math
got = items(F['keep'](chain([0.1, -0.0, float('nan'), float('-inf')])))
assert got[0] == 0.10000000149011612 and got[0] != 0.1
assert got[1] == 0 and math.copysign(1, got[1]) == -1
assert got[2] != got[2] and got[3] == -math.inf
assert F['half']() == 0.5
refused(TypeError, 'keep', chain([1]))
refused(TypeError, 'keep', chain([True]))
`);
}, 60_000);

test.if(Boolean(python))("closures and dependent types work inside; what takes one is left out by name, with a reason", () => {
  check(`type Hold is Type:
  Hold{f: Nat -> Nat}

def make(k: Nat) -> Hold:
  Hold{x => Nat.add(x, k)}

def use(h: Hold, n: Nat) -> Nat:
  match h:
    case Hold{f}: f(n)

def both(k: Nat, n: Nat) -> Nat:
  use(make(k), n)
`, `
assert F['both'](2, 3) == 5 and F['both'](2, 4) != 5
assert 'make' not in F and 'use' not in F and 'make' not in module and 'both' in module
assert module['UNAVAILABLE']['make'] == module['UNAVAILABLE']['use'] == 'it takes or returns a function'
`);
}, 60_000);

test("host IO, handles and modules with nothing to call are refused, and write nothing", () => {
  for (const [source, reason] of [
    [`def pure(n: Nat) -> Nat:\n  n\n\ndef say(s: String) -> IO(Unit):\n  IO.print(s)\n`, /program in IO/],
    // It asks the host for nothing, and is a program all the same.
    [`def pure(n: Nat) -> Nat:\n  n\n\ndef calm(n: Nat) -> IO(Nat):\n  IO.pure(Nat, n)\n`, /calm.*program in IO/],
    [`def pass(f: File) -> File:\n  f\n`, /File, which only a host can make/],
    [`def pure(n: Nat) -> Nat:\n  n\n\ndef held(f: Nat -> Nat, h: Maybe<&1, File>) -> Maybe<&1, File>:\n  h\n`, /File, which only a host can make|program in IO/],
    [`def pass(f: Nat -> Nat) -> Nat -> Nat:\n  f\n`, /takes or returns a function|program in IO/],
  ] as const) {
    using work = mkdtempDisposableSync(join(tmpdir(), "b2r-python-io-"));
    const { result, crate } = emit(work.path, source);
    expect(result.success || existsSync(crate)).toBe(false);
    expect(result.stderr.toString()).toMatch(/Bend2Rattle unsupported.*Python/);
    expect(result.stderr.toString()).toMatch(reason);
  }
}, 60_000);

test("the printer follows the declared constructors, and refuses IR that does not", async () => {
  const ir = await lower(data);
  expect(pythonModule(ir)).toBe(pythonModule(ir));
  const change = (edit: (e: Extract<IrExpr, { kind: "Ctor" }>) => IrExpr) => {
    const walk = (e: IrExpr): IrExpr => {
      switch (e.kind) {
        case "Match": return { ...e, arms: e.arms.map((a) => ({ ...a, body: walk(a.body) })) };
        case "Ctor": return edit(e);
        default: return e;
      }
    };
    return { ...ir, defs: ir.defs.map((d) => d.shortName === "flip" ? { ...d, body: walk(d.body) } : d) };
  };
  expect(pythonModule(change((e) => e))).toBe(pythonModule(ir));
  expect(() => pythonModule(change((e) => ({ ...e, ctor: "Leaves" })))).toThrow(/Python 3\.9.*constructor Leaves of Tree/);
  expect(() => pythonModule(change((e) => ({ ...e, args: e.args.slice(1) })))).toThrow(/Python 3\.9.*constructor Node of Tree with 2 fields/);
  expect(() => pythonModule(change((e) => ({ kind: "SomeLit", value: e })))).toThrow(/Python 3\.9 \(flip\).*SomeLit/);
}, 60_000);

test.if(Boolean(python) && hasWasm)("Python and Wasm give the same structural answers, and both refuse the same tags", () => {
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-python-wasm-"));
  const { result, crate, path } = emit(work.path, `${data}\n${arrays}`, "--wasm");
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  const leaf = { $: "Leaf" };
  const node = (left: object, value: number, right: object) => ({ $: "Node", left, value, right });
  const list = (xs: readonly unknown[]) => xs.reduceRight<object>((tail, head) => ({ $: "Con", head, tail }), { $: "Nil" });
  const calls: readonly (readonly [string, readonly unknown[]])[] = [
    ["flip", [node(node(leaf, 1, leaf), 2, leaf)]], ["total", [node(node(leaf, 1, leaf), 2 ** 40, leaf)]], ["flip", [{ $: "Nil" }]],
    ["rename", [{ $: "Wire.Dot" }, "x"]], ["first", [list([3])]], ["first", [list([])]], ["parse", [0]], ["parse", [9]],
    ["swap", [{ $: "Tuple", fst: 1, snd: false }]], ["join", [list(["水", "", "🦀"])]], ["proved", [3]],
    ["fill", [3, 9, 1]], ["nested", [[[true], [false, true]]]], ["nested", [[[true], [], [true]]]], ["seen", [[1, 2, 3, 4], 8]], ["copied", [[1, 2]]],
  ];
  const input = join(work.path, "calls.json");
  writeFileSync(input, JSON.stringify(calls));
  writeFileSync(join(work.path, "run.mjs"), `// not Bend: call the module's JavaScript interface.
import K from ${JSON.stringify(join(crate, "wasm/index.js"))};
for (const [name, args] of ${JSON.stringify(calls)}) {
  let line = "refused";
  try { line = JSON.stringify(K[name](...args)); } catch {}
  console.log(line);
}
`);
  const wasm = run([process.execPath, join(work.path, "run.mjs")]);
  expect(wasm.exitCode, wasm.stderr.toString()).toBe(0);
  const probe = run([python!, "-I", "-S", "-B", "-c", `${helpers}
import json
for name, args in json.load(open(sys.argv[2], encoding='utf-8')):
    try:
        line = json.dumps(F[name](*args), separators=(',', ':'), ensure_ascii=False)
    except (TypeError, ValueError, OverflowError):
        line = 'refused'
    sys.stdout.buffer.write((line + '\\n').encode('utf-8'))
`, path, input]);
  expect(probe.exitCode, probe.stderr.toString()).toBe(0);
  const lines = probe.stdout.toString().trimEnd().split("\n");
  expect(lines).toEqual(wasm.stdout.toString().trimEnd().split("\n"));
  expect(lines.flatMap((line, i) => (line === "refused" ? [i] : []))).toEqual([2, 13]);
}, 120_000);

test.skipIf(!python)("dead let chains never execute, but branching does not move a used let", () => {
  check(`def dead(+n: Nat) -> Nat:
  +unused = Nat.mul(n, n)
  7n

def indirect(+n: Nat) -> Nat:
  +x = Nat.mul(n, n)
  +y = Nat.add(x, 1n)
  9n

def keep(+n: Nat) -> Nat:
  +unused = Nat.mul(n, n)
  n

def used(+n: Nat, take: Bool) -> Nat:
  +x = Nat.mul(n, n)
  Bool.pick(Nat, take, x, 7n)`, `
n = 2**24
assert F['dead'](n) == 7 and F['indirect'](n) == 9
assert F["keep"](n) == n
assert F['used'](8, True) == 64 and F['used'](8, False) == 7
assert refused(OverflowError, 'used', n, False)
`);
});

test("a function that invokes a host callback still makes the whole module an IO program", () => {
  using dir = mkdtempDisposableSync(join(tmpdir(), "b2r-python-callback-"));
  const { result, path } = emit(dir.path, `def plain(n: Nat) -> Nat:
  n

def takes(f: Nat -> Nat, n: Nat) -> Nat:
  f(n)`);
  expect(result.exitCode).not.toBe(0);
  expect(result.stderr.toString()).toContain("program in IO");
  expect(existsSync(path)).toBe(false);
});
