// not Bend: tests of the Python F32 runtime, and of the comparison driver that runs it.
import { expect, test } from "bun:test";
import { existsSync, mkdtempDisposableSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { F32_OPERATIONS } from "./f32.ts";
import { runtimeName } from "./names.ts";
import { pythonCommand, pythonPath } from "./python.ts";
import { pythonF32Primitive, pythonF32Runtime } from "./python_f32.ts";
import { compareTargets } from "./verify_compare.ts";

const OF_BITS = runtimeName("F32.of_bits");
const PARAMS = ["x", "y"];
const NAN = 0x7fc00000, INF = 0x7f800000, NEG_INF = 0xff800000, NEG_ZERO = 0x80000000;
const ONE = 0x3f800000, NEG_ONE = 0xbf800000, TWO = 0x40000000, NEG_TWO = 0xc0000000, HALF = 0x3f000000, NEG_HALF = 0xbf000000;
const MAX = 0x7f7fffff, NEG_MAX = 0xff7fffff, TWO_TO_32 = 0x4f800000, THOUSAND = 0x447a0000, NEG_THOUSAND = 0xc47a0000;

function run(cmd: string[]) {
  return Bun.spawnSync(cmd, { stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000 });
}

const python = Bun.which(pythonCommand());
const lib = run([process.env.RUSTC ?? "rustc", "--print", "target-libdir", "--target=wasm32-unknown-unknown"]);
const hasWasm = lib.success && existsSync(lib.stdout.toString().trim());

function primitive(op: string, args: readonly string[] = PARAMS.slice(0, F32_OPERATIONS[op]!.args.length)): string {
  const text = pythonF32Primitive(op, args);
  if (text === undefined) throw new TypeError(`No Python for ${op}`);
  return text;
}

const lambda = (op: string) => `lambda ${PARAMS.slice(0, F32_OPERATIONS[op]!.args.length).join(", ")}: ${primitive(op)}`;

/** Run a check after the runtime, with each operation in OPS. */
function check(body: string, input: unknown = null) {
  const ops = Object.keys(F32_OPERATIONS).map(op => `    ${JSON.stringify(op)}: ${lambda(op)},`).join("\n");
  const code = `# not Bend: exercise the generated F32 runtime alone.
import builtins as _b
import json, struct, sys
${pythonF32Runtime}

OPS = {
${ops}
}
INPUT = json.loads(sys.argv[1])

def raises(error, function, *args):
    try:
        function(*args)
    except error:
        return
    raise AssertionError((function, args))

def is_nan(x):
    return struct.pack('>d', x).hex() == '7ff8000000000000'

${body}
`;
  const result = run([python!, "-I", "-S", "-B", "-c", code, JSON.stringify(input)]);
  expect(result.exitCode, result.stderr.toString()).toBe(0);
}

// Each row is an operation, its arguments and its answer. A float is its bits.
// Python raises an error for many of these, or loses the sign of a zero.
const EDGES: readonly (readonly [op: string, args: readonly number[], answer: number | boolean])[] = [
  ["F32.div", [ONE, 0], INF], ["F32.div", [NEG_ONE, 0], NEG_INF], ["F32.div", [ONE, NEG_ZERO], NEG_INF],
  ["F32.div", [NEG_INF, NEG_ZERO], INF], ["F32.div", [0, 0], NAN], ["F32.div", [0, NEG_ZERO], NAN],
  ["F32.div", [NAN, 0], NAN], ["F32.div", [INF, INF], NAN], ["F32.div", [NEG_ONE, INF], NEG_ZERO],
  ["F32.div", [ONE, 0x40400000], 0x3eaaaaab],
  // The least subnormal: a half goes to the even neighbor, and three halves go up.
  ["F32.div", [1, TWO], 0], ["F32.div", [0x80000001, TWO], NEG_ZERO], ["F32.div", [3, TWO], 2],
  ["F32.mul", [0x00800000, HALF], 0x00400000], ["F32.mul", [0, NEG_ONE], NEG_ZERO], ["F32.mul", [INF, 0], NAN],
  ["F32.mul", [MAX, TWO], INF], ["F32.mul", [MAX, NEG_TWO], NEG_INF],
  ["F32.add", [NEG_ZERO, 0], 0], ["F32.add", [NEG_ZERO, NEG_ZERO], NEG_ZERO], ["F32.add", [INF, NEG_INF], NAN],
  // Half of the last digit of the greatest finite number rounds to infinity.
  ["F32.add", [MAX, 0x73000000], INF], ["F32.add", [MAX, 0x72ffffff], MAX],
  ["F32.sub", [ONE, ONE], 0], ["F32.sub", [NEG_ZERO, 0], NEG_ZERO], ["F32.sub", [0x3f800001, ONE], 0x34000000],
  ["F32.mod", [0x40a00000, 0], NAN], ["F32.mod", [INF, ONE], NAN], ["F32.mod", [ONE, NEG_INF], ONE], ["F32.mod", [NAN, ONE], NAN],
  ["F32.mod", [0xc0a00000, 0x40400000], NEG_TWO], ["F32.mod", [0xc0800000, TWO], NEG_ZERO], ["F32.mod", [NEG_ZERO, ONE], NEG_ZERO],
  ["F32.neg", [0], NEG_ZERO], ["F32.neg", [NEG_ZERO], 0], ["F32.neg", [NAN], NAN], ["F32.abs", [NEG_ZERO], 0], ["F32.abs", [NEG_INF], INF],
  ["F32.sqrt", [NEG_ONE], NAN], ["F32.sqrt", [NEG_ZERO], NEG_ZERO], ["F32.sqrt", [INF], INF], ["F32.sqrt", [TWO], 0x3fb504f3], ["F32.sqrt", [1], 0x1a3504f3],
  ["F32.floor", [NEG_ZERO], NEG_ZERO], ["F32.floor", [NEG_HALF], NEG_ONE], ["F32.floor", [NEG_INF], NEG_INF], ["F32.floor", [NAN], NAN], ["F32.floor", [MAX], MAX],
  ["F32.ceil", [NEG_HALF], NEG_ZERO], ["F32.ceil", [1], ONE], ["F32.ceil", [INF], INF],
  ["F32.trunc", [NEG_HALF], NEG_ZERO], ["F32.trunc", [0xc0200000], NEG_TWO], ["F32.trunc", [HALF], 0],
  ["F32.exp", [THOUSAND], INF], ["F32.exp", [NEG_THOUSAND], 0], ["F32.exp", [NEG_INF], 0], ["F32.exp", [ONE], 0x402df854], ["F32.exp", [0x42c80000], INF],
  ["F32.log", [0], NEG_INF], ["F32.log", [NEG_ZERO], NEG_INF], ["F32.log", [NEG_ONE], NAN], ["F32.log", [NEG_INF], NAN], ["F32.log", [INF], INF], ["F32.log", [ONE], 0],
  ["F32.log2", [NEG_ZERO], NEG_INF], ["F32.log2", [1], 0xc3150000], ["F32.log2", [NEG_ONE], NAN],
  ["F32.log10", [0], NEG_INF], ["F32.log10", [THOUSAND], 0x40400000], ["F32.log10", [NAN], NAN],
  ["F32.sin", [INF], NAN], ["F32.sin", [NEG_ZERO], NEG_ZERO], ["F32.cos", [NEG_INF], NAN], ["F32.cos", [0], ONE], ["F32.tan", [INF], NAN], ["F32.tan", [NEG_ZERO], NEG_ZERO],
  ["F32.asin", [TWO], NAN], ["F32.asin", [ONE], 0x3fc90fdb], ["F32.acos", [NEG_TWO], NAN], ["F32.acos", [NEG_ONE], 0x40490fdb], ["F32.atan", [NEG_INF], 0xbfc90fdb],
  ["F32.sinh", [NEG_THOUSAND], NEG_INF], ["F32.sinh", [THOUSAND], INF], ["F32.cosh", [NEG_THOUSAND], INF], ["F32.cosh", [NEG_INF], INF], ["F32.tanh", [NEG_INF], NEG_ONE], ["F32.tanh", [NAN], NAN],
  ["F32.atan2", [0, NEG_ZERO], 0x40490fdb], ["F32.atan2", [NEG_ZERO, NEG_ZERO], 0xc0490fdb], ["F32.atan2", [NEG_ZERO, 0], NEG_ZERO],
  ["F32.atan2", [INF, NEG_INF], 0x4016cbe4], ["F32.atan2", [NAN, ONE], NAN], ["F32.atan2", [ONE, NAN], NAN],
  ["F32.pow", [ONE, NAN], ONE], ["F32.pow", [NAN, NEG_ZERO], ONE], ["F32.pow", [NAN, ONE], NAN], ["F32.pow", [TWO, NAN], NAN], ["F32.pow", [NEG_ONE, INF], ONE],
  ["F32.pow", [0, NEG_ONE], INF], ["F32.pow", [NEG_ZERO, NEG_ONE], NEG_INF], ["F32.pow", [NEG_ZERO, NEG_TWO], INF], ["F32.pow", [NEG_ZERO, NEG_HALF], INF],
  // Python 3.9 and 3.10 raise an error for these two.
  ["F32.pow", [0, NEG_INF], INF], ["F32.pow", [NEG_ZERO, NEG_INF], INF], ["F32.pow", [NEG_ZERO, INF], 0],
  ["F32.pow", [NEG_TWO, HALF], NAN], ["F32.pow", [NEG_INF, 0xc0400000], NEG_ZERO],
  // The first two fit in 64 bits but not in 32. The others fit in neither.
  ["F32.pow", [NEG_TWO, 0x43010000], NEG_INF], ["F32.pow", [NEG_TWO, 0x43000000], INF],
  ["F32.pow", [NEG_MAX, 0x41100000], NEG_INF], ["F32.pow", [NEG_MAX, 0x41200000], INF],
  ["F32.is_eq", [0, NEG_ZERO], true], ["F32.is_eq", [NAN, NAN], false], ["F32.is_ne", [NAN, NAN], true], ["F32.is_ne", [0, NEG_ZERO], false],
  ["F32.is_lt", [NEG_INF, INF], true], ["F32.is_lt", [NAN, ONE], false], ["F32.is_le", [NAN, NAN], false], ["F32.is_le", [NEG_ZERO, 0], true],
  ["F32.is_gt", [1, 0], true], ["F32.is_gt", [ONE, NAN], false], ["F32.is_ge", [NAN, NAN], false], ["F32.is_ge", [0, NEG_ZERO], true],
  // Ties go to the even neighbor.
  ["U32.to_f32", [16777217], 0x4b800000], ["U32.to_f32", [16777219], 0x4b800002], ["U32.to_f32", [2 ** 32 - 1], TWO_TO_32], ["U32.to_f32", [0], 0],
  ["F32.from_nat", [16777217], 0x4b800000], ["F32.from_nat", [2 ** 48 - 1], 0x57800000], ["F32.from_nat", [2 ** 47 + 2 ** 23 + 1], 0x57000001],
  ["F32.to_u32", [0x3f7fffff], 0], ["F32.to_u32", [NEG_ONE], 0], ["F32.to_u32", [NEG_HALF], 0], ["F32.to_u32", [NAN], 0], ["F32.to_u32", [INF], 0], ["F32.to_u32", [NEG_INF], 0],
  ["F32.to_u32", [TWO_TO_32], 0], ["F32.to_u32", [0x4f7fffff], 4294967040], ["F32.to_u32", [0x40200000], 2],
  ["F32.bits", [NEG_ZERO], NEG_ZERO], ["F32.bits", [NAN], NAN], ["F32.bits", [1], 1], ["F32.bits", [NEG_INF], NEG_INF],
  [OF_BITS, [NEG_ZERO], NEG_ZERO], [OF_BITS, [0xff812345], NAN], [OF_BITS, [0x7f800001], NAN], [OF_BITS, [0x007fffff], 0x007fffff],
];

test("each F32 operation of the IR has a Python expression, and nothing else has", () => {
  for (const [op, { args }] of Object.entries(F32_OPERATIONS)) {
    expect(primitive(op), op).toContain("x");
    expect(pythonF32Primitive(op, PARAMS.slice(0, args.length - 1)), op).toBeUndefined();
    expect(pythonF32Primitive(op, [...PARAMS.slice(0, args.length), "z"]), op).toBeUndefined();
    expect(EDGES.some(([name]) => name === op), op).toBe(true);
  }
  for (const op of ["U32.add", "F32.of_bits", "F32.show", "F32.read", "constructor", "__proto__", "toString", ""]) {
    for (const args of [[], ["x"], ["x", "y"]]) expect(pythonF32Primitive(op, args), op).toBeUndefined();
  }
});

test.if(Boolean(python))("the runtime imports only math and struct, and binds only _f32_ names", () => {
  check(`import ast
tree = ast.parse(INPUT)
names = set()
for node in tree.body:
    if isinstance(node, ast.FunctionDef):
        names.add(node.name)
    elif isinstance(node, ast.Assign):
        names.update(target.id for target in node.targets)
    elif isinstance(node, ast.Import):
        names.update(alias.asname for alias in node.names)
        assert {alias.name for alias in node.names} <= {'math', 'struct'}
    else:
        raise AssertionError(ast.dump(node))
# A generated function can be called _f32, but never _f32_ and more.
assert names and all(name.startswith('_f32_') for name in names), names
free = {node.id for node in ast.walk(tree) if isinstance(node, ast.Name)} - names
assert free <= {'_b', 'x', 'y', 'n', 'bits', 'function'}, free
`, pythonF32Runtime);
});

test.if(Boolean(python))("signed zeros, infinities, NaN, subnormals, conversions and elementary functions", () => {
  check(`
def decode(kind, x):
    return struct.unpack('>f', struct.pack('>I', x))[0] if kind == 'F32' else x

for op, kinds, result, args, answer in INPUT:
    value = OPS[op](*map(decode, kinds, args))
    assert type(value) is {'F32': float, 'U32': int, 'Bool': bool}[result], (op, args, value)
    if result == 'F32':
        assert is_nan(value) if answer == 0x7fc00000 else value == decode('F32', answer), (op, args, value)
        value = struct.unpack('>I', struct.pack('>f', value))[0]
    assert value == answer, (op, args, value, answer)
`, EDGES.map(([op, args, answer]) => [op, F32_OPERATIONS[op]!.args.map(a => a.kind), F32_OPERATIONS[op]!.result.kind, args, answer]));
});

test.if(Boolean(python))("inputs round to 32 bits and other Python types are errors", () => {
  check(`
class Float(float):
    pass

for x, bits in [(0.1, 0x3dcccccd), (0.0, 0), (-0.0, 0x80000000), (1e39, 0x7f800000), (-1e39, 0xff800000),
                (1e-46, 0), (-1e-46, 0x80000000), (1e-45, 1), (float('inf'), 0x7f800000),
                (3.4028235677973366e38, 0x7f800000), (3.4028235677973362e38, 0x7f7fffff), (float('nan'), 0x7fc00000)]:
    assert _f32_bits(x) == bits, x
    assert struct.pack('>f', _f32_input(x)) == struct.pack('>I', bits), x
    assert is_nan(_f32_input(x)) if x != x else _f32_input(x) == _f32_from_bits(bits), x
for bits in (0xfff8000000000000, 0x7ff0000000000001, 0xffffffffffffffff):
    x = struct.unpack('>d', struct.pack('>Q', bits))[0]
    assert is_nan(_f32_input(x)) and _f32_bits(x) == 0x7fc00000
    for op in ('F32.neg', 'F32.abs', 'F32.floor', 'F32.sqrt', 'F32.exp', 'F32.log', 'F32.cosh'):
        assert is_nan(OPS[op](x)), op
for x in (0, 1, True, None, '1.0', Float(1.0), 1 + 0j):
    raises(TypeError, _f32_input, x)
    raises(TypeError, _f32_bits, x)
for x in (True, 1.0, None, '1'):
    raises(TypeError, _f32_from_bits, x)
for x in (-1, 2**32):
    raises(OverflowError, _f32_from_bits, x)
`);
});

test.if(Boolean(python))("an operand that is itself an expression stays whole and runs once", () => {
  check(`
count = 0
def two():
    global count
    count += 1
    return 2.0
assert ${primitive("F32.sub", ["8.0", "1.0 - 3.0"])} == 10.0
assert ${primitive("F32.neg", ["1.0 - 3.0"])} == 2.0
assert ${primitive("F32.is_lt", ["5.0 if INPUT else 1.0", "3.0"])} is True
assert ${primitive("F32.pow", ["two()", "two()"])} == 4.0 and count == 2
`);
});

// Run a Bend kernel with one function per operation through the actual CLI.
const functionName = (op: string) => op.toLowerCase().replace(/\W/g, "_");
const program = `import Base\n${Object.entries(F32_OPERATIONS).map(([op, { args, result }]) => {
  const params = args.map((a, i) => `${PARAMS[i]}: ${a.kind}`).join(", ");
  const body = op === OF_BITS ? "match x:\n    case U32{w}:\n      F32{w}" : `${op}(${PARAMS.slice(0, args.length).join(", ")})`;
  return `\ndef ${functionName(op)}(${params}) -> ${result.kind}:\n  ${body}\n`;
}).join("")}\ndef same(n: Nat) -> Nat:\n  n\n`;

const float = (bits: number) => ({ f32: `0x${bits.toString(16).padStart(8, "0")}` as const });
const CASES = EDGES.map(([op, args, answer]) => {
  const { args: types, result } = F32_OPERATIONS[op]!;
  return {
    fn: functionName(op), args: args.map((x, i) => types[i]!.kind === "F32" ? float(x) : x),
    expected: result.kind === "F32" ? float(Number(answer)) : answer,
  };
});

function fixture(dir: string) {
  const files = { kernel: join(dir, "sample.bend"), crate: join(dir, "crate"), casesFile: join(dir, "cases.json") };
  writeFileSync(files.kernel, program);
  const result = run([process.execPath, join(import.meta.dir, "cli.ts"), "--structural", "--wasm", "--python", "--kernel", files.kernel, "--out", files.crate]);
  expect(result.exitCode, result.stderr.toString()).toBe(0);
  const module = join(files.crate, pythonPath);
  const generated = readFileSync(module, "utf8");
  const compare = (cases: unknown, extra = "") => {
    writeFileSync(files.casesFile, JSON.stringify(cases));
    writeFileSync(module, generated + "\n" + extra);
    return compareTargets({ ...files, python: true });
  };
  return { compare };
}

test.if(Boolean(python) && hasWasm)("Bend native, Rust, Wasm and Python agree on the bits of each edge, and see no expected answer", async () => {
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-python-f32-"));
  const { compare } = fixture(work.path);
  const cases = [...CASES, { fn: "same", args: [2 ** 48 - 1], expected: 2 ** 48 - 1 }];
  const rows = await compare(cases, `import json
with open('python-calls.json', encoding='utf-8') as _calls:
    if any(set(call) != {'bend', 'rust', 'argTypes', 'resultType', 'args'} for call in json.load(_calls)):
        raise ValueError('Unexpected data for the Python module')
`);
  expect(rows).toHaveLength(cases.length);
  // Bend's C runtime can give another NaN. Python always gives the one of the target.
  expect(rows.map(row => row.python)).toEqual(cases.map(row => row.expected));
  expect(rows.map(row => row.resultType)).toContain("F32");
}, 90_000);

test.if(Boolean(python) && hasWasm)("a wrong, unrounded or mistyped Python answer fails the comparison", async () => {
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-python-f32-"));
  const { compare } = fixture(work.path);
  const row = (fn: string, args: readonly number[], expected: unknown) => ({ fn, args: args.map(float), expected });
  const first = row("f32_div", [ONE, 0], float(INF));
  const zero = row("f32_neg", [0], float(NEG_ZERO));
  const third = row("f32_div", [ONE, 0x40400000], float(0x3eaaaaab));
  const nan = row("f32_div", [0, 0], float(NAN));
  const two = row("f32_to_u32", [0x40200000], 2);

  // A wrong sign or digit, or an infinity for a NaN, is an answer: the runner names its case.
  for (const [wrong, body, answer] of [
    [zero, "FUNCTIONS['f32_neg'] = lambda x: x", float(0)],
    [third, "FUNCTIONS['f32_div'] = lambda x, y: _f32_from_bits(0x3eaaaaaa) if y else _f32_inf", float(0x3eaaaaaa)],
    [nan, "FUNCTIONS['f32_div'] = lambda x, y: _f32_inf", float(INF)],
    [two, "FUNCTIONS['f32_to_u32'] = lambda x: 3", 3],
  ] as const) {
    await expect(compare([first, wrong], body)).rejects.toMatchObject({ caseNumber: 2, result: { ...wrong, python: answer } });
  }
  // The driver refuses a value that packing would change, and any other Python type.
  for (const [wrong, body, reason] of [
    [third, "FUNCTIONS['f32_div'] = lambda x, y: x / y if y else _f32_inf", /Python: [\s\S]*F32 from f32_div is not a binary32 value/],
    [nan, "FUNCTIONS['f32_div'] = lambda x, y: -_f32_nan if x == 0 else _f32_inf", /Python: [\s\S]*or the canonical NaN/],
    [zero, "FUNCTIONS['f32_neg'] = lambda x: 0", /Python: [\s\S]*Expected F32 from f32_neg, got int/],
    [two, "FUNCTIONS['f32_to_u32'] = lambda x: 2.0", /Python: [\s\S]*Expected U32 from f32_to_u32, got float/],
    [row("f32_is_ne", [NAN, NAN], true), "FUNCTIONS['f32_is_ne'] = lambda x, y: 1", /Python: [\s\S]*Expected Bool from f32_is_ne, got int/],
    [row("f32_is_ne", [NAN, NAN], true), "del FUNCTIONS['f32_is_ne']", /Python: [\s\S]*KeyError: 'f32_is_ne'/],
  ] as const) {
    await expect(compare([first, wrong], body)).rejects.toThrow(reason);
  }
}, 180_000);
