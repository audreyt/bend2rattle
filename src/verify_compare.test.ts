import { expect, onTestFinished, test } from "bun:test";
import { copyFileSync, existsSync, mkdtempSync, rmSync, unlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compareTargets } from "./verify_compare.ts";

const source = `import Base

def afterMonth(+balance: Nat, reserve: Nat, +bill: Nat) -> Nat:
  available = Nat.sub(balance, reserve)
  Bool.pick(Nat, Nat.is_le(bill, available), Nat.sub(balance, bill), balance)

def keep(n: Nat) -> Nat:
  n

def word(n: U32) -> Nat:
  U32.to_nat(n)

def empty(n: Nat) -> Bool:
  Nat.is_le(n, 0n)

def grow(n: Nat) -> Nat:
  Nat.add(n, 1n)

def charArg(c: Char) -> U32:
  match c:
    case Chr{code}:
      code

def charResult(n: U32) -> Char:
  Chr{n}

def step(n: Nat, w: U32, inc: Bool, x: F32) -> U32:
  match inc:
    case True{}:
      U32.add(w, U32.add(U32.from_nat(n), F32.to_u32(x)))
    case False{}:
      w

def select(flag: Bool, x: F32, y: F32) -> F32:
  Bool.pick(F32, flag, x, y)

def divide(x: F32, y: F32) -> F32:
  F32.div(x, y)
`;
const month = { fn: "afterMonth", args: [120, 80, 40], expected: 80 };
const keep = { fn: "keep", args: [7], expected: 7 };
const float = (f32: `0x${string}`) => ({ f32 });
const positiveZero = float("0x00000000");
const negativeZero = float("0x80000000");
const positiveInfinity = float("0x7f800000");
const negativeInfinity = float("0xff800000");
const nan = float("0xff812345");

for (const [value, reason] of [
  ["7.00000000000000001", /integer literals/],
  ["7e0", /integer literals/],
  ['8,"expect\\u0065d":7', /Duplicate key/],
  ['{"f32":"0x00000000","f\\u00332":"0x80000000"}', /Duplicate key/],
] as const) {
  test(`a rounded or shadowed expected answer cannot certify a case: ${value}`, async () => {
    const files = fixture([]);
    writeFileSync(files.casesFile, `[{"fn":"keep","args":[7],"expected":${value}}]`);
    await expect(compareTargets(files)).rejects.toThrow(reason);
  });
}

function fixture(cases: unknown, program = source) {
  const dir = mkdtempSync(join(tmpdir(), "b2r-cases-"));
  onTestFinished(() => rmSync(dir, { recursive: true, force: true }));
  const kernel = join(dir, "sample.bend");
  const casesFile = join(dir, "cases.json");
  const crate = join(dir, "fresh crate");
  writeFileSync(kernel, program);
  writeFileSync(casesFile, JSON.stringify(cases));
  return { kernel, casesFile, crate };
}

function emit({ kernel, crate }: ReturnType<typeof fixture>, wasm: boolean) {
  const result = Bun.spawnSync([process.execPath, join(import.meta.dir, "cli.ts"), "--structural", "--read-back",
    ...(wasm ? ["--wasm"] : []), "--kernel", kernel, "--out", crate], {
    env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 30_000,
  });
  expect(result.exitCode, result.stderr.toString()).toBe(0);
}

for (const [label, input] of [
  ["empty cases", []], ["non-array", keep], ["missing expected", [{ fn: "keep", args: [7] }]],
  ["string answer", [{ ...keep, expected: "7" }]], ["fraction", [{ ...keep, args: [1.5] }]],
  ["negative", [{ ...keep, args: [-1] }]], ["out of range", [{ ...keep, args: [2 ** 48] }]],
  ["source as an argument", [{ ...keep, args: ["7n)"] }]],
  ["short F32 bits", [{ ...keep, expected: float("0x800") }]],
  ["non-hex F32 bits", [{ ...keep, expected: float("0x8000000z") }]],
  ["extra field in F32", [{ ...keep, expected: { ...negativeZero, sign: true } }]],
  ["source in F32 bits", [{ ...keep, expected: float('0x00000000"}') }]],
] as const) {
  test(`comparison refuses ${label} before starting a target`, async () => {
    await expect(compareTargets(fixture(input))).rejects.toThrow(/nonempty JSON array|expected .*Nat/);
  });
}

for (const [label, row, reason] of [
  ["code in a name", { ...keep, fn: "keep(7n))\n" }, /not an exported scalar function/],
  ["inherited name", { ...keep, fn: "constructor" }, /not an exported scalar function/],
  ["non-scalar argument", { ...keep, fn: "charArg" }, /not an exported scalar function/],
  ["non-scalar result", { ...keep, fn: "charResult" }, /not an exported scalar function/],
  ["extra argument", { ...keep, args: [7, 9] }, /arity 1, got 2/],
  ["U32 argument overflow", { ...keep, fn: "word", args: [2 ** 32] }, /argument 1 must be U32/],
  ["U32 expected overflow", { fn: "step", args: [1, 2, false, negativeZero], expected: 2 ** 32 }, /answer must be U32/],
  ["non-Nat argument to Nat", { ...keep, args: [true] }, /argument 1 must be Nat/],
  ["numeric answer for Bool", { fn: "empty", args: [0], expected: 1 }, /answer must be Bool/],
  ["numeric argument for Bool", { fn: "select", args: [0, positiveZero, negativeZero], expected: negativeZero }, /argument 1 must be Bool/],
  ["numeric argument for F32", { fn: "select", args: [true, 0x80000000, positiveZero], expected: negativeZero }, /argument 2 must be F32/],
  ["numeric answer for F32", { fn: "select", args: [true, positiveZero, negativeZero], expected: 0 }, /answer must be F32/],
] as const) {
  test(`comparison refuses ${label} even after a valid case`, async () => {
    const files = fixture([month, row]);
    emit(files, false);
    await expect(compareTargets(files)).rejects.toThrow(reason);
  });
}

// The normal source suite also runs before CI installs the Wasm standard library.
const lib = Bun.spawnSync([process.env.RUSTC ?? "rustc", "--print", "target-libdir", "--target=wasm32-unknown-unknown"], {
  env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 10_000,
});
const hasWasm = lib.success && existsSync(lib.stdout.toString().trim());

test.if(hasWasm)("native Bend, projected Rust and emitted Wasm agree in case order through the 48-bit limit", async () => {
  const max = 2 ** 48 - 1;
  const wide = { fn: "keep", args: [max], expected: max };
  const zero = { fn: "afterMonth", args: [5, 0, 5], expected: 0 };
  const files = fixture([month, wide, zero, month]);
  emit(files, true);
  const rows = await compareTargets(files);
  expect(rows).toMatchObject([
    { ...month, native: 80, rust: 80, wasm: 80, nativeBackend: "bend-c" },
    { ...wide, native: max, rust: max, wasm: max },
    { ...zero, native: 0, rust: 0, wasm: 0 },
    { ...month, native: 80, rust: 80, wasm: 80 },
  ]);
}, 60_000);

test.if(hasWasm)("mixed scalar signatures compare real unsigned, boolean and binary32 values on all three backends", async () => {
  const maxU32 = 2 ** 32 - 1;
  const maxFinite = float("0x7f7fffff");
  const minSubnormal = float("0x00000001");
  const onePlusUlp = float("0x3F800001");
  const cases = [
    { fn: "word", args: [maxU32], expected: maxU32, argTypes: ["U32"], resultType: "Nat" },
    { fn: "empty", args: [0], expected: true, argTypes: ["Nat"], resultType: "Bool" },
    { fn: "empty", args: [3], expected: false, argTypes: ["Nat"], resultType: "Bool" },
    { fn: "step", args: [1, maxU32, true, onePlusUlp], expected: 1, argTypes: ["Nat", "U32", "Bool", "F32"], resultType: "U32" },
    { fn: "step", args: [1, maxU32, false, onePlusUlp], expected: maxU32, argTypes: ["Nat", "U32", "Bool", "F32"], resultType: "U32" },
    ...[
      [false, positiveZero, negativeZero, negativeZero],
      [true, positiveZero, negativeZero, positiveZero],
      [true, maxFinite, minSubnormal, maxFinite],
      [false, maxFinite, minSubnormal, minSubnormal],
      [true, positiveInfinity, negativeInfinity, positiveInfinity],
      [false, positiveInfinity, negativeInfinity, negativeInfinity],
      [true, float("0x3f800001"), positiveZero, float("0x3f800001")],
    ].map(([flag, x, y, expected]) => (
      { fn: "select", args: [flag, x, y], expected, argTypes: ["Bool", "F32", "F32"], resultType: "F32" }
    )),
  ];
  const nanInput = { fn: "select", args: [true, nan, positiveZero], expected: nan };
  const nanOutput = { fn: "divide", args: [positiveZero, positiveZero], expected: nan };
  const files = fixture([...cases.map(({ fn, args, expected }) => ({ fn, args, expected })), nanInput, nanOutput]);
  emit(files, true);
  const rows = await compareTargets(files);
  expect(rows.slice(0, -2)).toMatchObject(cases.map(row => ({
    ...row, native: row.expected, rust: row.expected, wasm: row.expected,
    nativeBackend: "bend-c", rustBackend: "rustc-projection", wasmBackend: "wasm/index.wasm",
  })));
  const canonical = float("0x7fc00000");
  expect(rows.at(-2)).toMatchObject({ ...nanInput, native: canonical, rust: canonical, wasm: canonical });
  const nanRow = rows.at(-1);
  expect(nanRow).toMatchObject({ ...nanOutput, argTypes: ["F32", "F32"], resultType: "F32" });
  for (const actual of [nanRow?.native, nanRow?.rust, nanRow?.wasm]) {
    if (typeof actual !== "object") throw new TypeError("Expected a tagged F32 answer");
    expect(Number(actual.f32) & 0x7fffffff).toBeGreaterThan(0x7f800000);
  }
}, 60_000);

test.if(hasWasm)("changing only the emitted Wasm result from negative to positive zero fails", async () => {
  const row = { fn: "select", args: [true, negativeZero, positiveZero], expected: negativeZero };
  const files = fixture([month, row]);
  emit(files, true);
  const flipped = fixture([row], source.replace("Bool.pick(F32, flag, x, y)", "Bool.pick(F32, flag, y, x)"));
  emit(flipped, true);
  const binary = "wasm/index.wasm";
  copyFileSync(join(flipped.crate, binary), join(files.crate, binary));
  await expect(compareTargets(files)).rejects.toMatchObject({
    caseNumber: 2, result: { ...row, native: negativeZero, rust: negativeZero, wasm: positiveZero, resultType: "F32" },
  });
}, 60_000);

test.if(hasWasm)("a NaN expectation does not accept any backend returning infinity", async () => {
  const row = { fn: "select", args: [true, positiveInfinity, negativeInfinity], expected: nan };
  const files = fixture([month, row]);
  emit(files, true);
  await expect(compareTargets(files)).rejects.toMatchObject({
    caseNumber: 2,
    result: { ...row, native: positiveInfinity, rust: positiveInfinity, wasm: positiveInfinity, resultType: "F32" },
  });
}, 60_000);

test("a Nat calculation beyond the native limit fails instead of certifying a wrapped answer", async () => {
  const files = fixture([{ fn: "grow", args: [2 ** 48 - 1], expected: 0 }]);
  emit(files, false);
  await expect(compareTargets(files)).rejects.toMatchObject({ target: "Bend native" });
}, 60_000);

for (const [changed, results] of [
  ["expected", { expected: 8, native: 7, rust: 7, wasm: 7 }],
  ["native", { expected: 7, native: 8, rust: 7, wasm: 7 }],
  ["rust", { expected: 7, native: 7, rust: 8, wasm: 7 }],
  ["wasm", { expected: 7, native: 7, rust: 7, wasm: 8 }],
] as const) {
  test.if(hasWasm)(`a change to ${changed} alone rejects the second case and identifies its values`, async () => {
    const files = fixture([month, { ...keep, expected: results.expected }]);
    emit(files, true);
    const alternate = source.replace("  n\n", "  Nat.add(n, 1n)\n");
    switch (changed) {
      case "expected": break;
      case "native": writeFileSync(files.kernel, alternate); break;
      case "rust":
      case "wasm": {
        const other = fixture([keep], alternate);
        emit(other, true);
        const file = changed === "rust" ? "src/kernel.rt" : "wasm/index.wasm";
        copyFileSync(join(other.crate, file), join(files.crate, file));
        break;
      }
      default: throw new TypeError(changed satisfies never);
    }
    await expect(compareTargets(files)).rejects.toMatchObject({ caseNumber: 2, result: { ...keep, ...results } });
  }, 60_000);
}

// Bend's C backend refuses a definition with an arity over 247, so one
// expression cannot hold the answers to a full table of spreadsheet columns.
test.if(hasWasm)("702 cases keep their order and number on all three backends", async () => {
  const program = `import Base

def pack(q: Nat, r: Nat) -> Nat:
  match q:
    case 0n:
      Nat.add(65n, r)
    case 1n+p:
      Nat.add(Nat.mul(256n, Nat.add(65n, p)), Nat.add(65n, r))

def letters(+index: Nat) -> Nat:
  pack(Nat.div(index, 26n), Nat.mod(index, 26n))
`;
  const cases = Array.from({ length: 702 }, (_, i) => ({
    fn: "letters", args: [i], expected: (i < 26 ? 0 : (64 + Math.floor(i / 26)) * 256) + 65 + i % 26,
  }));
  const files = fixture(cases, program);
  emit(files, true);
  const results = await compareTargets(files);
  expect(results.map(({ args, native, rust, wasm }) => [args, native, rust, wasm]))
    .toEqual(cases.map(({ args, expected }) => [args, expected, expected, expected]));

  const wrong = cases.map((row, i) => (i === 650 ? { ...row, expected: row.expected + 1 } : row));
  writeFileSync(files.casesFile, JSON.stringify(wrong));
  await expect(compareTargets(files)).rejects.toMatchObject({ caseNumber: 651, result: { args: [650] } });
}, 120_000);

test.if(hasWasm)("a missing emitted binary cannot pass on native and Rust answers alone", async () => {
  const files = fixture([month]);
  emit(files, true);
  unlinkSync(join(files.crate, "wasm/index.wasm"));
  await expect(compareTargets(files)).rejects.toThrow(/Wasm:[\s\S]*index\.wasm/);
}, 60_000);
