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
`;
const month = { fn: "afterMonth", args: [120, 80, 40], expected: 80 };
const keep = { fn: "keep", args: [7], expected: 7 };

for (const [value, reason] of [
  ["7.00000000000000001", /integer literals/],
  ['8,"expect\\u0065d":7', /Duplicate key/],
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
] as const) {
  test(`comparison refuses ${label} before starting a target`, async () => {
    await expect(compareTargets(fixture(input))).rejects.toThrow(/nonempty JSON array|expected .*Nat/);
  });
}

for (const [label, row, reason] of [
  ["code in a name", { ...keep, fn: "keep(7n))\n" }, /not an exported Nat function/],
  ["inherited name", { ...keep, fn: "constructor" }, /not an exported Nat function/],
  ["non-Nat argument", { ...keep, fn: "word" }, /not an exported Nat function/],
  ["non-Nat result", { ...keep, fn: "empty" }, /not an exported Nat function/],
  ["extra argument", { ...keep, args: [7, 9] }, /arity 1, got 2/],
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

test.if(hasWasm)("a missing emitted binary cannot pass on native and Rust answers alone", async () => {
  const files = fixture([month]);
  emit(files, true);
  unlinkSync(join(files.crate, "wasm/index.wasm"));
  await expect(compareTargets(files)).rejects.toThrow(/Wasm:[\s\S]*index\.wasm/);
}, 60_000);
