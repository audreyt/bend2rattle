// not Bend: integration test suite driving the Bend-proved base_unsafe policy and CLI/read-back paths.
import { expect, test } from "bun:test";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { verifyPolicyProof } from "../../scripts/build-policy.ts";
import { compiler } from "../book.ts";
import { roundtrip } from "../roundtrip.ts";
import { resolveAnTT } from "../../src/antt_lock.ts";
import { emitRattleCrate } from "../../src/emit_rattle.ts";
import { extractIrModule } from "../../src/ir.ts";
import { loadVerifiedBendBundle } from "../../src/loader.ts";
import { wasmModule } from "../../src/wasm.ts";
import type { AssuranceV1 } from "../../src/verify_report.ts";
import { checkBaseUnsafe, checkReadbackBaseUnsafe, isNatTableAllowed } from "./base_unsafe_policy.ts";

const root = resolve(import.meta.dir, "../..");
const cli = join(root, "src/cli.ts");
const compilerLockPath = join(root, "bend-compiler.lock.json");
const hasAnTT = Boolean(resolveAnTT());
// The normal source suite also runs before CI installs the Wasm standard library.
const wasmLib = Bun.spawnSync([process.env.RUSTC ?? "rustc", "--print", "target-libdir", "--target=wasm32-unknown-unknown"], {
  env: process.env,
  stdin: "ignore",
  stdout: "pipe",
  stderr: "pipe",
  timeout: 10_000,
});
const hasWasm = wasmLib.success && existsSync(wasmLib.stdout.toString().trim());

const D01_KERNEL = `import Base

def take(r: Array<U32> & U32) -> U32:
  (b, v) = r
  v

def filled() -> Array<U32>:
  a = [7 : U32^2n]
  a1 = Array.set(U32, a, 0, 11)
  a2 = Array.set(U32, a1, 1, 22)
  a3 = Array.set(U32, a2, 2, 33)
  Array.set(U32, a3, 3, 44)

def four() -> Nat:
  U32.to_nat(take(Array.get_unchecked(U32, filled(), 4)))

def four_wrapped() -> Nat:
  U32.to_nat(take(Array.get(U32, filled(), 4)))
`;

const D01_LAWS = `import Base
import ./kernel.bend as K

law four_is_eleven:
  {K.four() == 11n : Nat}

law same_as_get:
  {K.four() == K.four_wrapped() : Nat}
`;

const SAFE_ARRAY_GET_KERNEL = `import Base

def take(r: Array<U32> & U32) -> U32:
  (b, v) = r
  v

def filled() -> Array<U32>:
  a = [7 : U32^2n]
  a1 = Array.set(U32, a, 0, 11)
  a2 = Array.set(U32, a1, 1, 22)
  a3 = Array.set(U32, a2, 2, 33)
  Array.set(U32, a3, 3, 44)

def four_wrapped() -> Nat:
  U32.to_nat(take(Array.get(U32, filled(), 4)))
`;

const SAFE_ARRAY_GET_LAWS = `import Base
import ./kernel.bend as K

law four_wrapped_is_eleven:
  {K.four_wrapped() == 11n : Nat}
`;

function runCli(cwd: string, args: readonly string[]) {
  const proc = Bun.spawnSync([process.execPath, cli, ...args], {
    cwd,
    env: { ...process.env, TMPDIR: cwd, BUN_RUNTIME_TRANSPILER_CACHE_PATH: "0" },
    stdin: "ignore",
    stdout: "pipe",
    stderr: "pipe",
    timeout: 60_000,
  });
  return { code: proc.exitCode, out: proc.stdout.toString(), err: proc.stderr.toString() };
}

test("Bend policy proof checks with zero holes/unsafe and rejects mutated laws", async () => {
  const { result } = await verifyPolicyProof();
  expect(result.hols).toBe(0);
  expect(result.files).toBe(4);
  expect(result.defs).toBeGreaterThanOrEqual(30);

  const src = readFileSync(join(root, "checker/policy/base_unsafe.bend"), "utf8");
  const allowUnchecked = src.replace(
    "case ArrayGetUnchecked{} _:\n      RefuseUnchecked{}\n    case ArrayFork{} StructuralNoLaws{}:",
    "case ArrayGetUnchecked{} _:\n      Allow{}\n    case ArrayFork{} StructuralNoLaws{}:",
  );
  expect(allowUnchecked).not.toBe(src);
  await expect(verifyPolicyProof({ "base_unsafe.bend": allowUnchecked })).rejects.toThrow(/Bend proof rejected/);

  const relaxTable = src.replace("def NAT_TABLE_MAX() -> Nat:\n  1024n", "def NAT_TABLE_MAX() -> Nat:\n  4096n");
  expect(relaxTable).not.toBe(src);
  await expect(verifyPolicyProof({ "base_unsafe.bend": relaxTable })).rejects.toThrow(/Bend proof rejected/);

  const buildCheck = Bun.spawnSync([process.execPath, join(root, "scripts/build-policy.ts"), "--check"], {
    cwd: root,
    stdin: "ignore",
    stdout: "pipe",
    stderr: "pipe",
    timeout: 30_000,
  });
  expect(buildCheck.exitCode, buildCheck.stderr.toString()).toBe(0);
  expect(buildCheck.stdout.toString()).toContain("status=byte-identical");
}, 30_000);

test("compiled Bend policy enforces closed decisions for Base @unsafe and Nat tables", () => {
  for (const ctx of [
    { $: "StructuralNoLaws" },
    { $: "NonStructural" },
    { $: "VerifiedOrLaws" },
    { $: "ReadBack" },
  ] as const) {
    expect(checkBaseUnsafe("Array.get_unchecked", true, ctx)).toEqual({ $: "RefuseUnchecked" });
    expect(checkBaseUnsafe("Array.get", false, ctx)).toEqual({ $: "Allow" });
    expect(checkBaseUnsafe("Array.future_unchecked", true, ctx)).toEqual({ $: "RefuseUnsafe" });
  }
  expect(checkBaseUnsafe("Array.fork", true, { $: "StructuralNoLaws" })).toEqual({ $: "Allow" });
  expect(checkBaseUnsafe("Array.fork", true, { $: "NonStructural" })).toEqual({ $: "RefuseUnsafe" });
  expect(checkBaseUnsafe("Array.fork", true, { $: "VerifiedOrLaws" })).toEqual({ $: "RefuseUnsafe" });
  expect(checkReadbackBaseUnsafe("Array.get_unchecked", true, true)).toEqual({ $: "RefuseUnchecked" });
  expect(checkReadbackBaseUnsafe("Array.get_unchecked", true, false)).toEqual({ $: "RefuseUnchecked" });
  expect(checkReadbackBaseUnsafe("Array.fork", true, true)).toEqual({ $: "OutsideCells" });
  expect(checkReadbackBaseUnsafe("Array.fork", true, false)).toEqual({ $: "RefuseUnsafe" });
  expect(checkReadbackBaseUnsafe("Array.join", true, false)).toEqual({ $: "RefuseUnsafe" });
  expect(isNatTableAllowed(1024)).toBe(true);
  expect(isNatTableAllowed(1025)).toBe(false);
  expect(isNatTableAllowed(4000)).toBe(false);
});

test("D01: refuses Array.get_unchecked across structural, Wasm, Rust, read-back, laws-only and verify paths", () => {
  const dir = mkdtempSync(join(tmpdir(), "b2r-d01-"));
  try {
    const kernel = join(dir, "kernel.bend");
    const laws = join(dir, "LAWS.bend");
    writeFileSync(kernel, D01_KERNEL);
    writeFileSync(laws, D01_LAWS);

    for (const [label, args] of [
      ["--structural", ["--structural", "--kernel", kernel, "--crate-name", "d01_s", "--out", join(dir, "out_s")]],
      ["--structural --wasm", ["--structural", "--wasm", "--kernel", kernel, "--crate-name", "d01_w", "--out", join(dir, "out_w")]],
      ["--structural --read-back", ["--structural", "--read-back", "--require-core", "--kernel", kernel, "--crate-name", "d01_rb", "--out", join(dir, "out_rb")]],
      ["default", ["--kernel", kernel, "--crate-name", "d01_d", "--out", join(dir, "out_d")]],
    ] as const) {
      const res = runCli(dir, args);
      expect(res.code, label).toBe(1);
      expect(res.err, label).toContain("Array.get_unchecked");
    }

    const safeKernel = join(dir, "safe_only.bend");
    const guInLaws = join(dir, "gu_laws.bend");
    writeFileSync(safeKernel, SAFE_ARRAY_GET_KERNEL);
    writeFileSync(guInLaws, `import Base\nimport ./safe_only.bend as K\nlaw bad:\n  {U32.to_nat(K.take(Array.get_unchecked(U32, K.filled(), 4))) == 11n : Nat}\n`);
    const lawsOnlyRes = runCli(dir, ["--structural", "--kernel", safeKernel, "--laws", guInLaws, "--allow-unproved-laws", "--crate-name", "d01_l", "--out", join(dir, "out_l")]);
    expect(lawsOnlyRes.code).toBe(1);
    expect(lawsOnlyRes.err).toContain("Array.get_unchecked");

    if (hasAnTT) {
      const receipt = join(dir, "receipt.json");
      const vCore = runCli(dir, ["verify", kernel, "--proof", "antt", "--require-core", "--laws", laws, "--receipt", receipt]);
      expect(vCore.code).toBe(1);
      expect(vCore.err).toContain("Array.get_unchecked");
      expect(existsSync(receipt)).toBe(false);

      const vPlain = runCli(dir, ["verify", kernel, "--proof", "antt", "--laws", laws, "--receipt", receipt]);
      expect(vPlain.code).toBe(1);
      expect(vPlain.err).toContain("Array.get_unchecked");
      expect(existsSync(receipt)).toBe(false);
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}, 45_000);

test("D01 defense-in-depth: direct roundtrip refuses a forged crate certifying Array.get_unchecked or cell-less Array.fork", async () => {
  const engine = await compiler();
  const dir = mkdtempSync(join(tmpdir(), "b2r-d01-rb-"));
  try {
    const safeKernel = join(dir, "safe.bend");
    const safeOut = join(dir, "safe_out");
    writeFileSync(safeKernel, SAFE_ARRAY_GET_KERNEL);
    const emit = runCli(dir, ["--structural", "--kernel", safeKernel, "--crate-name", "safe_rb", "--out", safeOut]);
    expect(emit.code, emit.err).toBe(0);

    const badKernel = join(dir, "bad.bend");
    writeFileSync(badKernel, D01_KERNEL);
    const report = await roundtrip(engine, badKernel, safeOut);
    expect(report.unread.some((p) => p.name === "Array.get_unchecked")).toBe(true);
    expect(report.checkedBy).toBeUndefined();

    const forkKernel = join(dir, "fork.bend");
    writeFileSync(forkKernel, `${SAFE_ARRAY_GET_KERNEL}\ndef dup(a: Array<U32>) -> Array<U32> & Array<U32>:\n  Array.fork(U32, a)\n`);
    const forkReport = await roundtrip(engine, forkKernel, safeOut);
    expect(forkReport.unread.some((p) => p.name === "Array.fork")).toBe(true);
    expect(forkReport.checkedBy).toBeUndefined();

    // Even when a crate legitimately carries Cells, verified/laws read-back must refuse Array.fork.
    const cellsOut = join(dir, "cells_out");
    const cellsEmit = runCli(dir, ["--structural", "--kernel", forkKernel, "--crate-name", "cells_rb", "--out", cellsOut]);
    expect(cellsEmit.code, cellsEmit.err).toBe(0);
    const cellsRejectUnsafe = await roundtrip(engine, forkKernel, cellsOut, { rejectUnsafe: true });
    expect(cellsRejectUnsafe.unread.some((p) => p.name === "Array.fork")).toBe(true);
    expect(cellsRejectUnsafe.checkedBy).toBeUndefined();
    const forkLaws = join(dir, "fork_laws.bend");
    writeFileSync(forkLaws, "import Base\nimport ./fork.bend as K\n\nlaw ok:\n  {K.four_wrapped() == 11n : Nat}\n");
    const cellsWithLaws = await roundtrip(engine, forkKernel, cellsOut, { laws: forkLaws });
    expect(cellsWithLaws.unread.some((p) => p.name === "shared arrays")).toBe(true);
    expect(cellsWithLaws.checkedBy).toBeUndefined();
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}, 30_000);

test("D01 positive control: safe Array.get stays accepted across structural, Rust, read-back and verify", async () => {
  const dir = mkdtempSync(join(tmpdir(), "b2r-safe-get-"));
  try {
    const kernel = join(dir, "kernel.bend");
    const laws = join(dir, "LAWS.bend");
    const out = join(dir, "out");
    writeFileSync(kernel, SAFE_ARRAY_GET_KERNEL);
    writeFileSync(laws, SAFE_ARRAY_GET_LAWS);

    const emit = runCli(dir, ["--structural", "--read-back", "--require-core", "--kernel", kernel, "--crate-name", "safe_get", "--out", out]);
    expect(emit.code, emit.err).toBe(0);

    const bundle = await loadVerifiedBendBundle({ compilerLockPath, kernelPath: kernel, structural: true });
    const ir = extractIrModule(bundle, { structural: true });
    const rattle = emitRattleCrate(bundle, ir, { crateName: "safe_get" }).files.find((f) => f.relPath === "src/kernel.rt")!.content;
    const kernelRs = wasmModule(bundle, ir, rattle).files.find((f) => f.relPath === "wasm/kernel.rs")!.content;
    const rustKernel = join(dir, "kernel.rs");
    const rustMain = join(dir, "main.rs");
    const rustBin = join(dir, "rust_check");
    writeFileSync(rustKernel, kernelRs);
    writeFileSync(rustMain, `#[path = ${JSON.stringify(rustKernel)}]\nmod kernel;\nfn main() { println!("{}", kernel::four_wrapped()); }\n`);
    const rustc = Bun.spawnSync(["rustc", "--edition=2021", "-Coverflow-checks=on", rustMain, "-o", rustBin], {
      cwd: dir,
      stdin: "ignore",
      stdout: "pipe",
      stderr: "pipe",
      timeout: 30_000,
    });
    expect(rustc.exitCode, rustc.stderr.toString()).toBe(0);
    const rustRun = Bun.spawnSync([rustBin], { cwd: dir, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 10_000 });
    expect(rustRun.exitCode, rustRun.stderr.toString()).toBe(0);
    expect(rustRun.stdout.toString().trim()).toBe("11");

    if (hasAnTT) {
      const vRes = runCli(dir, ["verify", kernel, "--proof", "antt", "--require-core", "--laws", laws]);
      expect(vRes.code, vRes.err).toBe(0);
      const parsed: AssuranceV1 = JSON.parse(vRes.out);
      expect(parsed.status).toBe("passed");
      expect(parsed.requireCore).toBe(true);
      expect(parsed.antt.laws).toContainEqual(expect.objectContaining({ name: "four_wrapped_is_eleven", status: "proved" }));
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}, 45_000);

test.if(hasWasm)("D01 positive control (Wasm): safe Array.get compiles to Wasm and matches across native, wasm and rust", () => {
  const dir = mkdtempSync(join(tmpdir(), "b2r-safe-get-wasm-"));
  try {
    const kernel = join(dir, "kernel.bend");
    const laws = join(dir, "LAWS.bend");
    const out = join(dir, "out");
    writeFileSync(kernel, SAFE_ARRAY_GET_KERNEL);
    writeFileSync(laws, SAFE_ARRAY_GET_LAWS);

    const emitWasm = runCli(dir, ["--structural", "--read-back", "--require-core", "--wasm", "--kernel", kernel, "--crate-name", "safe_get", "--out", out]);
    expect(emitWasm.code, emitWasm.err).toBe(0);
    expect(emitWasm.out).toContain("WASM wasm/index.js");

    const wasmRun = Bun.spawnSync([process.execPath, "-e", `import k from ${JSON.stringify(join(out, "wasm/index.js"))}; console.log(String(k.four_wrapped()));`], {
      cwd: dir,
      stdin: "ignore",
      stdout: "pipe",
      stderr: "pipe",
      timeout: 15_000,
    });
    expect(wasmRun.exitCode, wasmRun.stderr.toString()).toBe(0);
    expect(wasmRun.stdout.toString().trim()).toBe("11");

    if (hasAnTT) {
      const casesFile = join(dir, "cases.json");
      writeFileSync(casesFile, JSON.stringify([{ fn: "four_wrapped", args: [], expected: 11 }]));
      const vRes = runCli(dir, ["verify", kernel, "--proof", "antt", "--require-core", "--laws", laws, "--compare", "native,wasm,rust", "--cases", casesFile]);
      expect(vRes.code, vRes.err).toBe(0);
      const parsed: AssuranceV1 = JSON.parse(vRes.out);
      expect(parsed.status).toBe("passed");
      expect(parsed.requireCore).toBe(true);
      expect(parsed.antt.laws).toContainEqual(expect.objectContaining({ name: "four_wrapped_is_eleven", status: "proved" }));
      expect(parsed.comparison?.results).toContainEqual(expect.objectContaining({
        fn: "four_wrapped",
        expected: 11,
        native: 11,
        rust: 11,
        wasm: 11,
      }));
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}, 45_000);

test("D05: refuses deep Nat literal tables (>1024) cleanly without stack overflow while accepting <=1024", () => {
  const dir = mkdtempSync(join(tmpdir(), "b2r-d05-"));
  try {
    for (const n of [1024, 4000, 5000, 6000]) {
      const k = join(dir, `nat_${n}.bend`);
      writeFileSync(k, `import Base\ndef hit(+x: Nat) -> Nat:\n  match x:\n    case ${n}n:\n      1n\n    case _:\n      0n\n`);
      const res = runCli(dir, ["--structural", "--kernel", k, "--crate-name", `nat_${n}`, "--out", join(dir, `out_${n}`)]);
      expect(res.code, `case ${n}n`).toBe(1);
      expect(res.err, `case ${n}n`).toContain("natural table too deep");
      expect(res.err, `case ${n}n`).not.toContain("Maximum call stack size exceeded");
    }

    for (const n of [300, 1023]) {
      const k = join(dir, `nat_${n}.bend`);
      writeFileSync(k, `import Base\ndef hit(+x: Nat) -> Nat:\n  match x:\n    case ${n}n:\n      1n\n    case _:\n      0n\n`);
      const res = runCli(dir, ["--structural", "--kernel", k, "--crate-name", `nat_${n}`, "--out", join(dir, `out_${n}`)]);
      expect(res.code, `case ${n}n: ${res.err}`).toBe(0);
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}, 45_000);
