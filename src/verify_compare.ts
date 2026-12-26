import { mkdtempDisposableSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { defaultLock, loadVerifiedBendBundle, type LoadedBendBundle, type LTerm } from "./loader.ts";
import { plainRust } from "./plain-rust.ts";
import { isRecord } from "./prove_input.ts";
import { telescope } from "./structural.ts";
import { planJson } from "./verify_json.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";

type CompareOptions = {
  readonly kernel: string;
  readonly crate: string;
  readonly casesFile: string;
};

type Case = {
  readonly fn: string;
  readonly args: readonly number[];
  readonly expected: number;
};

// Bend's native runtime stops at 48 bits, before either Rust or the Wasm host does.
function nat(value: unknown): value is number {
  return typeof value === "number" && Number.isSafeInteger(value) && value >= 0 && value < 2 ** 48;
}

function readCases(file: string): readonly Case[] {
  const input = planJson(readFileSync(file, "utf8"), file);
  if (!Array.isArray(input) || !input.length) throw new TypeError("Comparison cases must be a nonempty JSON array.");
  return input.map((row: unknown, i) => {
    if (!isRecord(row) || Object.keys(row).length !== 3 || typeof row.fn !== "string" || !row.fn ||
        !Array.isArray(row.args) || !row.args.every(nat) || !nat(row.expected)) {
      throw new TypeError(`Case ${i + 1}: expected {fn: string, args: Nat[], expected: Nat} with Nat below 2^48.`);
    }
    return { fn: row.fn, args: row.args, expected: row.expected };
  });
}

function rustNames(crate: string): ReadonlyMap<string, string> {
  const manifest: unknown = JSON.parse(readFileSync(join(crate, "bend2rattle.manifest.json"), "utf8"));
  if (!isRecord(manifest) || !Array.isArray(manifest.runtime_defs)) throw new TypeError("Missing runtime_defs in manifest.");
  const names = new Map<string, string>();
  for (const entry of manifest.runtime_defs) {
    if (!isRecord(entry) || typeof entry.bend_name !== "string" || typeof entry.rust_name !== "string" ||
        !/^[A-Za-z_]\w*$/.test(entry.rust_name) || names.has(entry.bend_name)) {
      throw new TypeError("Invalid or ambiguous runtime definition in manifest.");
    }
    names.set(entry.bend_name, entry.rust_name);
  }
  return names;
}

// Case strings are lookup keys only. The two drivers use identifiers from the
// checked book and the fresh translation, never a spelling supplied by a case.
function bind(cases: readonly Case[], bundle: LoadedBendBundle, crate: string) {
  const names = rustNames(crate);
  const targets = new Map<string, { readonly bend: string; readonly rust: string; readonly arity: number }>();
  const isNat = (t: LTerm) => t.$ === "Ref" && t.k === "Nat";
  for (const [bend, def] of Object.entries(bundle.book.tlds)) {
    if (bundle.libraryNames.has(bend) || def.$ !== "Def" || def.x || !/^[A-Za-z_]\w*(?:\.\w+)*$/.test(bend)) continue;
    const rust = names.get(bend);
    if (!rust) continue;
    const { binders, result } = telescope(bundle.bend.term_lower(def.T));
    if (def.n === binders.length && isNat(result) && binders.every(b => b.q.$ !== "None" && isNat(b.A))) {
      targets.set(bend, { bend, rust, arity: def.n });
    }
  }
  return cases.map(({ fn, args }, i) => {
    const target = targets.get(fn);
    if (!target) throw new Bend2RattleUnsupportedError(`case ${i + 1}`, `${JSON.stringify(fn)} is not an exported Nat function`);
    if (args.length !== target.arity) throw new TypeError(`Case ${i + 1}: ${fn} expects arity ${target.arity}, got ${args.length}.`);
    return { ...target, args };
  });
}

type Calls = ReturnType<typeof bind>;

class TargetError extends Error {
  readonly name = "TargetError";
  constructor(readonly target: string, reason: string) {
    super(`${target}: ${reason}`);
  }
}

class ComparisonMismatch extends Error {
  readonly name = "ComparisonMismatch";
  constructor(readonly caseNumber: number, readonly result: Case & {
    readonly native: number; readonly rust: number; readonly wasm: number;
  }) {
    super(`Case ${caseNumber} mismatch: ${JSON.stringify(result)}`);
  }
}

async function run(cwd: string, target: string, cmd: string[]): Promise<string> {
  await using child = Bun.spawn(cmd, {
    cwd, env: { ...process.env, BEND_NO_TELEMETRY: "1", BENDRTS: "", TMPDIR: cwd },
    stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 60_000, killSignal: "SIGKILL",
  });
  const [code, out, err] = await Promise.all([child.exited, new Response(child.stdout).text(), new Response(child.stderr).text()]);
  if (code !== 0 || child.signalCode) {
    throw new TargetError(target, `${child.signalCode ?? `exit ${code}`}: ${(err || out).trim().slice(0, 2000)}`);
  }
  return out;
}

// The parser accepts only 32-bit literals, but the runtime can use all 48 bits.
function bendNat(n: number): string {
  return n < 2 ** 32 ? `${n}n` : `Nat.add(Nat.mul(${Math.floor(n / 65536)}n, 65536n), ${n % 65536}n)`;
}

// Load exactly the bytes that the native driver imports. The loader's restricted
// mode admits Base but no other modules, @unsafe or foreign implementations.
async function loadKernel(dir: string, kernel: string) {
  const kernelPath = join(dir, "kernel.bend");
  writeFileSync(kernelPath, readFileSync(kernel));
  return loadVerifiedBendBundle({ kernelPath, compilerLockPath: defaultLock });
}

async function runNative(dir: string, compilerDir: string, calls: Calls) {
  const answers = calls.map(({ bend, args }) => `Nat.show(K.${bend}(${args.map(bendNat).join(", ")}))`);
  const main = `import Base
import ./kernel.bend as K

def main() -> IO(Unit):
  IO.print(${answers.join(' ++ "\\n" ++ ')})
`;
  writeFileSync(join(dir, "main.bend"), main);
  await run(dir, "Bend C build", [process.execPath, join(compilerDir, "bend2/main.ts"), "main.bend", "-o", "native"]);
  return run(dir, "Bend native", [join(dir, "native"), "+RTS", "--threads", "1", "--gpu", "off"]);
}

async function runRust(dir: string, crate: string, calls: Calls) {
  const kernel = readFileSync(join(crate, "src/kernel.rt"), "utf8");
  writeFileSync(join(dir, "kernel.rs"), plainRust(kernel));
  const statements = calls.map(({ rust, args }) =>
    `    let value: u64 = kernel::${rust}(${args.map(n => `${n}u64`).join(", ")});\n    println!("{}", value);`);
  writeFileSync(join(dir, "main.rs"), `mod kernel;\nfn main() {\n${statements.join("\n")}\n}\n`);
  await run(dir, "Rust build", [process.env.RUSTC ?? "rustc", "--edition=2021", "-Coverflow-checks=on", "main.rs", "-o", "rust"]);
  return run(dir, "Rust projection", [join(dir, "rust")]);
}

// A fresh process bounds execution and prevents a cached module from answering
// for a different index.wasm. Only the calls, not the expected answers, cross.
const WASM_DRIVER = `const { default: kernel } = await import(process.argv[2]);
for (const { bend, args } of await Bun.file("calls.json").json()) {
  if (!Object.hasOwn(kernel, bend)) throw new TypeError("Missing Wasm export: " + bend);
  const value = kernel[bend](...args);
  if (typeof value !== "number") throw new TypeError("Expected a Nat from " + bend);
  console.log(value);
}
`;

async function runWasm(dir: string, crate: string, calls: Calls) {
  writeFileSync(join(dir, "calls.json"), JSON.stringify(calls));
  writeFileSync(join(dir, "run.mjs"), WASM_DRIVER);
  const entry = pathToFileURL(join(crate, "wasm/index.js")).href;
  return run(dir, "Wasm", [process.execPath, "run.mjs", entry]);
}

function answers(target: string, output: string, count: number) {
  const lines = output.split(/\r?\n/);
  if (lines.at(-1) === "") lines.pop();
  if (lines.length !== count) throw new TargetError(target, `${lines.length} answers for ${count} cases`);
  return (i: number): number => {
    const line = lines[i];
    const value = Number(line);
    if (!line || !/^(0|[1-9]\d*)$/.test(line) || !nat(value)) throw new TargetError(target, `expected a Nat for case ${i + 1}`);
    return value;
  };
}

/** Run a fresh structural read-back crate on these cases only. This is not a binary proof. */
export async function compareTargets({ kernel, crate, casesFile }: CompareOptions) {
  const cases = readCases(casesFile);
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-compare-"));
  const bundle = await loadKernel(work.path, kernel);
  const calls = bind(cases, bundle, crate);
  const native = answers("Bend native", await runNative(work.path, bundle.compilerDir, calls), cases.length);
  const rust = answers("Rust projection", await runRust(work.path, crate, calls), cases.length);
  const wasm = answers("Wasm", await runWasm(work.path, crate, calls), cases.length);
  return cases.map((row, i) => {
    const result = { ...row, native: native(i), rust: rust(i), wasm: wasm(i) };
    if (result.native !== row.expected || result.rust !== row.expected || result.wasm !== row.expected) {
      throw new ComparisonMismatch(i + 1, result);
    }
    return {
      ...result,
      nativeBackend: "bend-c", rustBackend: "rustc-projection", wasmBackend: "wasm/index.wasm",
    } as const;
  });
}
