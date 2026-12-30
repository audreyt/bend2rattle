// not Bend: b2r comparison drivers execute fresh target artifacts and collect typed answers.
import { pythonCommand, pythonPath } from "./python.ts";
import { mkdtempDisposableSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, relative, sep } from "node:path";
import { pathToFileURL } from "node:url";
import { NAN_BITS } from "./f32.ts";
import { defaultLock, loadVerifiedBendBundle, type LoadedBendBundle } from "./loader.ts";
import { ordered, slot } from "./parallel.ts";
import { plainRust } from "./plain-rust.ts";
import { isRecord } from "./prove_input.ts";
import { telescope } from "./structural.ts";
import {
  answerScalar, caseValue, inputScalar, sameScalar, scalar, scalarType, valueJson,
  type ComparisonScalarType, type ComparisonValue, type Scalar,
} from "./verify_compare_scalars.ts";
import { planJson } from "./verify_json.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";

export type { ComparisonScalarType, ComparisonValue } from "./verify_compare_scalars.ts";

type CompareOptions = {
  readonly kernel: string;
  readonly crate: string;
  readonly casesFile: string;
  readonly python?: boolean;
  readonly probe?: { readonly bundle: LoadedBendBundle; readonly directory: string };
};

type Case = {
  readonly fn: string;
  readonly args: readonly ComparisonValue[];
  readonly expected: ComparisonValue;
};

function readCases(file: string): readonly Case[] {
  const input = planJson(readFileSync(file, "utf8"), file);
  if (!Array.isArray(input) || !input.length) throw new TypeError("Comparison cases must be a nonempty JSON array.");
  return input.map((row: unknown, i) => {
    if (!isRecord(row) || Object.keys(row).length !== 3 || typeof row.fn !== "string" || !row.fn ||
        !Array.isArray(row.args) || !row.args.every(caseValue) || !caseValue(row.expected)) {
      throw new TypeError(`Case ${i + 1}: expected {fn, args, expected} with scalar values: ` +
        `Nat below 2^48, U32 below 2^32, a boolean, or {"f32":"0x01234567"}.`);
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

type Signature = {
  readonly argTypes: readonly ComparisonScalarType[];
  readonly resultType: ComparisonScalarType;
};

// Case strings are lookup keys only. The two drivers use identifiers from the
// checked book and the fresh translation, never a spelling supplied by a case.
function bind(cases: readonly Case[], bundle: LoadedBendBundle, crate: string) {
  const names = rustNames(crate);
  const targets = new Map<string, Signature & { readonly bend: string; readonly rust: string }>();
  for (const [bend, def] of Object.entries(bundle.book.tlds)) {
    if (bundle.libraryNames.has(bend) || def.$ !== "Def" || def.x || !/^[A-Za-z_]\w*(?:\.\w+)*$/.test(bend)) continue;
    const rust = names.get(bend);
    if (!rust) continue;
    const { binders, result } = telescope(bundle.bend.term_lower(def.T));
    const resultType = scalarType(result);
    const argTypes = binders.map(b => b.q.$ === "None" ? undefined : scalarType(b.A));
    if (def.n === binders.length && resultType && argTypes.every(t => t !== undefined)) {
      targets.set(bend, { bend, rust, argTypes, resultType });
    }
  }
  return cases.map((row, i) => {
    const { fn, args, expected } = row;
    const target = targets.get(fn);
    if (!target) throw new Bend2RattleUnsupportedError(`case ${i + 1}`, `${JSON.stringify(fn)} is not an exported scalar function`);
    if (args.length !== target.argTypes.length) {
      throw new TypeError(`Case ${i + 1}: ${fn} expects arity ${target.argTypes.length}, got ${args.length}.`);
    }
    const typedArgs = target.argTypes.map((type, j) => {
      const parsed = scalar(type, args[j]);
      if (!parsed) throw new TypeError(`Case ${i + 1}: ${fn} argument ${j + 1} must be ${type}.`);
      return inputScalar(parsed);
    });
    const answer = scalar(target.resultType, expected);
    if (!answer) throw new TypeError(`Case ${i + 1}: ${fn} expected answer must be ${target.resultType}.`);
    return { row, call: { ...target, args: typedArgs }, answer };
  });
}

type Calls = readonly ReturnType<typeof bind>[number]["call"][];

class TargetError extends Error {
  readonly name = "TargetError";
  constructor(readonly target: string, reason: string) {
    super(`${target}: ${reason}`);
  }
}

type ComparisonResult = Case & Signature & {
  readonly python?: ComparisonValue;
  readonly native: ComparisonValue; readonly rust: ComparisonValue; readonly wasm: ComparisonValue;
};

class ComparisonMismatch extends Error {
  readonly name = "ComparisonMismatch";
  constructor(readonly caseNumber: number, readonly result: ComparisonResult) {
    super(`Case ${caseNumber} mismatch: ${JSON.stringify(result)}`);
  }
}

function run(cwd: string, target: string, cmd: string[]): Promise<string> {
  return slot(signal => execute({ cwd, target, cmd, signal }));
}

async function execute({ cwd, target, cmd, signal }: {
  readonly cwd: string; readonly target: string; readonly cmd: string[]; readonly signal: AbortSignal;
}): Promise<string> {
  await using child = Bun.spawn(cmd, {
    cwd, signal, env: { ...process.env, BEND_NO_TELEMETRY: "1", BENDRTS: "", TMPDIR: cwd },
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

function bendArg(arg: Scalar): string {
  switch (arg.type) {
    case "Nat": return bendNat(arg.value);
    case "U32": return String(arg.value);
    case "Bool": return arg.value ? "True{}" : "False{}";
    case "F32": {
      // Base's F32 constructor takes a 32-bit word, least-significant bit first.
      let word = "WNil{}";
      for (let i = 31; i >= 0; i--) {
        word = `WCon{${(arg.value >>> i) & 1 ? "True{}" : "False{}"}, ${word}}`;
      }
      return `F32{${word}}`;
    }
    default: return arg satisfies never;
  }
}

// Load exactly the bytes that the native driver imports. The loader's restricted
// mode admits Base but no other modules, @unsafe or foreign implementations.
async function loadKernel(dir: string, kernel: string) {
  const kernelPath = join(dir, "kernel.bend");
  writeFileSync(kernelPath, readFileSync(kernel));
  return loadVerifiedBendBundle({ kernelPath, compilerLockPath: defaultLock });
}

const ANSWERS_PER_BLOCK = 100;

async function runNative(dir: string, compilerDir: string, calls: Calls, entry: string) {
  if (!/^[\w./-]+\.bend$/.test(entry) || entry.split("/").includes("..")) throw new TypeError("Unsafe comparison entry path.");
  const answers = calls.map(({ bend, args, resultType }) => {
    const call = `K.${bend}(${args.map(bendArg).join(", ")})`;
    switch (resultType) {
      case "Nat": return `Nat.show(${call})`;
      case "U32": return `U32.show(${call})`;
      case "Bool": return `Bool.pick(String, ${call}, "true", "false")`;
      case "F32": return `U32.show(F32.bits(${call}))`;
      default: return resultType satisfies never;
    }
  });
  // The C backend refuses a definition with an arity over 247. Give each block
  // of answers its own definition, and join the blocks in the same order.
  const lines = (parts: readonly string[]) => parts.join(' ++ "\\n" ++ ');
  const blocks: string[] = [];
  let parts: readonly string[] = answers;
  while (parts.length > ANSWERS_PER_BLOCK) {
    const next: string[] = [];
    for (let i = 0; i < parts.length; i += ANSWERS_PER_BLOCK) {
      const name = `block_${blocks.length}`;
      blocks.push(`def ${name}() -> String:\n  ${lines(parts.slice(i, i + ANSWERS_PER_BLOCK))}\n\n`);
      next.push(`${name}()`);
    }
    parts = next;
  }
  const main = `import Base
import ./${entry} as K

${blocks.join("")}def main() -> IO(Unit):
  IO.print(${lines(parts)})
`;
  writeFileSync(join(dir, "main.bend"), main);
  await run(dir, "Bend C build", [process.execPath, join(compilerDir, "bend2/main.ts"), "main.bend", "-o", "native"]);
  return run(dir, "Bend native", [join(dir, "native"), "+RTS", "--threads", "1", "--gpu", "off"]);
}

function rustArg(arg: Scalar): string {
  switch (arg.type) {
    case "Nat": return `${arg.value}u64`;
    case "U32": return `${arg.value}u32`;
    case "Bool": return String(arg.value);
    case "F32": return `f32::from_bits(${arg.value}u32)`;
    default: return arg satisfies never;
  }
}

const RUST_TYPES = { Nat: "u64", U32: "u32", Bool: "bool", F32: "f32" } as const;

async function runRust(dir: string, crate: string, calls: Calls) {
  const kernel = readFileSync(join(crate, "src/kernel.rt"), "utf8");
  writeFileSync(join(dir, "kernel.rs"), plainRust(kernel));
  const statements = calls.map(({ rust, args, resultType }) =>
    `    let value: ${RUST_TYPES[resultType]} = kernel::${rust}(${args.map(rustArg).join(", ")});\n` +
    `    println!("{}", ${resultType === "F32" ? "value.to_bits()" : "value"});`);
  writeFileSync(join(dir, "main.rs"), `mod kernel;\nfn main() {\n${statements.join("\n")}\n}\n`);
  await run(dir, "Rust build", [process.env.RUSTC ?? "rustc", "--edition=2021", "-Coverflow-checks=on", "main.rs", "-o", "rust"]);
  return run(dir, "Rust projection", [join(dir, "rust")]);
}

// A fresh process bounds execution and prevents a cached module from answering
// for a different index.wasm. Only the calls, not the expected answers, cross.
const WASM_DRIVER = `const { default: kernel } = await import(process.argv[2]);
const float = new DataView(new ArrayBuffer(4));
for (const { bend, args, resultType } of await Bun.file("calls.json").json()) {
  if (!Object.hasOwn(kernel, bend)) throw new TypeError("Missing Wasm export: " + bend);
  const value = kernel[bend](...args.map(({ type, value }) => {
    if (type !== "F32") return value;
    float.setUint32(0, value);
    return float.getFloat32(0);
  }));
  if (typeof value !== (resultType === "Bool" ? "boolean" : "number")) {
    throw new TypeError("Expected " + resultType + " from " + bend);
  }
  if (resultType === "F32") {
    float.setFloat32(0, value);
    console.log(float.getUint32(0));
  } else console.log(value);
}
`;

async function runWasm(dir: string, crate: string, calls: Calls) {
  writeFileSync(join(dir, "calls.json"), JSON.stringify(calls));
  writeFileSync(join(dir, "run.mjs"), WASM_DRIVER);
  const entry = pathToFileURL(join(crate, "wasm/index.js")).href;
  return run(dir, "Wasm", [process.execPath, "run.mjs", entry]);
}

// -I -S isolates the interpreter from the user site and environment. -B
// keeps the verified file inventory unchanged. Do not send expected values.
// The calls have the same typed form as for Wasm. A float is packed here, not by
// the module's own helpers, and one that is not a binary32 value, or a NaN other
// than the canonical one, is an error: packing it would hide a missing rounding.
const PYTHON_DRIVER = `# not Bend: Python ABI bridge to the generated module.
import json, runpy, struct, sys
if sys.version_info < (3, 9):
    raise RuntimeError('Python 3.9+ required')
functions = runpy.run_path(sys.argv[1])['FUNCTIONS']
print(sys.implementation.name, '.'.join(map(str, sys.version_info[:3])))

def decode(arg):
    kind, value = arg['type'], arg['value']
    return struct.unpack('>f', struct.pack('>I', value))[0] if kind == 'F32' else value

def encode(kind, value, name):
    if type(value) is not {'Bool': bool, 'Nat': int, 'U32': int, 'F32': float}[kind]:
        raise TypeError('Expected ' + kind + ' from ' + name + ', got ' + type(value).__name__)
    if kind == 'Bool':
        return 'true' if value else 'false'
    if kind != 'F32':
        return str(value)
    word = struct.pack('>I', ${NAN_BITS}) if value != value else struct.pack('>f', value)
    if struct.pack('>d', struct.unpack('>f', word)[0]) != struct.pack('>d', value):
        raise ValueError('F32 from ' + name + ' is not a binary32 value or the canonical NaN')
    return str(struct.unpack('>I', word)[0])

with open('python-calls.json', encoding='utf-8') as inputs:
    for call in json.load(inputs):
        name = call['bend']
        value = functions[name](*map(decode, call['args']))
        print(encode(call['resultType'], value, name))
`;

async function runPython(dir: string, crate: string, calls: Calls) {
  const exe = Bun.which(pythonCommand());
  if (!exe) throw new TargetError("Python", "Set B2R_PYTHON to a Python 3.9+ interpreter.");
  writeFileSync(join(dir, "python-calls.json"), JSON.stringify(calls));
  const text = await run(dir, "Python", [exe, "-I", "-S", "-B", "-c", PYTHON_DRIVER, join(crate, pythonPath)]);
  const end = text.indexOf("\n");
  const version = text.slice(0, end).trim();
  if (end < 0 || !/^\w+ \d+\.\d+\.\d+$/.test(version)) throw new TargetError("Python", "Missing interpreter version.");
  return { version, answer: answers("Python", text.slice(end + 1), calls.length) };
}

function answers(target: string, output: string, count: number) {
  const lines = output.split(/\r?\n/);
  if (lines.at(-1) === "") lines.pop();
  if (lines.length !== count) throw new TargetError(target, `${lines.length} answers for ${count} cases`);
  return (i: number, type: ComparisonScalarType): Scalar => {
    const answer = answerScalar(type, lines[i]);
    if (!answer) throw new TargetError(target, `expected ${type} for case ${i + 1}`);
    return answer;
  };
}

/** Run a fresh structural read-back crate on these cases only. This is not a binary proof. */
export async function compareTargets({ kernel, crate, casesFile, probe, python }: CompareOptions) {
  const cases = readCases(casesFile);
  using work = mkdtempDisposableSync(join(tmpdir(), "b2r-compare-"));
  const bundle = probe?.bundle ?? await loadKernel(work.path, kernel);
  const bound = bind(cases, bundle, crate);
  const calls = bound.map(({ call }) => call);
  const entry = probe ? relative(probe.directory, kernel).split(sep).join("/") : "kernel.bend";
  const [native, rust, wasm] = await ordered([
    async () => answers("Bend native", await runNative(probe?.directory ?? work.path, bundle.compilerDir, calls, entry), cases.length),
    async () => answers("Rust projection", await runRust(work.path, crate, calls), cases.length),
    async () => answers("Wasm", await runWasm(work.path, crate, calls), cases.length),
  ], run => run());
  if (!native || !rust || !wasm) throw new TypeError("Incomplete comparison.");
  const py = python ? await runPython(work.path, crate, calls) : undefined;
  return bound.map(({ row, call: { argTypes, resultType }, answer }, i) => {
    const nativeValue = native(i, resultType);
    const rustValue = rust(i, resultType);
    const wasmValue = wasm(i, resultType);
    const pythonValue = py?.answer(i, resultType);
    const result = {
      ...(pythonValue ? { python: valueJson(pythonValue) } : {}),
      ...row, argTypes, resultType,
      native: valueJson(nativeValue), rust: valueJson(rustValue), wasm: valueJson(wasmValue),
    };
    if (![nativeValue, rustValue, wasmValue].every(value => sameScalar(value, answer)) ||
        (pythonValue && !sameScalar(pythonValue, answer))) {
      throw new ComparisonMismatch(i + 1, result);
    }
    return {
      ...result,
      ...(py ? { pythonBackend: py.version } : {}),
      nativeBackend: "bend-c", rustBackend: "rustc-projection", wasmBackend: "wasm/index.wasm",
    } as const;
  });
}
