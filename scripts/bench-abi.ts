#!/usr/bin/env bun
import { constants, copyFileSync, mkdtempSync, rmSync } from "node:fs";
import { cpus, release, tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { parseArgs } from "node:util";

const USAGE = "bun scripts/bench-abi.ts [--stock-only] [--rows N] [--warmups N] [--samples N]";
const ROUTES = {
  stock: /^b2r_call\d+$/,
  direct: /^b2r_scalar\d+$/,
  batch: /^b2r_batch(?:_call)?\d*$/,
} as const;
type Path = keyof typeof ROUTES;
type Vector = Uint32Array | Float32Array;
type Column = Vector | Float64Array;
type Call = (...args: number[] | Column[]) => unknown;

class BenchmarkError extends Error {}

function count(value: string | undefined, fallback: number, name: string, limit: number) {
  if (value === undefined) return fallback;
  const n = Number(value);
  if (!/^[1-9]\d*$/.test(value) || n > limit) throw new BenchmarkError(`--${name} must be an integer in 1..${limit}`);
  return n;
}

function options() {
  const { values } = parseArgs({
    args: process.argv.slice(2),
    options: {
      "stock-only": { type: "boolean" }, help: { type: "boolean", short: "h" },
      rows: { type: "string" }, warmups: { type: "string" }, samples: { type: "string" },
    },
  });
  if (values.help) return;
  return {
    stockOnly: values["stock-only"] === true,
    rows: count(values.rows, 65_536, "rows", 1_048_576),
    warmups: count(values.warmups, 3, "warmups", 100),
    samples: count(values.samples, 9, "samples", 100),
  };
}
type Settings = NonNullable<ReturnType<typeof options>>;

function workloads(rows: number) {
  const word = (i: number, seed: number) => Math.imul(i ^ seed, 0x9e3779b1) >>> 0;
  const x = Uint32Array.from({ length: rows }, (_, i) => word(i, 0));
  const y = Uint32Array.from({ length: rows }, (_, i) => word(i, 0xf1a3) ^ (i << 15));
  const fx = Float32Array.from(x, (n) => (n / 2 ** 25) - 64);
  const fy = Float32Array.from(y, (n) => (n / 2 ** 26) - 32);
  const steps = Float64Array.from({ length: rows }, (_, i) => 8 + (i % 32));
  const f32 = Math.fround;
  return [
    {
      name: "identity_u32", columns: [x], Output: Uint32Array, expected: x.slice(),
      row: (call: Call, i: number) => call(item(x, i)),
    },
    {
      name: "coordinate_u32", columns: [x, y], Output: Uint32Array,
      expected: Uint32Array.from(x, (a, i) => Math.imul(a, a) + Math.imul(item(y, i), 3)),
      row: (call: Call, i: number) => call(item(x, i), item(y, i)),
    },
    {
      name: "coordinate_f32", columns: [fx, fy], Output: Float32Array,
      expected: Float32Array.from(fx, (a, i) => f32(f32(a * a) + f32(item(fy, i) ** 2))),
      row: (call: Call, i: number) => call(item(fx, i), item(fy, i)),
    },
    {
      name: "fold_samples", columns: [steps, x, y], Output: Uint32Array,
      expected: Uint32Array.from(x, (a, i) => {
        let acc = item(y, i);
        for (let n = item(steps, i); n > 0; n--) {
          acc = (acc + Math.imul(a, a)) >>> 0;
          a = (Math.imul(a, 5) + 1) >>> 0;
        }
        return acc;
      }),
      row: (call: Call, i: number) => call(item(steps, i), item(x, i), item(y, i)),
    },
  ] as const;
}
type Workload = ReturnType<typeof workloads>[number];

function item(col: Column, i: number): number {
  const n = col[i];
  if (n === undefined) throw new BenchmarkError(`missing value at row ${i}`);
  return n;
}

function member(obj: unknown, name: string): unknown {
  return typeof obj === "object" && obj !== null && Object.hasOwn(obj, name) ? Reflect.get(obj, name) : undefined;
}

function callable(value: unknown): value is Call {
  return typeof value === "function";
}

function vector(mod: unknown, { path, stockOnly }: { readonly path: Path; readonly stockOnly: boolean }, work: Workload) {
  const api = path === "direct" ? member(mod, "default") :
    path === "stock" && stockOnly ? member(mod, "stock") ?? member(mod, "default") : member(mod, path);
  const fn = member(api, work.name);
  if (!callable(fn)) throw new BenchmarkError(`missing ${path}.${work.name}; no timing reported`);
  const label = `${path}.${work.name}`;
  const verify = (got: unknown, i: number) => {
    const want = item(work.expected, i);
    if (!Object.is(got, want)) throw new BenchmarkError(`${label} row ${i}: got ${String(got)}, expected ${want}`);
  };
  const whole = (result: Vector) => {
    if (result.length !== work.expected.length) throw new BenchmarkError(`${label} returned ${result.length} rows, expected ${work.expected.length}`);
    for (let i = 0; i < result.length; i++) verify(result[i], i);
  };
  return {
    run: (audit = false): Vector => {
      if (path === "batch") {
        const out = fn(...work.columns);
        if (!(out instanceof work.Output)) throw new BenchmarkError(`${label} must return ${work.Output.name}`);
        return out;
      }
      const out = new work.Output(work.expected.length);
      for (let i = 0; i < out.length; i++) {
        const raw = work.row(fn, i);
        if (audit) verify(raw, i); // Do not let typed-array coercion hide wrong scalar answers.
        if (typeof raw !== "number") throw new BenchmarkError(`${label} row ${i}: expected a number`);
        out[i] = raw;
      }
      return out;
    },
    whole,
  };
}

async function load(entry: URL, tag: string): Promise<unknown> {
  // Bun can cache a file: import across query strings. Distinct entry files
  // guarantee fresh instances while resolving the same host and Wasm bytes.
  const url = new URL(`./bench-${tag}.js`, entry);
  copyFileSync(entry, url, constants.COPYFILE_EXCL);
  return import(url.href);
}

function median(samples: readonly number[]): number {
  const middle = Math.floor(samples.length / 2);
  const sorted = samples.toSorted((a, b) => a - b);
  const hi = sorted[middle];
  const lo = sorted[Math.floor((samples.length - 1) / 2)];
  if (hi === undefined || lo === undefined) throw new BenchmarkError("no timing samples");
  return (hi + lo) / 2;
}

async function benchmark(entry: URL, path: Path, settings: Settings) {
  const Native = WebAssembly.Instance;
  const works = workloads(settings.rows);
  let audit = true;
  let fallback: string | undefined;
  const calls = new Map<string, number>();
  const observed = new Map<string, string>();
  WebAssembly.Instance = class extends Native {
    private readonly checked = Object.fromEntries(Object.entries(super.exports).map(([name, value]) => {
      if (typeof value !== "function" || !Object.values(ROUTES).some((prefix) => prefix.test(name))) return [name, value];
      if (!ROUTES[path].test(name)) return [name, () => {
        fallback = name;
        throw new BenchmarkError(`${path} attempted unexpected ${name}`);
      }];
      if (!audit) return [name, value]; // Real exports on the timed path, without per-call instrumentation.
      return [name, (...args: unknown[]) => {
        calls.set(name, (calls.get(name) ?? 0) + 1);
        return value(...args);
      }];
    }));
    override get exports() { return this.checked; }
  };
  try {
    const target = { path, stockOnly: settings.stockOnly };
    const inspected = await load(entry, `audit-${path}`);
    for (const work of works) {
      calls.clear();
      const probe = vector(inspected, target, work);
      probe.whole(probe.run(true));
      const expected = path === "batch" ? 1 : settings.rows;
      const first = calls.entries().next().value;
      if (fallback || calls.size !== 1 || first?.[1] !== expected) {
        throw new BenchmarkError(`${path}.${work.name}: expected ${expected} calls to one ${path} export, saw ${JSON.stringify([...calls])}${fallback ? `; fallback=${fallback}` : ""}`);
      }
      observed.set(work.name, first[0]);
    }

    audit = false;
    const timed = await load(entry, `timed-${path}`);
    return works.map((work) => {
      const { run, whole } = vector(timed, target, work);
      for (let i = 0; i < settings.warmups; i++) whole(run());
      const samples = Array.from({ length: settings.samples }, () => {
        const start = performance.now();
        const answer = run();
        const elapsed = performance.now() - start;
        whole(answer);
        return elapsed;
      });
      if (fallback) throw new BenchmarkError(`${path}.${work.name} attempted fallback via ${fallback}; no timing reported`);
      const ms = median(samples);
      return { workload: work.name, path, "wasm export": observed.get(work.name), "median ms": ms.toFixed(3),
        "ns/row": (ms * 1e6 / settings.rows).toFixed(1), "samples ms": samples.map((n) => n.toFixed(3)).join(", ") };
    });
  } finally {
    WebAssembly.Instance = Native;
  }
}

async function command(argv: string[]) {
  const child = Bun.spawn(argv, { env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout: 120_000 });
  const [stdout, stderr, code] = await Promise.all([child.stdout.text(), child.stderr.text(), child.exited]);
  if (code !== 0) throw new BenchmarkError(`${argv[0]} exited ${code}:\n${stderr.trim() || stdout.trim()}`);
  return stdout.trim();
}

async function main() {
  const settings = options();
  if (!settings) return console.log(USAGE);
  const repo = join(import.meta.dir, "..");
  const scratch = mkdtempSync(join(tmpdir(), "b2r-bench-abi-"));
  try {
    const rust = await command([process.env.RUSTC ?? "rustc", "--version"]);
    await command([process.execPath, join(repo, "src/cli.ts"), "--structural", "--wasm",
      "--crate-name", "abi_bench", "--kernel", join(repo, "examples/abi-bench/kernel.bend"), "--out", scratch]);
    const entry = pathToFileURL(join(scratch, "wasm/index.js"));
    const paths: readonly Path[] = settings.stockOnly ? ["stock"] : ["stock", "direct", "batch"];
    if (!settings.stockOnly) {
      const mod = await load(entry, "check-exports");
      const missing = ["stock", "batch"].filter((name) => member(mod, name) === undefined);
      if (missing.length) throw new BenchmarkError(`missing Wasm JS export(s): ${missing.join(", ")}; no comparison run. Use --stock-only for wire diagnostics.`);
    }
    const results = [];
    for (const path of paths) results.push(...await benchmark(entry, path, settings));
    console.log(`${settings.stockOnly ? "STOCK-ONLY DIAGNOSTIC (wire only)" : "ABI BENCHMARK"}: Bun ${Bun.version}; ${rust}`);
    console.log(`${process.platform} ${release()} ${process.arch}; ${cpus()[0]?.model ?? "unknown CPU"}`);
    console.log(`rows=${settings.rows} warmups=${settings.warmups} samples=${settings.samples}; full vectors and Wasm routes verified`);
    console.table(results);
  } finally {
    rmSync(scratch, { recursive: true, force: true });
  }
}

if (import.meta.main) {
  await main().catch((error: unknown) => {
    console.error(error instanceof Error ? error.message : String(error));
    process.exitCode = 1;
  });
}
