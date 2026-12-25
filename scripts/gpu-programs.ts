#!/usr/bin/env bun
// Run every program of Bend's own repository that has a `!`, in Chrome, with and
// without a GPU. The answers have to be equal, and equal to those of Bend.
//
//   git clone https://github.com/bendlang/bend
//   bun scripts/gpu-programs.ts bend [--json]
//
// Chrome uses SwiftShader, which needs no GPU, so this says nothing about speed.
import { cpSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { cpus, tmpdir } from "node:os";
import { join } from "node:path";
import { differential, type Outcome, type Ran } from "./differential.ts";

/** The benchmarks are made to take long. Their comments name a small size too, which they get here. */
const SMALL: Readonly<Record<string, readonly (readonly [string | RegExp, string])[]>> = {
  bfs: [["batch!(size(), 0)", "batch!(4n, 0)"]],
  editdist: [["batch!(size.big(), 0)", "batch!(size.small(), 0)"]],
  gameoflife: [["batch!(size(), 0, gens())", "batch!(1n, 0, 2n)"]],
  hashmap: [["batch!(tables(), 0, keys())", "batch!(2n, 0, U32.to_nat(256))"]],
  histogram: [[/(def size\(\) -> Nat:\n  )\d+n/, "$110n"], [/(def depth\(\) -> Nat:\n  )\d+n/, "$14n"], [/(def rounds\(\) -> Nat:\n  )\d+n/, "$12n"]],
  kmeans: [["rbatch!(6n, 0, size())", "rbatch!(6n, 0, 7n)"]],
  lexer: [["batch!(size.big(), 0)", "batch!(size.small(), 0)"]],
  mandelbrot: [["rend!(18n, its())", "rend!(2n, 7n)"]],
  merkle: [["build!(22n, 0)", "build!(4n, 0)"], ["pgen!(22n, 1337, 0), leafh(1337)", "pgen!(4n, 13, 0), leafh(13)"]],
  nbody: [["run!(sy(), st())", "run!(7n, st())"]],
  queens: [["run!(17n, size(), limit())", "run!(10n, 5, 625)"]],
  raytrace: [[/(def rows\(\) -> Nat:\n  )\d+n/, "$16n"], [/(def width\(\) -> U32:\n  )\d+/, "$180"]],
  symreg: [["run!(size(), 42, 32n, pts())", "run!(6n, 42, 32n, 16n)"]],
  terrain: [["batch!(size(), 0, epass())", "batch!(4n, 0, epass())"]],
  "tree-bitonic": [["bsort!(23n, False{}, 0)", "bsort!(8n, False{}, 0)"]],
  "tree-matmul": [["U32.shln(1, blog())", "U32.shln(1, 2n)"], ["batch!(blog(), 0, nchain(), mm, size())", "batch!(2n, 0, 3, mm, 3n)"]],
  "tree-radix": [["gen!(22n, 0)", "gen!(8n, 0)"]],
};

function shrink(root: string): void {
  for (const [name, changes] of Object.entries(SMALL)) {
    const path = join(root, "bench/runtime", name, "main.bend");
    let source = readFileSync(path, "utf8");
    // Above main the same text can stand in a comment.
    for (const [from, to] of changes) {
      const at = typeof from === "string" ? source.lastIndexOf(from) : source.search(from);
      if (at < 0) throw new Error(`${name} has no ${from}`);
      source = source.slice(0, at) + source.slice(at).replace(from, to);
    }
    writeFileSync(path, source);
  }
}

const marks = (source: string) => /[A-Za-z_][\w.]*!\(/.test(source.replace(/"(?:[^"\\]|\\.)*"/g, '""').replace(/#.*$/gm, ""));

/** Bend's checker keeps some state, so each program has a process of its own. */
async function compare(root: string, file: string): Promise<Outcome> {
  const child = Bun.spawn(["bun", import.meta.path, "--one", root, file], { env: process.env, stdout: "pipe", stderr: "pipe", timeout: 300_000 });
  const [out, failure] = await Promise.all([new Response(child.stdout).text(), new Response(child.stderr).text()]);
  await child.exited;
  return out ? JSON.parse(out) : { name: file, cases: 0, stopped: 0, problem: `cannot compare: ${failure.trim().slice(0, 300) || "it takes too long"}` };
}

const where = (ran: readonly Ran[] = []) => [...new Set(ran.map((r) => r.where === "gpu" ? `${r.call}: gpu` : `${r.call}: wasm, ${r.reason}`))].join("; ");

const [first, ...rest] = process.argv.slice(2);
if (first === "--one") {
  const [root = "", file = ""] = rest;
  const path = join(root, file);
  const outcomes = await differential([], [{ group: "official", name: file, entry: "main", path, source: readFileSync(path, "utf8") }], "gpu");
  console.log(JSON.stringify(outcomes[0] ?? { name: file, cases: 0, stopped: 0, problem: "no call after ! is left" }));
} else if (import.meta.main) {
  if (!first) throw new TypeError("usage: bun scripts/gpu-programs.ts BEND_REPOSITORY [--json]");
  const root = realpathSync(mkdtempSync(join(tmpdir(), "b2r-gpu-programs-")));
  try {
    cpSync(first, root, { recursive: true, filter: (path) => !/[/\\](\.git|node_modules)$/.test(path) });
    shrink(root);
    const files = [...new Bun.Glob("{bench,demos,tests}/**/*.bend").scanSync(root)].filter((f) => marks(readFileSync(join(root, f), "utf8"))).sort();
    const queue = [...files];
    const outcomes: Outcome[] = [];
    await Promise.all(Array.from({ length: Math.max(1, Math.floor(cpus().length / 3)) }, async () => {
      for (let file = queue.shift(); file; file = queue.shift()) outcomes.push(await compare(root, file));
    }));
    outcomes.sort((a, b) => a.name.localeCompare(b.name));
    if (rest.includes("--json")) console.log(JSON.stringify(outcomes));
    const groups = { gpu: 0, floats: 0, wasm: 0, different: 0, skipped: 0 };
    for (const o of outcomes) {
      const onGpu = (ran: readonly Ran[] = []) => ran.some((r) => r.where === "gpu");
      const kind = o.problem ? (/^(with a GPU|WebAssembly gives|case|rustc|run)/.test(o.problem) ? "different" : "skipped")
        : onGpu(o.ran) ? "gpu" : onGpu(o.approximate?.ran) ? "floats" : "wasm";
      groups[kind]++;
      console.log(`${kind.toUpperCase().padEnd(9)} ${o.name} ${o.problem?.replace(/\s+/g, " ") ?? where(kind === "floats" ? o.approximate?.ran : o.ran)}${kind === "floats" ? ` (${o.approximate?.same ? "same" : "rounded otherwise"})` : ""}`);
    }
    console.log(`GPU programs=${outcomes.length} on_the_gpu=${groups.gpu} with_approximate=${groups.floats} in_webassembly=${groups.wasm} not_compared=${groups.skipped} different=${groups.different}`);
    if (groups.different) process.exitCode = 1;
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}
