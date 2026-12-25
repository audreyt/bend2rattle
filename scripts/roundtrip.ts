#!/usr/bin/env bun
// Run a program and its translation side by side in one Bend program, on all
// cores. The translation first goes back to Bend, from the text of its kernel.
//
//   bun scripts/roundtrip.ts [--depth N] KERNEL...     2^N inputs for each function, 16 if not given
//   bun scripts/roundtrip.ts --mutants N KERNEL...     change N places in the translation, one at a time
import { copyFileSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { cpus, tmpdir } from "node:os";
import { basename, dirname, join, resolve } from "node:path";
import { parseArgs } from "node:util";
import { emitRattleCrate } from "../src/emit_rattle.ts";
import { extractIrModule, type IrAdt, type IrDef, type IrModule, type IrType } from "../src/ir.ts";
import { loadVerifiedBendBundle, type LTerm } from "../src/loader.ts";
import { StructuralNames } from "../src/names.ts";
import { StructuralTypes, telescope, type StructuralCtor } from "../src/structural.ts";
import { compilerDir, lock } from "./coverage-probes.ts";
import { backName, plainBend } from "./plain-bend.ts";
import { plainRust } from "../src/plain-rust.ts";

/** How deep a generated tree or list can get. */
const FUEL = 5;
const RUN_MS = 300_000;
const MUTANT_MS = 30_000;

const ESCAPES: Readonly<Record<string, string>> = { n: "\n", t: "\t", r: "\r", 0: "\0", "\\": "\\", '"': '"' };

const PRELUDE = `
def b2r_mix(+x: U32) -> U32:
  +y = U32.mul(U32.xor(x, U32.shrn(x, 15n)), 2246822519)
  U32.xor(y, U32.shrn(y, 13n))

def b2r_part(s: U32, n: U32) -> U32:
  b2r_mix(U32.add(s, U32.mul(n, 2654435769)))

def b2r_below(s: U32, n: U32) -> Nat:
  U32.to_nat(U32.mod(b2r_mix(s), n))

def b2r_miss(same: Bool) -> U32:
  match same:
    case True{}:
      0
    case False{}:
      1

def b2r_line(name: String, n: U32, rest: String) -> String:
  name ++ " " ++ U32.show(n) ++ "\\n" ++ rest
`;

/** Bend code that makes a value, turns it into the source's type and compares it with one of those. */
interface Shape {
  readonly id: string;
  readonly text: string;
}

class Harness {
  readonly skipped: string[] = [];
  readonly tested: string[] = [];
  private readonly shapes = new Map<string, Shape>();
  private readonly out: string[] = [];
  private readonly texts: readonly string[];

  constructor(private readonly ir: IrModule, private readonly types: StructuralTypes, private readonly show: (t: LTerm) => string, source: string) {
    // Random input seldom meets a literal of the program, so offer those too.
    this.texts = [...new Set([...source.matchAll(/"((?:[^"\\\n]|\\[ntr0\\"]){0,24})"/g)].map((m) => m[1]!.replace(/\\(.)/g, (_, c: string) => ESCAPES[c]!)))].slice(0, 60);
    const numbers = [...source.matchAll(/\b(\d{1,6})n\b/g)].map((m) => Number(m[1]));
    const near = [...new Set([0, 1, 2, 255, 256, ...numbers.flatMap((n) => [n - 1, n, n + 1])])].filter((n) => n >= 0).slice(0, 90);
    this.choose("b2r_near", "Nat", near.map((n) => `${n}n`));
    this.choose("b2r_edge", "U32", [0, 1, 2, 31, 32, 65535, 0x7fffffff, 0x80000000, 0xffffffff].map(String));
    const letters = [...new Set([...this.texts.join(""), ..."aZ09 é水🦀"])].slice(0, 90);
    this.choose("b2r_letter", "U32", letters.map((c) => String(c.codePointAt(0))));
    this.out.push(`def b2r_nat(k: Nat, +s: U32) -> Nat:
  match k:
    case 0n:
      b2r_near(s)
    case 1n:
      b2r_near(s)
    case 2n:
      b2r_below(s, 4000)
    case _:
      b2r_below(s, 9)
`, `def b2r_u32(k: Nat, +s: U32) -> U32:
  match k:
    case 0n:
      b2r_edge(s)
    case 1n:
      b2r_mix(s)
    case _:
      U32.mod(b2r_mix(s), 100)
`);
    for (const [id, make, from, same] of [
      ["Bool", "Bool.not(U32.is_even(b2r_mix(s)))", "x", "Bool.not(Bool.xor(a, b))"],
      ["Nat", "b2r_nat(b2r_below(s, 5), b2r_part(s, 1))", "x", "Nat.is_eq(a, b)"],
      ["U32", "b2r_u32(b2r_below(s, 4), b2r_part(s, 1))", "x", "U32.is_eq(a, b)"],
      ["Char", "b2r_letter(s)", "Char.from_u32(x)", "U32.is_eq(Char.to_u32(a), b)"],
    ] as const) {
      const back = id === "Char" ? "U32" : id;
      this.shapes.set(id, { id, text: id });
      this.out.push(`def b2r_make_${id}(d: Nat, +s: U32) -> ${back}:\n  ${make}\n`, `def b2r_from_${id}(x: ${back}) -> ${id}:\n  ${from}\n`, `def b2r_same_${id}(a: ${id}, b: ${back}) -> Bool:\n  ${same}\n`);
    }
  }

  /** One of these values, picked by a seed. A table is split, so that its match stays small. */
  private choose(name: string, type: string, values: readonly string[]): void {
    const rows = Array.from({ length: Math.ceil(values.length / 8) }, (_, n) => values.slice(n * 8, n * 8 + 8));
    const cases = (all: readonly string[]) => all.map((v, n) => `    case ${n === all.length - 1 ? "_" : `${n}n`}:\n      ${v}\n`).join("");
    rows.forEach((row, n) => this.out.push(`def ${name}_${n}(k: Nat) -> ${type}:\n  match k:\n${cases(row)}`));
    this.out.push(`def ${name}_row(k: Nat, +s: U32) -> ${type}:\n  match k:\n${cases(rows.map((row, n) => `${name}_${n}(b2r_below(b2r_part(s, 2), ${row.length}))`))}`,
      `def ${name}(+s: U32) -> ${type}:\n  ${name}_row(b2r_below(s, ${rows.length}), s)\n`);
  }

  private shape(term: LTerm, type: IrType): Shape {
    if (type.kind !== "Adt") {
      const known = this.shapes.get(type.kind);
      if (!known) throw new Error(`no inputs for ${type.kind}`);
      return known;
    }
    const source = this.types.normalize(term);
    const text = this.show(source);
    const key = `${type.name} ${text}`;
    const known = this.shapes.get(key);
    if (known) return known;
    const adt = this.ir.adtByName.get(type.name)!;
    if (source.$ !== "ADT" || adt.handle || adt.union || adt.empty || adt.given) throw new Error(`no inputs for ${text}`);
    const shape = { id: `${type.name}_${this.shapes.size}`, text };
    this.shapes.set(key, shape);
    this.datatype(shape, adt, source);
    return shape;
  }

  private datatype({ id, text }: Shape, adt: IrAdt, source: Extract<LTerm, { $: "ADT" }>): void {
    const declared = this.types.declared(source.k);
    const back = `Back.${backName(adt.shortName)}`;
    const ctors = adt.ctors.map((ctor, n) => {
      if ((ctor as StructuralCtor).erased.some(Boolean)) throw new Error(`no inputs for ${text}: a field is erased`);
      const terms = this.types.fields(declared[n]!, source.x);
      return { name: ctor.fullName, back: `Back.${backName(adt.kind === "struct" ? adt.shortName : ctor.shortName)}`, fields: ctor.fields.map((f, i) => this.shape(terms[i]!.A, f.type)) };
    });
    const names = (letter: string, n: number) => Array.from({ length: n }, (_, i) => `${letter}${i}`).join(", ");
    const both = (parts: readonly string[]): string => parts.reduceRight((rest, part) => (rest ? `Bool.and(${part}, ${rest})` : part), "") || "True{}";
    this.out.push(`def b2r_from_${id}(x: ${back}) -> ${text}:\n  match x:\n${ctors.map((c) => `    case ${c.back}{${names("x", c.fields.length)}}:\n      ${c.name}{${c.fields.map((f, i) => `b2r_from_${f.id}(x${i})`).join(", ")}}\n`).join("")}`,
      `def b2r_same_${id}(a: ${text}, b: ${back}) -> Bool:\n  match a b:\n${ctors.map((c) => `    case ${c.name}{${names("a", c.fields.length)}} ${c.back}{${names("b", c.fields.length)}}:\n      ${both(c.fields.map((f, i) => `b2r_same_${f.id}(a${i}, b${i})`))}\n`).join("")}${ctors.length > 1 ? "    case _ _:\n      False{}\n" : ""}`);
    const build = (c: (typeof ctors)[number], fuel: string) => `${c.back}{${c.fields.map((f, i) => `b2r_make_${f.id}(${fuel}, b2r_part(s, ${i + 3}))`).join(", ")}}`;
    // Without fuel, take the constructor that needs the fewest steps to end.
    const least = ctors[this.shallowest(adt)]!;
    const pick = (last: string) => `b2r_pick_${id}(b2r_below(s, ${ctors.length}), ${last}, s)`;
    this.out.push(`@unsafe def b2r_pick_${id}(k: Nat, +d: Nat, +s: U32) -> ${back}:\n  match k:\n${ctors.map((c, n) => `    case ${n === ctors.length - 1 ? "_" : `${n}n`}:\n      ${build(c, "d")}\n`).join("")}`);
    if (adt.fullName === "String" && this.texts.length > 0) {
      const [nil, cons] = ctors;
      this.texts.forEach((t, n) => this.out.push(`def b2r_text_${id}_${n}() -> ${back}:\n  ${[...t].reduceRight((rest, c) => `${cons!.back}{${c.codePointAt(0)}, ${rest}}`, `${nil!.back}{}`)}\n`));
      this.choose(`b2r_known_${id}`, back, this.texts.map((_, n) => `b2r_text_${id}_${n}()`));
      this.out.push(`@unsafe def b2r_make_${id}(+d: Nat, +s: U32) -> ${back}:\n  b2r_start_${id}(b2r_below(b2r_part(s, 9), 2), s)\n`,
        `@unsafe def b2r_start_${id}(k: Nat, +s: U32) -> ${back}:\n  match k:\n    case 0n:\n      b2r_known_${id}(s)\n    case _:\n      b2r_free_${id}(${FUEL}n, s)\n`,
        `@unsafe def b2r_free_${id}(d: Nat, +s: U32) -> ${back}:\n  match d:\n    case 0n:\n      ${nil!.back}{}\n    case 1n+p:\n      ${cons!.back}{b2r_letter(s), b2r_free_${id}(U32.to_nat(U32.mod(b2r_part(s, 5), U32.from_nat(1n+p))), b2r_part(s, 4))}\n`);
      return;
    }
    this.out.push(`@unsafe def b2r_make_${id}(d: Nat, +s: U32) -> ${back}:\n  match d:\n    case 0n:\n      ${build(least, "0n")}\n    case 1n+p:\n      ${pick("p")}\n`);
  }

  private shallowest(adt: IrAdt): number {
    const height = (type: IrType, seen: readonly string[]): number => {
      if (type.kind !== "Adt") return 0;
      if (seen.includes(type.name)) return Infinity;
      return Math.min(...this.ir.adtByName.get(type.name)!.ctors.map((c) => 1 + Math.max(0, ...c.fields.map((f) => height(f.type, [...seen, type.name])))));
    };
    const heights = adt.ctors.map((c) => Math.max(0, ...c.fields.map((f) => height(f.type, [adt.shortName]))));
    return heights.indexOf(Math.min(...heights));
  }

  test(def: IrDef, type: LTerm | undefined, callable: boolean): void {
    // What the translator made for itself is covered by the functions that call it.
    if (!type || def.fullName.includes("~")) return;
    const written = this.out.length;
    const shapes = [...this.shapes];
    try {
      if (!callable) throw new Error("it is in another file");
      const { binders, result } = telescope(type);
      if (binders.some((b) => b.q.$ === "None") || binders.length !== def.params.length) throw new Error("it has erased parameters");
      const params = binders.map((b, n) => this.shape(b.A, def.params[n]!.type));
      const answer = this.shape(result, def.returnType);
      const name = def.rustName;
      const args = params.map((_, n) => `x${n}`);
      this.out.push(`@unsafe def b2r_test_${name}(+s: U32) -> U32:\n${params.map((p, n) => `  +x${n} = b2r_make_${p.id}(${FUEL}n, b2r_part(s, ${n + 1}))\n`).join("")}  b2r_miss(b2r_same_${answer.id}(${def.fullName}(${params.map((p, n) => `b2r_from_${p.id}(x${n})`).join(", ")}), Back.${name}(${args.join(", ")})))\n`,
        `@unsafe def b2r_sweep_${name}(+n: Nat, +s: U32) -> U32:\n  match n:\n    case 0n:\n      b2r_test_${name}(s)\n    case 1n+p:\n      a b = b2r_sweep_${name}(p, U32.shl(s)) b2r_sweep_${name}(p, U32.inc(U32.shl(s)))\n      U32.add(a, b)\n`);
      this.tested.push(name);
    } catch (error) {
      this.out.length = written;
      this.shapes.clear();
      for (const [key, shape] of shapes) this.shapes.set(key, shape);
      this.skipped.push(`${def.fullName}: ${(error as Error).message}`);
    }
  }

  program(source: string, depth: number): string {
    const lines = source.replace(/^def main\(/m, "def b2r_old_main(").split("\n");
    const last = lines.findLastIndex((l) => l.startsWith("import "));
    lines.splice(last + 1, 0, ...(lines.includes("import Base") ? [] : ["import Base"]), "import ./b2r_back.bend as Back");
    const report = this.tested.reduceRight((rest, name) => `b2r_line("${name}", b2r_sweep_${name}(${depth}n, 1), ${rest})`, `""`);
    return `${lines.join("\n")}\n${PRELUDE}\n${this.out.join("\n")}\ndef main() -> IO(Unit):\n  IO.print(${report})\n`;
  }
}

interface Run {
  /** For each function, on how many inputs the two disagree. */
  readonly misses?: ReadonlyMap<string, number>;
  readonly problem?: string;
  readonly ms: number;
}

class Pair {
  private constructor(readonly kernel: string, readonly harness: Harness, private readonly source: string, private readonly path: string) {}

  static async load(path: string): Promise<Pair> {
    const bundle = await loadVerifiedBendBundle({ compilerLockPath: lock, kernelPath: path, structural: true });
    const ir = extractIrModule(bundle, { structural: true });
    const kernel = emitRattleCrate(bundle, ir, { crateName: "roundtrip" }).files.find((f) => f.relPath === "src/kernel.rt")!.content;
    const types = new StructuralTypes(bundle, new StructuralNames(bundle, () => true, false));
    const source = readFileSync(path, "utf8");
    const harness = new Harness(ir, types, (t) => bundle.bend.term_show(t), source);
    for (const def of ir.defs) {
      const known = bundle.book.tlds[def.fullName];
      harness.test(def, known?.$ === "Def" ? bundle.bend.term_lower(known.T, 0) : undefined, !def.fullName.includes(":"));
    }
    return new Pair(kernel, harness, source, path);
  }

  async run(depth: number, kernel = this.kernel, timeout = RUN_MS, threads = cpus().length): Promise<Run> {
    const dir = mkdtempSync(join(tmpdir(), "b2r-roundtrip-"));
    try {
      const from = dirname(this.path);
      for (const file of new Bun.Glob("**/*.bend").scanSync(from)) {
        mkdirSync(dirname(join(dir, file)), { recursive: true });
        copyFileSync(join(from, file), join(dir, file));
      }
      writeFileSync(join(dir, "b2r_back.bend"), plainBend(kernel));
      writeFileSync(join(dir, "b2r_run.bend"), this.harness.program(this.source, depth));
      const built = await command(["bun", join(compilerDir, "bend2/main.ts"), "b2r_run.bend", "-o", "b2r_run"], dir, RUN_MS);
      if (!built.ok) return { problem: `Bend refuses it: ${built.out.trim().slice(0, 600)}`, ms: 0 };
      const start = performance.now();
      const ran = await command([join(dir, "b2r_run"), "+RTS", "--threads", String(threads), "--gpu", "off"], dir, timeout);
      const ms = performance.now() - start;
      if (!ran.ok) return { problem: `it did not finish: ${ran.out.trim().slice(0, 200)}`, ms };
      const misses = new Map(ran.out.trim().split("\n").map((l) => [l.slice(0, l.indexOf(" ")), Number(l.slice(l.indexOf(" ") + 1))]));
      if (this.harness.tested.some((name) => !Number.isInteger(misses.get(name)))) return { problem: "a function gave no answer", ms };
      return { misses, ms };
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }
}

async function command(cmd: string[], cwd: string, timeout: number): Promise<{ readonly ok: boolean; readonly out: string }> {
  const p = Bun.spawn(cmd, { cwd, stdout: "pipe", stderr: "pipe", timeout });
  const [out, err] = await Promise.all([new Response(p.stdout).text(), new Response(p.stderr).text()]);
  return (await p.exited) === 0 ? { ok: true, out } : { ok: false, out: err || out };
}

const CHANGES: readonly (readonly [RegExp, (m: RegExpExecArray) => string])[] = [
  [/ (<=|<|>=|>|==|&&|\|\||\+|-|\*|\/) /g, (m) => ` ${{ "<=": "<", "<": "<=", ">=": ">", ">": ">=", "==": "!=", "&&": "||", "||": "&&", "+": "*", "-": "+", "*": "+", "/": "*" }[m[1]!]} `],
  [/\b(true|false)\b(?! =>)/g, (m) => (m[1] === "true" ? "false" : "true")],
  [/\b(\d+)(u64|u32)\b/g, (m) => `${Number(m[1]) + 1}${m[2]}`],
];

/** Kernels with one small mistake each, spread over all the places that could have one. */
function mutants(kernel: string, count: number): { readonly line: string; readonly kernel: string }[] {
  const text = plainRust(kernel);
  const start = text.search(/^(?:pub )?fn /m);
  const places = CHANGES.flatMap(([pattern, change]) => [...text.matchAll(pattern)].filter((m) => m.index > start).map((m) => ({ at: m.index, was: m[0], now: change(m) }))).sort((a, b) => a.at - b.at);
  const step = Math.max(1, places.length / count);
  return Array.from({ length: Math.min(count, places.length) }, (_, n) => {
    const { at, was, now } = places[Math.floor(n * step)]!;
    const line = text.slice(text.lastIndexOf("\n", at) + 1, text.indexOf("\n", at)).trim();
    return { line: `${was.trim()} -> ${now.trim()} in ${line.slice(0, 120)}`, kernel: text.slice(0, at) + now + text.slice(at + was.length) };
  });
}

async function compare(path: string, depth: number): Promise<boolean> {
  const pair = await Pair.load(path);
  const { misses, problem, ms } = await pair.run(depth);
  const { tested, skipped } = pair.harness;
  const wrong = [...(misses ?? [])].filter(([, n]) => n > 0);
  console.log(`${problem ? "FAIL" : wrong.length ? "DIFFER" : "SAME"} ${path}: ${tested.length} functions, ${(tested.length * 2 ** depth).toLocaleString("en")} comparisons, ${(ms / 1000).toFixed(2)} s`);
  if (problem) console.log(`  ${problem}`);
  for (const [name, n] of wrong) console.log(`  ${name}: ${n} of ${2 ** depth} inputs differ`);
  for (const why of skipped) console.log(`  not tested, ${why}`);
  return !problem && wrong.length === 0;
}

async function challenge(path: string, depth: number, count: number): Promise<boolean> {
  const pair = await Pair.load(path);
  const queue = mutants(pair.kernel, count);
  const total = queue.length;
  const survivors: string[] = [];
  await Promise.all(Array.from({ length: 6 }, async () => {
    for (let m = queue.shift(); m; m = queue.shift()) {
      const { misses, problem } = await pair.run(depth, m.kernel, MUTANT_MS, 3);
      if (problem?.startsWith("Bend refuses it")) throw new Error(`${m.line}: ${problem}`);
      if (misses && [...misses.values()].every((n) => n === 0)) survivors.push(m.line);
    }
  }));
  console.log(`${path}: noticed ${total - survivors.length} of ${total} changes`);
  for (const line of survivors) console.log(`  not noticed: ${line}`);
  return total > 0;
}

if (import.meta.main) {
  const { values, positionals } = parseArgs({ allowPositionals: true, options: { depth: { type: "string", default: "16" }, mutants: { type: "string" } } });
  if (positionals.length === 0) throw new TypeError("usage: bun scripts/roundtrip.ts [--depth N] [--mutants N] KERNEL...");
  let ok = true;
  for (const path of positionals.map((p) => resolve(p))) {
    try {
      ok = (values.mutants ? await challenge(path, Number(values.depth), Number(values.mutants)) : await compare(path, Number(values.depth))) && ok;
    } catch (error) {
      ok = false;
      console.log(`FAIL ${basename(path)}: ${(error as Error).message.slice(0, 600)}`);
    }
  }
  process.exit(ok ? 0 : 1);
}
