#!/usr/bin/env bun
// not Bend: a test driver, which runs Bend's own runtime and the translations of b2r.
//
// Run every probe that structural mode accepts, in Bend's own runtime and in
// the translated Rust, on the same generated inputs. Compare every answer.
//
//   bun scripts/differential.ts [NAME...]          test all probes, or only these
//   bun scripts/differential.ts --wasm [NAME...]   the same, as WebAssembly
//   bun scripts/differential.ts --gpu [NAME...]    in Chrome too, with a GPU for what Bend marks with `!`
//   bun scripts/differential.ts --python [NAME...] Python against Bend and the JS-callable Wasm exports
//
// With --wasm, a probe that JavaScript can call goes through the interface that
// the option of that name writes. The others print their answers in the module.
// With --python, those are the probes to compare. Each of the others has a line that
// says why not. One without a Python module is a failure: see python_differential.ts.
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { cpus, tmpdir } from "node:os";
import { basename, dirname, join } from "node:path";
import { emitRattleCrate } from "../src/emit_rattle.ts";
import { pythonModule, pythonPath } from "../src/python.ts";
import { extractIrModule, qualifyPrefix, type IrAdt, type IrDef, type IrModule, type IrProgram, type IrType } from "../src/ir.ts";
import { loadVerifiedBendBundle, type LTerm } from "../src/loader.ts";
import { childField } from "../src/recursive.ts";
import { unapply } from "../src/structural.ts";
import { buildWasm, cpuEntries, hostCall, isProof, runtimeTag as tag, wasmModule, type WasmModule } from "../src/wasm.ts";
import { flatArrays, type FlatArrays } from "../src/wasm_arrays.ts";
import { withBrowser } from "./gpu-browser.ts";
import { allProbes, compilerDir, lock, programProbes, writeProbe, type Probe } from "./coverage-probes.ts";
import { plainRust } from "../src/plain-rust.ts";
import { askChecker, checkHost, judge, missingFeature, pythonDriver, pythonVersion, refusal, runPython, summary, type Compared, type Exclusion } from "./python_differential.ts";

const CASES = 48;
/** An IO program is stopped after this many requests. */
const STEPS = 12;

// These take a depth: their work doubles, or quadruples, with every step.
const DEPTH = new Set(["Array.new", "array of 2^d slots", "Image.free", "Nat.pow", "parallel let of recursive calls",
  "double a closure", "double a callback"]);

/** One value, written for each runtime, and for Bend's checker if it may have to evaluate a probe with it. */
interface Value {
  readonly js: string;
  readonly rust: string;
  /** In the form of python/kernel.py, which has none for what only a host can make. */
  readonly py?: string;
  readonly term?: string;
}

const text = (s: string, adt: IrAdt): Value => {
  const [nil, cons] = adt.ctors.map((c) => `${adt.shortName}::${c.shortName}`);
  // The same fixture constructs an owned Box in the Rattle projection
  // and an immutable Rc when the Wasm kernel shares recursive children.
  const rust = [...s].reduceRight((t, c) => `${cons}(${c.codePointAt(0)}u32, (${t}).into())`, nil!);
  return { js: JSON.stringify(s), rust, py: JSON.stringify(s) };
};

// As bits: both zeros, 1, 1.5, -2.5, 0.1, 2, -1, 3e9, 2^32, 1e10, the least and
// greatest finite numbers, both infinities and the NaN.
const F32_SAMPLES = [0, 0x80000000, 0x3f800000, 0x3fc00000, 0xc0200000, 0x3dcccccd, 0x40000000, 0xbf800000, 0x4f32d05e, 0x4f800000,
  0x501502f9, 0x60ad78ec, 1, 0x7f7fffff, 0x7f800000, 0xff800000, 0x7fc00000];
// Enumerate even the longest pair of plain numeric inputs.
const PAIRS = F32_SAMPLES.length ** 2;

/** The n of a Word(n) in this type, if it is a literal. */
function wordWidth(term: unknown): number | undefined {
  if (typeof term !== "object" || term === null) return;
  const { $, f, x } = term as { $?: string; f?: { $: string; k?: string }; x?: LTerm };
  if ($ === "App" && f?.$ === "Ref" && f.k === "Word") {
    let n = 0;
    let cur = x;
    for (; cur?.$ === "Ctr" && cur.k === "Succ"; cur = cur.x[0]) n++;
    return cur?.$ === "Ctr" && cur.k === "Zero" ? n : undefined;
  }
  for (const child of Object.values(term)) {
    const found = wordWidth(child);
    if (found !== undefined) return found;
  }
}

// Small values first, then the edges of each representation. Two arrays of one size
// have the same items, unless `turn` moves them on: then those of the next argument
// and the next field differ, and an answer shows which one an item came from.
function samples(type: IrType, ir: IrModule, depth: number, naturals: readonly number[], width = 3, turn?: number): Value[] {
  switch (type.kind) {
    case "Bool": return ["false", "true"].map((b) => ({ js: b, rust: b, py: b === "true" ? "True" : "False", term: b === "true" ? "True{}" : "False{}" }));
    case "Nat": return naturals.map((n) => ({ js: `${n}`, rust: `${n}u64`, py: `${n}`, term: `${n}n` }));
    case "U32": return [0, 1, 2, 7, 31, 48, 65, 0x7fffffff, 0x80000000, 0xffffffff].map((n) => ({ js: `${n}`, rust: `${n}u32`, py: `${n}`, term: `${n}` }));
    case "F32": return F32_SAMPLES.map((bits) => ({ js: `f32(${bits})`, rust: `f32::from_bits(${bits}u32)`, py: `f32(${bits})` }));
    case "Char": return ["a", "Z", "0", "9", " ", "\n", "é", "水", "🦀"].map((c) => ({ js: JSON.stringify(c), rust: `${c.codePointAt(0)}u32`, py: `${c.codePointAt(0)}` }));
    case "Adt": {
      const adt = ir.adtByName.get(type.name)!;
      if (adt.handle) return [1, 2, 3].map((id) => ({ js: adt.given ? `given("${adt.shortName}", ${id})` : `{handle: "${adt.shortName}", id: ${id}}`, rust: adt.kind === "enum" ? `${adt.shortName}::${adt.ctors[0]!.shortName}(${id}u64)` : `${adt.shortName} { id: ${id}u64 }` }));
      // The value of another argument decides which of these Bend can take.
      if (adt.union || adt.empty) return [];
      if (isProof(adt)) return [{ js: "null", rust: `${adt.shortName}::${adt.ctors[0]!.shortName}`, py: "None", term: "{==}" }];
      if (adt.fullName === "String") return ["", "a", "ab", "ba", "0", "12", " a b ", "水🦀", "aaa"].map((s) => text(s, adt));
      if (adt.fullName === "Word") {
        const [nil, cons] = adt.ctors.map((c) => `${adt.shortName}::${c.shortName}`);
        // The type fixes the length, and the target only answers for that one.
        const patterns = [() => false, () => true, (i: number) => i === 0, (i: number) => i === width - 1, (i: number) => i % 2 === 0, (i: number) => i % 3 === 1];
        return patterns.map((bit) => Array.from({ length: width }, (_, i) => bit(i)).reduceRight<Value>((t, b) => ({
          js: `{$: "WCon", head: ${b}, tail: ${t.js}}`, rust: `${cons}(${b}, (${t.rust}).into())`,
          py: `{"$": "WCon", "head": ${b ? "True" : "False"}, "tail": ${t.py}}`,
        }), { js: '{$: "WNil"}', rust: nil!, py: '{"$": "WNil"}' }));
      }
      if (adt.fullName === "Array") {
        const cell = adt.ctors[0]!.fields[0]!;
        const items = samples(cell.type, ir, depth - 1, naturals, width, turn);
        // main.rs makes an array as its kernel does: see rustMakers.
        const build = (xs: readonly Value[]): string => xs.length === 1 ? `b2r_leaf_${adt.shortName}(${xs[0]!.rust})`
          : `b2r_node_${adt.shortName}(${build(xs.slice(0, xs.length / 2))}, ${build(xs.slice(xs.length / 2))})`;
        const term = (xs: readonly Value[]): string => xs.length === 1 ? `ALeaf{${xs[0]!.term}}`
          : `ANode{${term(xs.slice(0, xs.length / 2))}, ${term(xs.slice(xs.length / 2))}}`;
        return [1, 2, 4, 8].map((size) => {
          const xs = Array.from({ length: size }, (_, i) => items[(i * 3 + size + (turn ?? 0)) % items.length]!);
          return { js: `[${xs.map((x) => x.js).join(", ")}]`, rust: build(xs), py: `[${xs.map((x) => x.py).join(", ")}]`, term: term(xs) };
        });
      }
      return adt.ctors.flatMap((ctor) => {
        if (depth <= 0 && ctor.fields.some((f) => childField(adt, f, ir.trees))) return [];
        const fields = ctor.fields.map((f, j) => samples(f.type, ir, depth - 1, naturals, width, turn === undefined ? undefined : turn + j));
        if (fields.some((f) => f.length === 0)) return [];
        const count = Math.min(6, Math.max(1, ...fields.map((f) => f.length)));
        return Array.from({ length: count }, (_, i) => {
          const args = fields.map((f, j) => f[(i + j) % f.length]!);
          const js = `{${[`$: ${JSON.stringify(tag(ctor.fullName))}`, ...args.map((a, j) => `${ctor.fields[j]!.name}: ${a.js}`)].join(", ")}}`;
          const boxed = args.map((a, j) => (childField(adt, ctor.fields[j]!, ir.trees) ? `(${a.rust}).into()` : a.rust));
          const rust = adt.kind === "struct" ? `${adt.shortName} { ${boxed.map((a, j) => `${ctor.fields[j]!.rustName}: ${a}`).join(", ")} }`
            : boxed.length ? `${adt.shortName}::${ctor.shortName}(${boxed.join(", ")})` : `${adt.shortName}::${ctor.shortName}`;
          const py = `{${[`"$": ${JSON.stringify(tag(ctor.fullName))}`, ...args.map((a, j) => `${JSON.stringify(ctor.fields[j]!.name)}: ${a.py}`)].join(", ")}}`;
          return { js, rust, py, term: `${ctor.fullName}{${args.map((a) => a.term).join(", ")}}` };
        });
      });
    }
    default: throw new Error(`no samples for ${type.kind}`);
  }
}

/** The answers of a function whose first argument, a Bool, chooses the type of its answer. */
function givenChoices(given: NonNullable<IrAdt["given"]>, ir: IrModule): Value[][] | undefined {
  const union = given.answer.kind === "Adt" ? ir.adtByName.get(given.answer.name) : undefined;
  if (!union?.union || union.ctors.length !== 2 || given.params[0]?.kind !== "Bool") return;
  return union.ctors.map((c) => answersFor(c.fields[0]!.type, ir).map((v) => ({ js: v.js, rust: `${union.shortName}::${c.shortName}(${v.rust})` })));
}

/** What the scripted host answers, in turn. */
const answersFor = (type: IrType, ir: IrModule): Value[] => samples(type, ir, 2, [0, 1, 2, 5]).slice(0, 7);

// Observe a returned function at the same arguments in both runtimes.
function applications(adt: IrAdt, ir: IrModule) {
  const apply = adt.given?.apply && ir.defByName.get(adt.given.apply);
  if (!apply || !adt.given || adt.kind !== "enum") return;
  const inputs = adt.given.params.map((t) => answersFor(t, ir));
  // Nobody can call a function that takes a value of an empty type.
  const callable = !adt.given.params.some((t) => t.kind === "Adt" && ir.adtByName.get(t.name)!.empty);
  // An answer that holds a function without samples cannot be compared, and has to say so.
  const unsampled = callable && inputs.some((xs) => !xs.length);
  const rows = !callable || unsampled ? [] : Array.from({ length: Math.max(1, ...inputs.map((xs) => xs.length)) }, (_, i) =>
    inputs.map((xs, j) => xs[(i + j) % xs.length]!));
  const result = apply.returnType;
  const step = result.kind === "Adt" && ir.adtByName.get(result.name)?.fullName === "IO.OP" ? result.name : "";
  return { apply, rows, step, unsampled };
}

/** Rust that writes down what `x` refers to. */
const rustShow = (t: IrType, x: string): string =>
  t.kind === "Adt" ? `show_${t.name}(${x})` : t.kind === "F32" ? `show_f32(${x})` : t.kind === "Char" ? `show_char(*${x})` : `(${x}).to_string()`;

/** What makes the arrays of the samples. With `flat`, a perfect one is a block of memory, as an argument from JavaScript is. */
function rustMakers(ir: IrModule, flat: FlatArrays | undefined): string[] {
  return ir.adts.filter((adt) => !adt.typeParams?.length && adt.fullName === "Array").map((adt) => {
    const { shortName: name, ctors: [leaf, node] } = adt;
    const cell = leaf!.fields[0]!;
    const item = cell.type.kind === "Adt" ? cell.type.name : cell.type.kind === "Nat" ? "u64" : cell.type.kind === "Bool" ? "bool" : cell.type.kind === "F32" ? "f32" : "u32";
    const [one, two] = flat?.has(name) ? [`${name}::leaf(x)`, `${name}::node(xs, ys)`]
      : [`${name}::${leaf!.shortName}(${childField(adt, cell, ir.trees) ? "Box::new(x)" : "x"})`, `${name}::${node!.shortName}(Box::new(xs), Box::new(ys))`];
    return `fn b2r_leaf_${name}(x: ${item}) -> ${name} { ${one} }\nfn b2r_node_${name}(xs: ${name}, ys: ${name}) -> ${name} { ${two} }`;
  });
}

// Both printers write constructors as Name(field, ...), scalars as numbers.
function rustPrinters(ir: IrModule, flat?: FlatArrays): string {
  const f32 = "fn show_f32(x: &f32) -> String { if x.is_nan() { \"nan\".to_string() } else { x.to_bits().to_string() } }";
  const char = "fn show_char(x: u32) -> String { char::from_u32(x).map_or(0xFFFD, |c| c as u32).to_string() }";
  return [f32, char, ...rustMakers(ir, flat), ...ir.adts.filter((adt) => !adt.typeParams?.length).map((adt) => {
    const calls = applications(adt, ir);
    if (calls) {
      const own = adt.handle ? `${adt.shortName}::${adt.ctors[0]!.shortName}(id) => format!("${adt.shortName}({},)", id),` : "";
      const answers = calls.rows.map((row) => {
        const value = `kernel::${calls.apply.rustName}(${["other.clone()", ...row.map((v) => v.rust)].join(", ")})`;
        return calls.step ? `drive_${calls.step}(${value})` : rustShow(calls.apply.returnType, `&${value}`);
      });
      return `fn show_${adt.shortName}(x: &${adt.shortName}) -> String {
    match x { ${own} other => ${calls.unsampled ? '"no samples".to_string()' : answers.length ? `[${answers.join(", ")}].join("|")` : "String::new()"} }
}`;
    }
    if (adt.given?.program && adt.kind === "enum") {
      const own = adt.handle ? `${adt.shortName}::${adt.ctors[0]!.shortName}(id) => format!("${adt.shortName}({},)", id),` : "";
      const start = ir.defByName.get(adt.given.start!)!.rustName;
      return `fn show_${adt.shortName}(x: &${adt.shortName}) -> String {
    match x { ${own}
        other => ["{".to_string(), drive_${stepOf(adt, ir)}(kernel::${start}(other.clone())), "}".to_string()].concat() }
}`;
    }
    if (adt.empty) return `fn show_${adt.shortName}(x: &${adt.shortName}) -> String { match x.never {} }`;
    const arms = adt.ctors.map((c) => {
      // Bend has the bare value.
      if (adt.union) return `        ${adt.shortName}::${c.shortName}(f0) => ${rustShow(c.fields[0]!.type, "f0")},`;
      const names = c.fields.map((_, i) => `f${i}`);
      const pattern = adt.kind === "struct" ? `${adt.shortName} { ${c.fields.map((f, i) => `${f.rustName}: f${i}`).join(", ")} }`
        : names.length ? `${adt.shortName}::${c.shortName}(${names.join(", ")})` : `${adt.shortName}::${c.shortName}`;
      return `        ${pattern} => ["${tag(c.fullName)}(".to_string()${c.fields.map((f, i) => `, ${rustShow(f.type, names[i]!)}, ",".to_string()`).join("")}, ")".to_string()].concat(),`;
    });
    // Bend has the tree, so write that.
    if (flat?.has(adt.shortName) || flat?.isCells(adt.shortName)) arms.push(`        ${adt.shortName}::Flat(_) => show_${adt.shortName}(&x.clone().open()),`);
    return `fn show_${adt.shortName}(x: &${adt.shortName}) -> String {\n    match x {\n${arms.join("\n")}\n    }\n}`;
  })].join("\n");
}

function jsPrinter(type: IrType, ir: IrModule): string {
  const table = Object.fromEntries(ir.adts.map((adt) => [adt.shortName, {
    text: adt.fullName === "String",
    array: adt.fullName === "Array",
    handle: adt.handle === true,
    apply: !!adt.given?.apply,
    step: stepOf(adt, ir),
    proof: isProof(adt),
    union: adt.union ? adt.ctors.map((c) => c.fields[0]!.type).map((t) => [t.kind, t.kind === "Adt" ? t.name : ""]) : null,
    ctors: Object.fromEntries(adt.ctors.map((c) => [tag(c.fullName), c.fields.map((f) => [f.name, f.type.kind, f.type.kind === "Adt" ? f.type.name : ""])])),
  }]));
  return `((v) => show(${JSON.stringify(table)}, ${JSON.stringify([type.kind, type.kind === "Adt" ? type.name : ""])}, v))`;
}

const JS_SHOW = `
// Bend keeps a number that is no character in four units, the first of which is
// 0xDC00. To the outside it gives U+FFFD, as these printers do on both sides.
function codes(text) {
  const found = [];
  for (let i = 0; i < text.length;) {
    const c = text.codePointAt(i);
    found.push(c >= 0xD800 && c <= 0xDFFF ? 0xFFFD : c);
    i += c === 0xDC00 ? 4 : c > 0xFFFF ? 2 : 1;
  }
  return found;
}
const f32 = (bits) => new Float32Array(new Uint32Array([bits]).buffer)[0];
function fits(table, [kind, name], v) {
  if (kind === "Char") return typeof v === "string" && codes(v).length === 1;
  if (kind !== "Adt") return typeof v === { Bool: "boolean", Nat: "number", U32: "number", F32: "number" }[kind];
  const adt = table[name];
  if (adt.proof && v === null) return true;
  if (adt.union) return adt.union.some((t) => fits(table, t, v));
  if (adt.handle) return v?.handle === name;
  return adt.text ? typeof v === "string" : adt.array ? Array.isArray(v) : v !== null && typeof v === "object" && v.$ in adt.ctors;
}
function show(table, [kind, name], v) {
  if (kind === "Char") return String(codes(v)[0]);
  if (kind === "F32") return v !== v ? "nan" : String(new Uint32Array(new Float32Array([v]).buffer)[0]);
  if (kind !== "Adt") {
    if (!fits(table, [kind, name], v)) throw new TypeError("not a " + kind);
    return String(v);
  }
  const adt = table[name];
  if (adt.proof && v === null) return "EqProof.Shown()";
  if (adt.union) {
    const types = adt.union.filter((t) => fits(table, t, v));
    if (types.length !== 1) throw new TypeError(types.length + " types of " + name + " fit the value");
    return show(table, types[0], v);
  }
  if (adt.text) return codes(v).map((c) => "SCon(" + c + ",").join("") + "SNil()" + ",)".repeat(codes(v).length);
  if (adt.apply && v.id === undefined) return GIVEN[name].apply(v);
  // A program that the kernel made for the host: run it to see what it does.
  if (adt.step && v.id === undefined) return "{" + drive(v, adt.step) + "}";
  if (adt.handle) {
    if (v?.handle !== name) throw new TypeError("not a " + name);
    return Object.keys(adt.ctors)[0] + "(" + v.id + ",)";
  }
  if (adt.array && Array.isArray(v)) {
    const half = v.length / 2;
    return v.length === 1 ? show(table, [kind, name], { $: "ALeaf", ...(adt.ctors.ALeaf[0] && { [adt.ctors.ALeaf[0][0]]: v[0] }) })
      : "ANode(" + show(table, [kind, name], v.slice(0, half)) + "," + show(table, [kind, name], v.slice(half)) + ",)";
  }
  const fields = adt.ctors[v.$];
  if (!fields) throw new TypeError("unknown constructor " + v.$);
  return v.$ + "(" + fields.map(([f, k, n]) => show(table, [k, n], v[f]) + ",").join("") + ")";
}
`;

// Run an IO program in Bend. The script plays the host: it answers each request
// with the next sample of the answer's type, and writes down what was asked.
const JS_DRIVE = `
function drive(program, type) {
  const { requests, print } = STEPS[type];
  const go = (op, step) => {
    if (op.$ === "Emit") return ["Emit(" + print(op.value) + ",)"];
    if (op.$ === "Halt") return ["Halt(" + op.code + "," + JSON.stringify(codes(op.message)) + ",)"];
    if (op.$ === "Exit") return ["Exit(" + op.code + ",)"];
    if (step === ${STEPS}) return ["more"];
    // An action can occur at several types, which Bend does not pass. If one of
    // them does not fit here, or further on, it is another.
    let failure = new TypeError("unknown action " + op.$);
    for (const r of requests[op.$] ?? []) {
      try {
        // Bend passes null for an argument that is a type.
        const args = op.args.length === r.args.length ? op.args : op.args.filter((a) => a !== null);
        if (args.length !== r.args.length) throw new TypeError("wrong number of arguments for " + op.$);
        const said = op.$ + "(" + args.map((a, n) => r.args[n](a) + ",").join("") + ")";
        return [said, ...go(op.kont(r.answers[step % r.answers.length]), step + 1)];
      } catch (error) {
        if (!(error instanceof TypeError)) throw error;
        failure = error;
      }
    }
    throw failure;
  };
  return go(typeof program === "function" ? program((value) => ({ $: "Emit", value })) : program, 0).join(" ; ");
}
`;

// A function from outside gives the same answer in both runtimes: one of the
// samples, chosen by its arguments. One that returns an IO program makes a request.
const JS_GIVEN = `
const pick = (text, n) => { let s = 0; for (const c of text) s = (s * 31 + c.codePointAt(0)) % 65521; return s % n; };
const collect = (n, f) => (...xs) => xs.length < n ? collect(n - xs.length, (...ys) => f(...xs, ...ys)) : xs.length > n ? f(...xs.slice(0, n))(...xs.slice(n)) : f(...xs);
function given(name, id) {
  const { params, io, answers } = GIVEN[name];
  const call = (...passed) => {
    const xs = passed.filter((_, n) => params[n]);
    if (io) return (k) => ({ $: name, args: [self, ...xs], kont: k });
    const all = answers(xs[0]);
    return all[pick(xs.map((x, n) => params.filter(Boolean)[n](x) + ",").join(""), all.length)];
  };
  const self = params.length === 0 ? call() : collect(params.length, call);
  self.id = id;
  self.handle = name;
  return self;
}
`;

function jsGiven(ir: IrModule): string {
  const types = ir.adts.flatMap(({ shortName, given }) => {
    if (!given) return [];
    // Bend passes nothing for an erased argument, and a filler for a proof.
    const params = [...given.params];
    const printers = given.passed.flatMap((p) => (p === "nothing" ? [] : [p === "proof" ? "null" : jsPrinter(params.shift()!, ir)]));
    const js = (values: readonly Value[]) => `[${values.map((v) => v.js).join(", ")}]`;
    const choices = givenChoices(given, ir);
    const calls = applications(ir.adtByName.get(shortName)!, ir);
    const observations = calls?.rows.map((row) => {
      const values = [...row];
      const args = given.passed.flatMap((p) => p === "nothing" ? [] : [p === "proof" ? "null" : values.shift()!.js]);
      const value = args.reduce((f, a) => `${f}(${a})`, "f");
      if (given.io) return `drive(${value}, "${calls.step}")`;
      const printed = `${jsPrinter(given.answer, ir)}(${value})`;
      return calls.step ? `"Emit(" + ${printed} + ",)"` : printed;
    });
    return [`${shortName}: {io: ${given.io}, params: [${printers.join(", ")}], apply: f => ${calls?.unsampled ? `{ throw new Error("no samples for ${shortName}"); }` : `[${observations?.join(", ") ?? ""}].join("|")`}, answers: (first) => ${
      choices ? `first ? ${js(choices[0]!)} : ${js(choices[1]!)}` : js(answersFor(given.answer, ir))}}`];
  });
  return `const GIVEN = {${types.join(", ")}};\n${JS_GIVEN}`;
}

/** The step type of a program that is held as a value. */
function stepOf(adt: IrAdt, ir: IrModule): string {
  const step = adt.given?.start && ir.defByName.get(adt.given.start)?.returnType;
  return step && step.kind === "Adt" ? step.name : "";
}
const stepTypes = (ir: IrModule) => ir.adts.filter((a) => a.fullName === "IO.OP");

function jsSteps(ir: IrModule): string {
  const types = stepTypes(ir).map((step) => {
    const requestsHere = ir.programs?.find((p) => p.step === step.shortName)?.requests ?? [];
    const byAction = Map.groupBy(requestsHere.filter((r) => r.action !== ir.continueAction), (r) => r.action);
    const requests = [...byAction].map(([action, kinds]) => `"${action}": [${kinds.map((r) => {
      const args = step.ctors.find((c) => c.shortName === r.ctor)!.fields.slice(0, -1).map((f) => jsPrinter(f.type, ir));
      return `{args: [${args.join(", ")}], answers: [${answersFor(r.answer, ir).map((v) => v.js).join(", ")}]}`;
    }).join(", ")}]`);
    return `${step.shortName}: {requests: {${requests.join(", ")}}, print: ${jsPrinter(step.ctors[0]!.fields[0]!.type, ir)}}`;
  });
  return `const STEPS = {${types.join(", ")}};\n`;
}

/** The same script for the translation. */
function rustDrivers(ir: IrModule): string {
  const types = stepTypes(ir);
  if (!types.length) return "";
  const string = ir.adts.find((a) => a.fullName === "String")!;
  const cons = string.ctors.find((c) => c.fullName === "SCon")!;
  const helpers = `fn pick(text: &str, n: u64) -> u64 { let mut s = 0u64; for c in text.chars() { s = (s * 31 + c as u64) % 65521; } s % n }
fn text(t: &${string.shortName}) -> String {
    let (mut codes, mut rest) = (std::vec::Vec::new(), t);
    while let ${string.shortName}::${cons.shortName}(c, tail) = rest { codes.push(show_char(*c)); rest = tail; }
    ["[".to_string(), codes.join(","), "]".to_string()].concat()
}
`;
  return helpers + types.map((step) => rustDriver(ir, step, ir.programs?.find((p) => p.step === step.shortName))).join("");
}

function rustDriver(ir: IrModule, step: IrAdt, program: IrProgram | undefined): string {
  const arms = (program?.requests ?? []).map((r) => {
    const resume = ir.defByName.get(r.resume)!.rustName;
    if (r.action === ir.continueAction) {
      return `            ${step.shortName}::${r.ctor}(value, next) => { step = kernel::${resume}(next, value); continue; }`;
    }
    const fields = step.ctors.find((c) => c.shortName === r.ctor)!.fields.slice(0, -1);
    const answers = answersFor(r.answer, ir).map((v) => v.rust);
    const given = ir.adtByName.get(r.action)?.given;
    const choices = given && givenChoices(given, ir)?.map((c) => c.map((v) => v.rust));
    if (given?.io === false) {
      const choose = (from: readonly string[]) => `match pick(&asked, ${from.length}) { ${from.map((a, n) => `${n === from.length - 1 ? "_" : n} => ${a}`).join(", ")} }`;
      // An ordinary function: Bend calls it without telling anybody.
      const text = fields.slice(1).map((f, n) => `${rustShow(f.type, `&a${n + 1}`)}, ",".to_string()`).join(", ");
      return `            ${step.shortName}::${r.ctor}(${[...fields.map((_, n) => `a${n}`), "next"].join(", ")}) => {
                let asked = [${text}].concat();
                let answer = ${choices ? `if a1 { ${choose(choices[0]!)} } else { ${choose(choices[1]!)} }` : choose(answers)};
                step = kernel::${resume}(next, answer);
                continue;
            }`;
    }
    return `            ${step.shortName}::${r.ctor}(${[...fields.map((_, n) => `a${n}`), "next"].join(", ")}) => {
                if count == ${STEPS} { seen.push("more".to_string()); return seen.join(" ; "); }
                seen.push(["${r.action}(".to_string()${fields.map((f, n) => `, ${rustShow(f.type, `&a${n}`)}, ",".to_string()`).join("")}, ")".to_string()].concat());
                let answer = match count % ${answers.length} { ${answers.map((a, n) => `${n === answers.length - 1 ? "_" : n} => ${a}`).join(", ")} };
                kernel::${resume}(next, answer)
            }`;
  });
  const [emit, halt, exit] = step.ctors;
  return `fn drive_${step.shortName}(mut step: ${step.shortName}) -> String {
    let (mut seen, mut count) = (std::vec::Vec::<String>::new(), 0);
    loop {
        step = match step {
            ${step.shortName}::${emit!.shortName}(value) => { seen.push(["Emit(".to_string(), ${rustShow(emit!.fields[0]!.type, "&value")}, ",)".to_string()].concat()); return seen.join(" ; "); }
            ${step.shortName}::${halt!.shortName}(code, message) => { seen.push(["Halt(".to_string(), code.to_string(), ",".to_string(), text(&message), ",)".to_string()].concat()); return seen.join(" ; "); }
            ${step.shortName}::${exit!.shortName}(code) => { seen.push(["Exit(".to_string(), code.to_string(), ",)".to_string()].concat()); return seen.join(" ; "); }
${arms.join("\n")}
        };
        count += 1;
    }
}
`;
}

/** The names in a parameter list. A type can hold commas of its own. */
function parameterNames(params: string): string[] {
  const names: string[] = [];
  let depth = 0;
  let start = 0;
  for (let i = 0; i <= params.length; i++) {
    const c = params[i];
    if (c !== undefined && "(<{[".includes(c)) depth++;
    else if (c !== undefined && ")}]".includes(c) || (c === ">" && params[i - 1] !== "-")) depth--;
    else if ((c === undefined || c === ",") && depth === 0 && i > start) {
      names.push(/^\s*[-+]?(\w+)/.exec(params.slice(start, i))![1]!);
      start = i + 1;
    }
  }
  return names;
}

export interface Outcome {
  readonly name: string;
  readonly cases: number;
  /** Inputs on which Bend itself stopped, so that there was no answer. */
  readonly stopped: number;
  readonly why?: string;
  /** Bend cannot run it by itself, so its checker confirmed the answers. */
  readonly checker?: true;
  /** It went through the JavaScript interface of the WebAssembly module. */
  readonly host?: true;
  /** With `--gpu`, where each `!` ran. Every answer is that of WebAssembly alone. */
  readonly ran?: readonly Ran[];
  /** The same if F32 may be rounded otherwise, and whether the answers are still equal. */
  readonly approximate?: { readonly ran: readonly Ran[]; readonly same: boolean };
  /** With `--python`, what became of each row, and why a probe is not compared at all. */
  readonly python?: Compared;
  readonly excluded?: Exclusion;
  readonly problem?: string;
}

/** An answer that the Rust program printed as Name(field,...,), as Bend writes it. */
function asTerm(answer: string, type: IrType, ir: IrModule): string {
  let at = 0;
  const read = (t: IrType): string => {
    const word = /^\w*/.exec(answer.slice(at))![0];
    at += word.length;
    if (t.kind !== "Adt") return t.kind === "Nat" ? `${word}n` : word;
    const { fields } = ir.adtByName.get(t.name)!.ctors.find((c) => tag(c.fullName) === word)!;
    at++;
    const parts = fields.map((f) => {
      const part = read(f.type);
      at++;
      return part;
    });
    at++;
    return `${word}{${parts.join(", ")}}`;
  };
  return read(type);
}

// Bend compiles the inner helpers of its array operations only as a part of
// them. Its checker can evaluate them too: it accepts {==} only if both sides
// come to the same value.
async function confirm(item: Probe, rows: readonly (readonly Value[])[], answers: readonly string[], at: string): Promise<string | undefined> {
  const [, type] = /^def probe\(.*\) -> (.+):$/m.exec(item.source!)!;
  writeProbe(join(at, "answers.bend"), item, rows.map((row, i) =>
    `\ndef b2r_case${i}() -> {probe(${row.map((v) => v.term).join(", ")}) == ${answers[i]} : ${type}}:\n  {==}\n`).join(""));
  const checked = await run(["bun", join(compilerDir, "bend2/main.ts"), "answers.bend", "--check-only"], at);
  return checked.ok ? undefined : `Bend's checker: ${checked.out.trim().slice(0, 300)}`;
}

async function run(cmd: string[], cwd: string, timeout = 20_000): Promise<{ readonly ok: boolean; readonly out: string }> {
  const p = Bun.spawn(cmd, { cwd, env: process.env, stdout: "pipe", stderr: "pipe", timeout });
  const [out, err] = await Promise.all([new Response(p.stdout).text(), new Response(p.stderr).text()]);
  return (await p.exited) === 0 ? { ok: true, out } : { ok: false, out: err };
}

// WebAssembly has no standard output, so what the program prints goes to a buffer.
const WASM_PRINT = `thread_local! { static OUT: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) }; }
macro_rules! println { ("{}", $x:expr) => { { let line = $x; OUT.with_borrow_mut(|out| { out.push_str(&line); out.push('\\n'); }) } } }
#[no_mangle] pub extern "C" fn b2r_run() -> usize { answers(); OUT.with_borrow(|out| out.len()) }
#[no_mangle] pub extern "C" fn b2r_text() -> *const u8 { OUT.with_borrow(|out| out.as_ptr()) }
`;
// Nobody answers for a GPU here.
const WASM_RUN = `const { instance: { exports: wasm } } = await WebAssembly.instantiate(await Bun.file("index.wasm").arrayBuffer(), { b2r: { wants: () => 0, unfit: () => {}, bang: () => -1 } });
const length = wasm.b2r_run();
process.stdout.write(new Uint8Array(wasm.memory.buffer, wasm.b2r_text(), length));
`;

/** In a page: the answers of WebAssembly alone, then with a GPU, and then with one that may round F32 its own way. */
const GPU_RUN = `import kernels from "./wasm/kernels.js";
import { withGpu } from "./wasm/gpu.js";
const module = await WebAssembly.compile(await (await fetch(new URL("./index.wasm", import.meta.url))).arrayBuffer());
const attempt = (host) => {
  const words = (at, length) => new Uint32Array(wasm.memory.buffer, at >>> 0, length);
  const write = (values) => { const at = wasm.b2r_room(values.length); words(at, values.length).set(values); return values.length; };
  const { exports: wasm } = new WebAssembly.Instance(module, { b2r: { wants: host.wants, unfit: host.unfit,
    bang: (kernel, args, n, heap, m) => host.bang(kernel, words(args, n).slice(), words(heap, m).slice(), write) } });
  const length = wasm.b2r_run();
  return new TextDecoder().decode(new Uint8Array(wasm.memory.buffer, wasm.b2r_text(), length).slice());
};
const run = async (options) => { const ran = []; const out = await withGpu(attempt, kernels, { ...options, report: (r) => ran.push(r) }); return { out, ran }; };
export default { alone: attempt({ wants: () => 0, unfit: () => {}, bang: () => -1 }), exact: await run({}), approximate: await run({ approximate: true }) };
`;

/** Where the calls after `!` of one run went. */
export interface Ran { readonly call: string; readonly where: "gpu" | "wasm"; readonly reason?: string; readonly dispatches?: number }
interface GpuRun { readonly out: string; readonly ran: readonly Ran[] }
type Page = Parameters<Parameters<typeof withBrowser>[0]>[0];

async function runGpu(page: Page, id: string): Promise<{ readonly alone: string; readonly exact: GpuRun; readonly approximate: GpuRun }> {
  const said = await page.evaluate(`import("/${id}/gpu.mjs").then((m) => JSON.stringify(m.default), (e) => JSON.stringify({ failure: String(e.cause ?? e) }))`);
  const answer = JSON.parse(String(said));
  if (answer.failure) throw new Error(answer.failure);
  return answer;
}

/** Build and run one probe as WebAssembly, by its JavaScript interface if it has one. */
async function runWasm(at: string, host: boolean): Promise<{ readonly built: boolean; readonly ok: boolean; readonly out: string }> {
  try {
    await buildWasm(host ? join(at, "wasm") : at, host ? "lib.rs" : "main.rs");
  } catch (error) {
    if (!(error instanceof Error)) throw error;
    return { built: false, ok: false, out: `error: ${error.message}` };
  }
  return { built: true, ...await run(["bun", host ? "host.mjs" : "run.mjs"], at) };
}

interface PythonJob {
  readonly ir: IrModule;
  readonly probe: IrDef;
  /** What the emitter does not support, if there is no module. */
  readonly missing?: string;
}

/** Compare one Python module with what Bend's JavaScript said or, where it cannot run an `open` Array, with Bend's checker. */
async function comparePython({ ir, probe, missing }: PythonJob, item: Probe, rows: readonly (readonly Value[])[], read: (answer: string) => string,
  bend: { readonly ok: boolean; readonly out: string }, open: boolean, at: string, limit?: number): Promise<Outcome> {
  const ran = missing === undefined ? await runPython(at, rows.length, limit) : { answers: [], problem: `no Python module: ${missing}` };
  const wanted = bend.ok ? bend.out.split("\n").slice(0, -1) : [];
  const stops = wanted.filter((line) => line.startsWith("STOPPED "));
  // The checker needs the type of the answer in Bend's own words.
  const type = open ? new RegExp(`^def ${probe.shortName}\\(.*\\) -> (.+):$`, "m").exec(item.source!)?.[1] : undefined;
  const oracle = type !== undefined ? "checker" : bend.ok ? "javascript" : "none";
  const check = (definitions: string) => {
    writeProbe(join(at, "answers.bend"), item, `\n${definitions}`);
    return run(["bun", join(compilerDir, "bend2/main.ts"), "answers.bend", "--check-only"], at, limit);
  };
  const { problem: found, ...counts } = type !== undefined
    ? await askChecker({ ir, probe, type, rows: rows.map((row) => row.map((v) => v.term)), answers: ran.answers, read, check })
    : judge(rows.map((row) => row.map((v) => v.py).join(", ")), wanted, ran.answers);
  const problems = [
    ...(oracle === "none" ? [`Bend cannot run it: ${bend.out.split("\n").find((l) => l.startsWith("error:")) ?? "timeout"}`] : []),
    ...(ran.problem !== undefined ? [ran.problem] : []),
  ];
  // Without a module or an oracle, a row without an answer says nothing more. A wrong answer does.
  if (found !== undefined && (!problems.length || counts.different > 0)) problems.push(found);
  if (!problems.length && counts.agreed === 0) problems.push(`no input has an answer to compare: Bend stopped on ${counts.stopped} of ${rows.length}`);
  if (!problems.length) {
    const wasm = await runWasm(at, true);
    const difference = wasm.ok ? checkHost(wasm.out.split("\n").slice(0, -1), ran.answers, wanted)
      : `Wasm ${wasm.built ? "run" : "build"} failed: ${wasm.out.slice(0, 200)}`;
    if (difference) problems.push(difference);
  }
  return {
    name: item.name, cases: counts.agreed + counts.unrepresentable, stopped: counts.stopped,
    ...(!problems.length && { host: true as const }),
    ...(counts.stopped > 0 && { why: stops[0]!.slice("STOPPED ".length) }),
    ...(oracle === "checker" && { checker: true as const }),
    python: { ...counts, oracle, stops: stops.length, ...(missing !== undefined && { missing }) },
    ...(problems.length > 0 && { problem: problems.join("; ") }),
  };
}

/** The probes with these names, or all of them, or the programs that are given. A test can put another Python emitter in. */
export async function differential(only: readonly string[] = [], given?: readonly Probe[], mode: "native" | "wasm" | "gpu" | "python" = "native", emitPython = pythonModule): Promise<Outcome[]> {
  const wasm = mode !== "native";
  const probes = given ?? [...await allProbes(), ...programProbes].filter((p) => (p.source !== null || mode === "python") && (only.length === 0 || only.includes(p.name)));
  const dir = mkdtempSync(join(tmpdir(), "b2r-differential-"));
  try {
    const jobs: { item: Probe; id: string; rows: Value[][]; host: boolean; read: (answer: string) => string; python?: PythonJob }[] = [];
    const outcomes: Outcome[] = [];
    const prepare = async (n: number, item: Probe): Promise<void> => {
      const { name, source, entry = "probe", path } = item;
      const id = `p${n}`;
      const exclude = (excluded: Exclusion) => outcomes.push({ name, cases: 0, stopped: 0, excluded });
      if (mode === "python" && source === null) {
        exclude({ kind: "proof only", reason: "it has no program to run" });
        return;
      }
      mkdirSync(join(dir, id));
      const kernelPath = path ?? join(dir, id, "probe.bend");
      if (!path) writeProbe(kernelPath, item);
      // Next to the program, so that it finds what that imports. What runs it stays here.
      const oracle = path ? join(dirname(path), `b2r_${basename(path)}`) : join(dir, id, "oracle.bend");
      const writeOracle = (more = "") => (path ? writeFileSync(oracle, `${source}\n${more}`) : writeProbe(oracle, item, more));
      let ir: IrModule;
      let publicRows: ReturnType<typeof cpuEntries> = [];
      let kernel: string;
      let arity = 0;
      let proofs: boolean[] = [];
      let widths: (number | undefined)[] = [];
      let isProgram = false;
      let answerType = "";
      let isStep = false;
      let module: WasmModule | undefined;
      let flat: FlatArrays | undefined;
      try {
        const bundle = await loadVerifiedBendBundle({ compilerLockPath: lock, kernelPath, structural: true });
        ir = extractIrModule(bundle, { structural: true });
        if (mode === "python") publicRows = cpuEntries(bundle, ir);
        const source = bundle.book.tlds[`${qualifyPrefix(bundle.kernelNamespace)}${entry}`];
        if (source?.$ !== "Def") throw new TypeError(`${entry} is not a definition`);
        const call = hostCall(bundle, source);
        const { live, result } = call;
        ({ arity, proofs } = call);
        const { head, args } = unapply(result);
        isProgram = head.$ === "Ref" && head.k === "IO";
        if (isProgram) answerType = bundle.bend.term_show(args[0]!);
        isStep = result.$ === "ADT" && result.k === "IO.OP";
        widths = live.filter((_, i) => !proofs[i]).map((b) => wordWidth(b.A));
        kernel = emitRattleCrate(bundle, ir, { crateName: "probe" }).files.find((f) => f.relPath === "src/kernel.rt")!.content;
        if (wasm) [module, flat] = [wasmModule(bundle, ir, kernel), flatArrays(bundle, ir)];
      } catch (error) {
        const reason = mode === "python" && !given && !programProbes.some((p) => p.name === name) ? refusal(error) : undefined;
        if (reason !== undefined) {
          exclude({ kind: "refused before both backends", reason });
          return;
        }
        if (mode === "python") throw error;
        // coverage.ts reports what the inventory refuses. The longer programs must all pass.
        if (given || programProbes.some((p) => p.name === name)) {
          outcomes.push({ name, cases: 0, stopped: 0, problem: `refused: ${error instanceof Error ? error.message : String(error)}` });
        }
        return;
      }
      const probe = ir.defByName.get(entry);
      if (!probe) {
        outcomes.push({ name, cases: 0, stopped: 0, problem: "nothing to run" });
        return;
      }
      if (mode === "python" && !module?.exported.includes(entry)) {
        const reason = module?.leftOut.find((f) => f.name === entry)?.reason;
        if (reason === undefined) throw new Error("it is not exported, and the module does not say why");
        exclude({ kind: "not callable from JavaScript", reason });
        return;
      }
      // Even the small depth samples include Ackermann(4, 1).
      const naturals = name === "Ackermann" ? [0, 1, 2, 3] : DEPTH.has(name) ? [0, 1, 2, 3, 4] : [0, 1, 2, 3, 5, 31, 32, 40];
      const inputs = probe.params.map((p, n) => {
        const values = samples(p.type, ir, 3, naturals, widths[n], mode === "python" ? n : undefined);
        // Exercise the literal hits as well as the usual boundary values.
        if (name === "segmented natural table") return samples(p.type, ir, 3, Array.from({ length: 132 }, (_, i) => i));
        if (name === "large natural literals" || name === "literal predecessor") {
          values.push(...samples(p.type, ir, 3, [64, 65, 66, 299, 300, 301]));
        }
        if (name === "hundred word literals") {
          for (let i = 1; i <= 101; i++) if (!values.some((v) => v.js === String(i))) values.push({ js: String(i), rust: `${i}u32`, py: String(i) });
        }
        if (name === "character literals") values.push({ js: '"A"', rust: "65u32", py: "65" });
        if (name === "text with a common prefix" && p.type.kind === "Adt") {
          const adt = ir.adtByName.get(p.type.name)!;
          for (const s of ["hi", "ho", "h", "hit"]) values.push(text(s, adt));
        }
        return values;
      });
      const total = inputs.reduce((x, s) => x * s.length, 1);
      if (total === 0) {
        outcomes.push({ name, cases: 0, stopped: 0, problem: `no value to pass for ${probe.params[inputs.findIndex((s) => s.length === 0)]!.name}` });
        return;
      }
      const plain = probe.params.length <= 2 && probe.params.every((p) => p.type.kind !== "Adt");
      const count = Math.min(plain ? PAIRS : CASES, total);
      const rows = Array.from({ length: count }, (_, i) => {
        // Walk the whole product when it is small, otherwise stride through it.
        let index = total === count ? i : Math.floor((i * total) / count) + (i % 7);
        return inputs.map((s) => {
          const value = s[index % s.length]!;
          index = Math.floor(index / s.length);
          return value;
        });
      });
      const calls = rows.map((row) => {
        // Bend returns a function past the arity of the definition.
        const live = row.map((v) => v.js);
        const args = proofs.map((p) => (p ? "null" : live.shift()!));
        // Bend exports no function that gives an IO program, but one that starts it.
        if (isProgram) return `run(() => K.b2r_start(${[0, ...args].join(", ")}));`;
        return `run(() => K.${entry}(${args.slice(0, arity).join(", ")})${args.slice(arity).map((a) => `(${a})`).join("")});`;
      });
      // A function that calls one from outside runs in steps too, though not in Bend.
      const returned = probe.returnType.kind === "Adt" ? ir.adtByName.get(probe.returnType.name) : undefined;
      const step = returned?.fullName === "IO.OP" && !isStep ? returned : undefined;
      if (isProgram) {
        const [, params = "", result = answerType] = new RegExp(`^def ${entry}\\((.*)\\) *-> *IO\\((.+)\\):`, "m").exec(source!) ?? [];
        const names = parameterNames(params);
        writeOracle(`\ndef b2r_start(${["b2r_n: Nat", ...(params ? [params] : [])].join(", ")}) -> IO.OP<(${result})>:\n` +
          `  ${entry}(${[...names, result, "(b2r_x => Emit{b2r_x})"].join(", ")})\n`);
      } else {
        writeOracle();
      }
      const printJs = !step ? jsPrinter(probe.returnType, ir) : isProgram ? `(p) => drive(p, "${step.shortName}")`
        : `(v) => "Emit(" + ${jsPrinter(step.ctors[0]!.fields[0]!.type, ir)}(v) + ",)"`;
      const script = (kernel: string) => `import K from ${JSON.stringify(kernel)};\n${JS_SHOW}${JS_DRIVE}${jsGiven(ir)}${jsSteps(ir)}const print = ${printJs};
// Bend stops at a Nat above 2^48-1.
function run(call) {
  let line;
  try { line = print(call()); } catch (e) {
    const why = String(e?.message ?? e);
    line = (why.startsWith("bend: ") ? "STOPPED " : "FAILED ") + why;
  }
  console.log(line);
}
${calls.join("\n")}
`;
      writeFileSync(join(dir, id, "oracle.mjs"), script(oracle));
      const read = (answer: string) => asTerm(answer, probe.returnType, ir);
      const host = (mode === "wasm" || mode === "python") && module?.exported.includes(entry) === true;
      if (module && host) {
        mkdirSync(join(dir, id, "wasm"));
        for (const { relPath, content } of module.files) writeFileSync(join(dir, id, relPath), content);
        writeFileSync(join(dir, id, "host.mjs"), script("./wasm/index.js"));
      }
      if (mode === "python") {
        writeFileSync(join(dir, id, "driver.py"), pythonDriver(ir, probe, rows.map((row) => row.map((v) => v.py))));
        let missing: string | undefined;
        try {
          const module = emitPython(ir, publicRows);
          mkdirSync(join(dir, id, dirname(pythonPath)));
          writeFileSync(join(dir, id, pythonPath), module);
        } catch (error) {
          missing = missingFeature(error);
        }
        jobs.push({ item, id, rows, host: false, read, python: { ir, probe, ...(missing !== undefined && { missing }) } });
        return;
      }
      const show = step ? (x: string) => `drive_${step.shortName}(${x})` : returned ? (x: string) => `show_${returned.shortName}(&${x})` : probe.returnType.kind === "F32" ? (x: string) => `show_f32(&${x})` : probe.returnType.kind === "Char" ? (x: string) => `show_char(${x})` : (x: string) => `(${x}).to_string()`;
      const uses = ir.adts.length ? "use kernel::*;\n" : "";
      writeFileSync(join(dir, id, "kernel.rt"), kernel);
      if (wasm) writeFileSync(join(dir, id, "run.mjs"), WASM_RUN);
      if (mode === "gpu" && module) {
        // Without a `!` there is nothing to compare.
        if (!module.kernels.length) return;
        mkdirSync(join(dir, id, "wasm"));
        for (const { relPath, content } of module.files) writeFileSync(join(dir, id, relPath), content);
        writeFileSync(join(dir, id, "gpu.mjs"), GPU_RUN);
      }
      // As WebAssembly it goes below the crate root of the module, where the calls after `!` are.
      const root = module?.files.find((f) => f.relPath === "wasm/lib.rs")?.content;
      writeFileSync(join(dir, id, "main.rs"), (root ? `${root}\nmod printed {\nuse super::kernel;\n` : "#![allow(warnings)]\npub mod kernel;\n") +
        `${uses}${rustPrinters(ir, flat)}\n${rustDrivers(ir)}` + (wasm ? WASM_PRINT : "fn main() { std::thread::Builder::new().stack_size(1 << 30).spawn(answers).unwrap().join().unwrap() }\n") + "fn answers() {\n" +
        rows.map((row) => `    println!("{}", ${show(`kernel::${probe.rustName}(${row.map((v) => v.rust).join(", ")})`)});`).join("\n") + `\n}\n${root ? "}\n" : ""}`);
      // The module's own kernel, which differs from the Rattle one where an Array is flat.
      writeFileSync(join(dir, id, "kernel.rs"), module?.files.find((f) => f.relPath === "wasm/kernel.rs")?.content ?? plainRust(kernel));
      jobs.push({ item, id, rows, host, read });
    };
    for (const [n, item] of probes.entries()) {
      await prepare(n, item).catch((error) => outcomes.push({ name: item.name, cases: 0, stopped: 0, problem: `cannot compare: ${error}` }));
    }
    const limit = given ? 60_000 : undefined;
    // A program that does not end in time gets a second chance with better, slower code.
    const levels = [["-Copt-level=0"], ...(given ? [["-Copt-level=1", "-Coverflow-checks=on"]] : [])];
    const queue = [...jobs];
    const work = (page?: Page) => Promise.all(Array.from({ length: Math.max(2, cpus().length - 2) }, async () => {
      for (let job = queue.shift(); job; job = queue.shift()) {
        const { item, id, rows, host, read, python } = job;
        const { name } = item;
        const cases = rows.length;
        const at = join(dir, id);
        const bend = await run(["bun", "--preload", join(compilerDir, "bend2/main.ts"), "oracle.mjs"], at, limit);
        const part = !item.path && bend.out.includes("an open Array element type");
        if (python) {
          outcomes.push(await comparePython(python, item, rows, read, bend, part, at, limit));
          continue;
        }
        // These can give an array with unequal halves, which is no value in JavaScript.
        const throughHost = host && !part;
        if (!bend.ok && !part) {
          const why = bend.out.split("\n").find((l) => l.startsWith("error:")) ?? "timeout";
          outcomes.push({ name, cases: 0, stopped: 0, problem: `Bend cannot run it: ${why}` });
          continue;
        }
        let built = { ok: false, out: "" };
        let ran = built;
        if (wasm) {
          const { built: compiled, ...result } = await runWasm(at, throughHost);
          [built, ran] = [{ ...result, ok: compiled }, result];
        } else for (const level of levels) {
          built = await run(["rustc", "--edition=2021", ...level, "main.rs", "-o", "run"], at, limit);
          if (built.ok) ran = await run(["./run"], at, limit);
          if (ran.ok) break;
        }
        if (!built.ok) {
          outcomes.push({ name, cases, stopped: 0, problem: `rustc: ${built.out.split("\n").filter((l) => /^error/.test(l)).slice(0, 2).join(" | ")}` });
          continue;
        }
        const actual = ran.out.split("\n").slice(0, -1);
        if (part) {
          const problem = !ran.ok ? `run: ${ran.out.slice(0, 200)}` : actual.length !== cases ? `${actual.length} answers for ${cases} inputs`
            : await confirm(item, rows, actual.map(read), at);
          outcomes.push({ name, cases, stopped: 0, checker: true, ...(problem && { problem }) });
          continue;
        }
        const wanted = bend.out.split("\n").slice(0, -1);
        const stops = wanted.filter((line) => line.startsWith("STOPPED"));
        const stopped = stops.length;
        const bad = wanted.findIndex((line, i) => !line.startsWith("STOPPED") && line !== actual[i]);
        let gpu: Pick<Outcome, "ran" | "approximate" | "problem"> = {};
        if (page && ran.ok) {
          const { alone, exact, approximate } = await runGpu(page, id);
          gpu = { ran: exact.ran, approximate: { ran: approximate.ran, same: approximate.out === alone },
            ...(alone !== ran.out ? { problem: "WebAssembly gives another answer in Chrome" } : exact.out !== alone && { problem: `with a GPU: ${exact.out.slice(0, 200)}, without: ${alone.slice(0, 200)}` }) };
        }
        const agreed: Outcome = { ...gpu, name, cases: cases - stopped, stopped, ...(throughHost && { host: true as const }), ...(stopped > 0 && { why: stops[0]!.slice("STOPPED ".length) }) };
        outcomes.push(agreed.cases === 0 ? { ...agreed, problem: `Bend stopped on every input: ${wanted[0]!.slice(0, 160)}` }
          : !ran.ok ? { ...agreed, problem: `run: ${ran.out.slice(0, 200)}` }
          : wanted.length !== cases || actual.length !== cases ? { ...agreed, problem: `${wanted.length} and ${actual.length} answers for ${cases} inputs` }
          : gpu.problem ? agreed
          : bad >= 0 ? { ...agreed, problem: `case ${bad}: Bend ${wanted[bad]!.slice(0, 120)}, translated ${String(actual[bad]).slice(0, 120)}` }
          : agreed);
      }
    }));
    await (mode === "gpu" ? withBrowser(work, dir) : work());
    return outcomes.sort((a, b) => a.name.localeCompare(b.name));
  } finally {
    if (process.env.KEEP) console.log(`Artifacts: ${dir}`);
    else rmSync(dir, { recursive: true, force: true });
  }
}

if (import.meta.main) {
  const names = process.argv.slice(2);
  const mode = names[0] === "--wasm" ? "wasm" : names[0] === "--gpu" ? "gpu" : names[0] === "--python" ? "python" : "native";
  const version = mode === "python" ? pythonVersion() : "";
  const outcomes = await differential(mode === "native" ? names : names.slice(1), undefined, mode);
  const bad = outcomes.filter((o) => o.problem);
  for (const { name, stopped, why } of outcomes) if (why) console.log(`STOPPED ${name}: ${stopped} inputs, ${why}`);
  if (mode === "python") {
    const { lines, passed } = summary(outcomes, names.slice(1), version);
    console.log(lines.join("\n"));
    if (!passed) process.exitCode = 1;
  } else {
    for (const { name, problem } of bad) console.log(`DIFFERENT ${name}: ${problem}`);
    console.log(`DIFFERENTIAL probes=${outcomes.length} answers=${outcomes.reduce((n, o) => n + o.cases, 0)} stopped=${outcomes.reduce((n, o) => n + o.stopped, 0)} different=${bad.length}${mode === "wasm" ? ` through_javascript=${outcomes.filter((o) => o.host).length}` : mode === "gpu" ? ` on_the_gpu=${outcomes.filter((o) => o.ran?.some((r) => r.where === "gpu")).length}` : ""}`);
    if (bad.length > 0) process.exitCode = 1;
  }
}
