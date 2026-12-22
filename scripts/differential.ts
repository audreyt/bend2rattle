#!/usr/bin/env bun
// Run every probe that structural mode accepts, in Bend's own runtime and in
// the translated Rust, on the same generated inputs. Compare every answer.
//
//   bun scripts/differential.ts [NAME...]   test all probes, or only these
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { cpus, tmpdir } from "node:os";
import { join } from "node:path";
import { emitRattleCrate } from "../src/emit_rattle.ts";
import { extractIrModule, type IrAdt, type IrModule, type IrProgram, type IrType } from "../src/ir.ts";
import { loadVerifiedBendBundle, type LTerm } from "../src/loader.ts";
import { childField } from "../src/recursive.ts";
import { telescope, unapply } from "../src/structural.ts";
import { allProbes, compilerDir, lock, programProbes } from "./coverage-probes.ts";
import { plainRust } from "./plain-rust.ts";

const CASES = 48;
/** An IO program is stopped after this many requests. */
const STEPS = 12;

// These take a depth: their work doubles, or quadruples, with every step.
const DEPTH = new Set(["Array.new", "array of 2^d slots", "Image.free", "Nat.pow"]);

/** One value, written for both runtimes. */
interface Value {
  readonly js: string;
  readonly rust: string;
}

const text = (s: string, ir: IrModule): Value => {
  const adt = ir.adtByName.get("Text")!;
  const [nil, cons] = adt.ctors.map((c) => `Text::${c.shortName}`);
  const rust = [...s].reduceRight((t, c) => `${cons}(${c.codePointAt(0)}u32, Box::new(${t}))`, nil!);
  return { js: JSON.stringify(s), rust };
};

// As bits: both zeros, 1, 1.5, -2.5, 0.1, 2, -1, 3e9, 2^32, 1e10, the least and
// greatest finite numbers, both infinities and the NaN.
const F32_SAMPLES = [0, 0x80000000, 0x3f800000, 0x3fc00000, 0xc0200000, 0x3dcccccd, 0x40000000, 0xbf800000, 0x4f32d05e, 0x4f800000,
  0x501502f9, 1, 0x7f7fffff, 0x7f800000, 0xff800000, 0x7fc00000];

/** The n of a Word(n) in this type, if it is a literal. */
function wordWidth(term: unknown): number | undefined {
  if (typeof term !== "object" || term === null) return;
  const { $, f, x } = term as { $?: string; f?: { $: string; k?: string }; x?: LTerm };
  if ($ === "App" && f?.$ === "Ref" && f.k === "Word") {
    let n = 0;
    let cur = x;
    for (; cur?.$ === "Ctr" && cur.k === "Succ"; cur = cur.x[0]) n++;
    return n;
  }
  for (const child of Object.values(term)) {
    const found = wordWidth(child);
    if (found !== undefined) return found;
  }
}

// Small values first, then the edges of each representation.
function samples(type: IrType, ir: IrModule, depth: number, naturals: readonly number[], width = 3): Value[] {
  switch (type.kind) {
    case "Bool": return ["false", "true"].map((b) => ({ js: b, rust: b }));
    case "Nat": return naturals.map((n) => ({ js: `${n}n`, rust: `${n}u64` }));
    case "U32": return [0, 1, 2, 7, 31, 48, 65, 0x7fffffff, 0x80000000, 0xffffffff].map((n) => ({ js: `${n}`, rust: `${n}u32` }));
    case "F32": return F32_SAMPLES.map((bits) => ({ js: `f32(${bits})`, rust: `f32::from_bits(${bits}u32)` }));
    case "Char": return ["a", "Z", "0", "9", " ", "\n", "é", "水", "🦀"].map((c) => ({ js: JSON.stringify(c), rust: `${c.codePointAt(0)}u32` }));
    case "Adt": {
      const adt = ir.adtByName.get(type.name)!;
      if (adt.handle) return [1, 2, 3].map((id) => ({ js: adt.given ? `given("${adt.shortName}", ${id})` : `${id}`, rust: adt.kind === "enum" ? `${adt.shortName}::${adt.ctors[0]!.shortName}(${id}u64)` : `${adt.shortName} { id: ${id}u64 }` }));
      // The value of another argument decides which of these Bend can take.
      if (adt.union || adt.empty) return [];
      if (adt.fullName === "String") return ["", "a", "ab", "ba", "0", "12", " a b ", "水🦀", "aaa"].map((s) => text(s, ir));
      if (adt.fullName === "Word") {
        // The type fixes the length, and the target only answers for that one.
        const patterns = [() => false, () => true, (i: number) => i === 0, (i: number) => i === width - 1, (i: number) => i % 2 === 0, (i: number) => i % 3 === 1];
        return patterns.map((bit) => Array.from({ length: width }, (_, i) => bit(i)).reduceRight<Value>((t, b) => ({
          js: `{$: "WCon", head: ${b}, tail: ${t.js}}`, rust: `Word::WCon(${b}, Box::new(${t.rust}))`,
        }), { js: '{$: "WNil"}', rust: "Word::WNil" }));
      }
      if (adt.fullName === "Array") {
        const items = samples(adt.ctors[0]!.fields[0]!.type, ir, depth - 1, naturals, width);
        const [leaf, node] = adt.ctors.map((c) => `${adt.shortName}::${c.shortName}`);
        const build = (xs: readonly Value[]): string => xs.length === 1 ? `${leaf}(${xs[0]!.rust})`
          : `${node}(Box::new(${build(xs.slice(0, xs.length / 2))}), Box::new(${build(xs.slice(xs.length / 2))}))`;
        return [1, 2, 4, 8].map((size) => {
          const xs = Array.from({ length: size }, (_, i) => items[(i * 3 + size) % items.length]!);
          return { js: `[${xs.map((x) => x.js).join(", ")}]`, rust: build(xs) };
        });
      }
      return adt.ctors.flatMap((ctor) => {
        if (depth <= 0 && ctor.fields.some((f) => childField(adt, f, ir.trees))) return [];
        const fields = ctor.fields.map((f) => samples(f.type, ir, depth - 1, naturals, width));
        if (fields.some((f) => f.length === 0)) return [];
        const count = Math.min(6, Math.max(1, ...fields.map((f) => f.length)));
        return Array.from({ length: count }, (_, i) => {
          const args = fields.map((f, j) => f[(i * (j + 1) + j) % f.length]!);
          const js = `{${[`$: ${JSON.stringify(ctor.fullName)}`, ...args.map((a, j) => `${ctor.fields[j]!.name}: ${a.js}`)].join(", ")}}`;
          const boxed = args.map((a, j) => (childField(adt, ctor.fields[j]!, ir.trees) ? `Box::new(${a.rust})` : a.rust));
          const rust = adt.kind === "struct" ? `${adt.shortName} { ${boxed.map((a, j) => `${ctor.fields[j]!.rustName}: ${a}`).join(", ")} }`
            : boxed.length ? `${adt.shortName}::${ctor.shortName}(${boxed.join(", ")})` : `${adt.shortName}::${ctor.shortName}`;
          return { js, rust };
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

// Both printers write constructors as Name(field, ...), scalars as numbers.
function rustPrinters(ir: IrModule): string {
  const call = (t: IrType, x: string): string =>
    t.kind === "Adt" ? `show_${t.name.toLowerCase()}(${x})` : t.kind === "F32" ? `show_f32(${x})` : t.kind === "Bool" ? `(${x}).to_string()` : `(${x}).to_string()`;
  const f32 = "fn show_f32(x: &f32) -> String { if x.is_nan() { \"nan\".to_string() } else { x.to_bits().to_string() } }";
  return [f32, ...ir.adts.map((adt) => {
    if (adt.given?.program && adt.kind === "enum") {
      const own = adt.ctors[0]!.shortName;
      const start = ir.defByName.get(`start.${adt.shortName}`)!.rustName;
      return `fn show_${adt.shortName.toLowerCase()}(x: &${adt.shortName}) -> String {
    match x { ${adt.shortName}::${own}(id) => ["${own}(".to_string(), id.to_string(), ",)".to_string()].concat(),
        other => ["{".to_string(), drive_${stepOf(adt).toLowerCase()}(kernel::${start}(other.clone())), "}".to_string()].concat() }
}`;
    }
    if (adt.empty) return `fn show_${adt.shortName.toLowerCase()}(x: &${adt.shortName}) -> String { match x.never {} }`;
    const arms = adt.ctors.map((c) => {
      // Bend has the bare value.
      if (adt.union) return `        ${adt.shortName}::${c.shortName}(f0) => ${call(c.fields[0]!.type, "f0")},`;
      const names = c.fields.map((_, i) => `f${i}`);
      const pattern = adt.kind === "struct" ? `${adt.shortName} { ${c.fields.map((f, i) => `${f.rustName}: f${i}`).join(", ")} }`
        : names.length ? `${adt.shortName}::${c.shortName}(${names.join(", ")})` : `${adt.shortName}::${c.shortName}`;
      return `        ${pattern} => ["${c.fullName}(".to_string()${c.fields.map((f, i) => `, ${call(f.type, names[i]!)}, ",".to_string()`).join("")}, ")".to_string()].concat(),`;
    });
    return `fn show_${adt.shortName.toLowerCase()}(x: &${adt.shortName}) -> String {\n    match x {\n${arms.join("\n")}\n    }\n}`;
  })].join("\n");
}

function jsPrinter(type: IrType, ir: IrModule): string {
  const table = Object.fromEntries(ir.adts.map((adt) => [adt.shortName, {
    text: adt.fullName === "String",
    array: adt.fullName === "Array",
    handle: adt.handle === true,
    step: adt.given?.program ? stepOf(adt) : "",
    union: adt.union ? adt.ctors.map((c) => c.fields[0]!.type).map((t) => [t.kind, t.kind === "Adt" ? t.name : ""]) : null,
    ctors: Object.fromEntries(adt.ctors.map((c) => [c.fullName, c.fields.map((f) => [f.name, f.type.kind, f.type.kind === "Adt" ? f.type.name : ""])])),
  }]));
  return `((v) => show(${JSON.stringify(table)}, ${JSON.stringify([type.kind, type.kind === "Adt" ? type.name : ""])}, v))`;
}

const JS_SHOW = `
const f32 = (bits) => new Float32Array(new Uint32Array([bits]).buffer)[0];
function fits(table, [kind, name], v) {
  if (kind === "Char") return typeof v === "string" && [...v].length === 1;
  if (kind !== "Adt") return typeof v === { Bool: "boolean", Nat: "bigint", U32: "number", F32: "number" }[kind];
  const adt = table[name];
  if (adt.union) return adt.union.some((t) => fits(table, t, v));
  return adt.text ? typeof v === "string" : adt.array ? Array.isArray(v) : v !== null && typeof v === "object" && v.$ in adt.ctors;
}
function show(table, [kind, name], v) {
  if (kind === "Char") return String(v.codePointAt(0));
  if (kind === "F32") return v !== v ? "nan" : String(new Uint32Array(new Float32Array([v]).buffer)[0]);
  if (kind !== "Adt") return String(v);
  const adt = table[name];
  if (adt.union) {
    const types = adt.union.filter((t) => fits(table, t, v));
    if (types.length !== 1) throw new TypeError(types.length + " types of " + name + " fit the value");
    return show(table, types[0], v);
  }
  if (adt.text) return [...v].map((c) => "SCon(" + c.codePointAt(0) + ",").join("") + "SNil()" + ",)".repeat([...v].length);
  // A program that the kernel made for the host: run it to see what it does.
  if (adt.step && v.id === undefined) return "{" + drive(v, adt.step) + "}";
  if (adt.handle) return Object.keys(adt.ctors)[0] + "(" + (typeof v === "function" ? v.id : v) + ",)";
  if (adt.array && Array.isArray(v)) {
    const half = v.length / 2;
    return v.length === 1 ? show(table, [kind, name], { $: "ALeaf", [adt.ctors.ALeaf[0][0]]: v[0] })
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
  const seen = [];
  let op = program((value) => ({ $: "Emit", value }));
  for (let step = 0; ; step++) {
    while (op !== null && typeof op === "object" && op.$ === "$JMP") op = op.f(...op.x);
    if (op.$ === "Emit") return [...seen, "Emit(" + print(op.value) + ",)"].join(" ; ");
    if (op.$ === "Halt") return [...seen, "Halt(" + op.code + "," + JSON.stringify([...op.message].map((c) => c.codePointAt(0))) + ",)"].join(" ; ");
    if (op.$ !== "$FFI") throw new TypeError("unknown step " + op.$);
    if (step === ${STEPS}) return [...seen, "more"].join(" ; ");
    const request = requests[op.run.name];
    if (!request) throw new TypeError("unknown action " + op.run.name);
    if (op.args.length !== request.args.length) throw new TypeError("wrong number of arguments for " + request.action);
    seen.push(request.action + "(" + op.args.map((a, n) => request.args[n](a) + ",").join("") + ")");
    op = op.kont(request.answers[step % request.answers.length]);
  }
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
    if (io) return (k) => ({ $: "$FFI", run: { name }, args: [self, ...xs], kont: k });
    const all = answers(xs[0]);
    return all[pick(xs.map((x, n) => params.filter(Boolean)[n](x) + ",").join(""), all.length)];
  };
  const self = params.length === 0 ? call() : collect(params.length, call);
  self.id = id;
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
    return [`${shortName}: {io: ${given.io}, params: [${printers.join(", ")}], answers: (first) => ${
      choices ? `first ? ${js(choices[0]!)} : ${js(choices[1]!)}` : js(answersFor(given.answer, ir))}}`];
  });
  return `const GIVEN = {${types.join(", ")}};\n${JS_GIVEN}`;
}

/** The step type of a program that is held as a value. */
const stepOf = (adt: IrAdt) => `Step${adt.given!.answerName}`;
const stepTypes = (ir: IrModule) => ir.adts.filter((a) => a.fullName === "IO.OP");

function jsSteps(ir: IrModule): string {
  const types = stepTypes(ir).map((step) => {
    const requests = (ir.programs?.find((p) => p.step === step.shortName)?.requests ?? []).map((r) => {
      const args = step.ctors.find((c) => c.shortName === r.ctor)!.fields.slice(0, -1).map((f) => jsPrinter(f.type, ir));
      const name = ir.adtByName.get(r.action)?.given ? r.action : r.action.toLowerCase().replaceAll(".", "_");
      return `${name}: {action: "${r.action}", args: [${args.join(", ")}], answers: [${answersFor(r.answer, ir).map((v) => v.js).join(", ")}]}`;
    });
    return `${step.shortName}: {requests: {${requests.join(", ")}}, print: ${jsPrinter(step.ctors[0]!.fields[0]!.type, ir)}}`;
  });
  return `const STEPS = {${types.join(", ")}};\n`;
}

/** The same script for the translation. */
function rustDrivers(ir: IrModule): string {
  const helpers = `fn pick(text: &str, n: u64) -> u64 { let mut s = 0u64; for c in text.chars() { s = (s * 31 + c as u64) % 65521; } s % n }
fn text(t: &Text) -> String {
    let (mut codes, mut rest) = (Vec::new(), t);
    while let Text::SCon(c, tail) = rest { codes.push(c.to_string()); rest = tail; }
    ["[".to_string(), codes.join(","), "]".to_string()].concat()
}
`;
  const types = stepTypes(ir);
  return types.length === 0 ? "" : helpers + types.map((step) => rustDriver(ir, step, ir.programs?.find((p) => p.step === step.shortName))).join("");
}

function rustDriver(ir: IrModule, step: IrAdt, program: IrProgram | undefined): string {
  const show = (t: IrType, x: string) => t.kind === "Adt" ? `show_${t.name.toLowerCase()}(${x})` : t.kind === "F32" ? `show_f32(${x})` : `(${x}).to_string()`;
  const arms = (program?.requests ?? []).map((r) => {
    const fields = step.ctors.find((c) => c.shortName === r.ctor)!.fields.slice(0, -1);
    const answers = answersFor(r.answer, ir).map((v) => v.rust);
    const resume = ir.defByName.get(r.resume)!.rustName;
    const given = ir.adtByName.get(r.action)?.given;
    const choices = given && givenChoices(given, ir)?.map((c) => c.map((v) => v.rust));
    if (given?.io === false) {
      const choose = (from: readonly string[]) => `match pick(&asked, ${from.length}) { ${from.map((a, n) => `${n === from.length - 1 ? "_" : n} => ${a}`).join(", ")} }`;
      // An ordinary function: Bend calls it without telling anybody.
      const text = fields.slice(1).map((f, n) => `${show(f.type, `&a${n + 1}`)}, ",".to_string()`).join(", ");
      return `            ${step.shortName}::${r.ctor}(${[...fields.map((_, n) => `a${n}`), "next"].join(", ")}) => {
                let asked = [${text}].concat();
                let answer = ${choices ? `if a1 { ${choose(choices[0]!)} } else { ${choose(choices[1]!)} }` : choose(answers)};
                step = kernel::${resume}(next, answer);
                continue;
            }`;
    }
    return `            ${step.shortName}::${r.ctor}(${[...fields.map((_, n) => `a${n}`), "next"].join(", ")}) => {
                if count == ${STEPS} { seen.push("more".to_string()); return seen.join(" ; "); }
                seen.push(["${r.action}(".to_string()${fields.map((f, n) => `, ${show(f.type, `&a${n}`)}, ",".to_string()`).join("")}, ")".to_string()].concat());
                let answer = match count % ${answers.length} { ${answers.map((a, n) => `${n === answers.length - 1 ? "_" : n} => ${a}`).join(", ")} };
                kernel::${resume}(next, answer)
            }`;
  });
  const [emit, halt] = step.ctors;
  return `fn drive_${step.shortName.toLowerCase()}(mut step: ${step.shortName}) -> String {
    let (mut seen, mut count) = (Vec::<String>::new(), 0);
    loop {
        step = match step {
            ${step.shortName}::${emit!.shortName}(value) => { seen.push(["Emit(".to_string(), ${show(emit!.fields[0]!.type, "&value")}, ",)".to_string()].concat()); return seen.join(" ; "); }
            ${step.shortName}::${halt!.shortName}(code, message) => { seen.push(["Halt(".to_string(), code.to_string(), ",".to_string(), text(&message), ",)".to_string()].concat()); return seen.join(" ; "); }
${arms.join("\n")}
        };
        count += 1;
    }
}
`;
}

export interface Outcome {
  readonly name: string;
  readonly cases: number;
  /** Inputs on which Bend itself stopped, so that there was no answer. */
  readonly stopped: number;
  readonly problem?: string;
}

async function run(cmd: string[], cwd: string): Promise<{ readonly ok: boolean; readonly out: string }> {
  const p = Bun.spawn(cmd, { cwd, stdout: "pipe", stderr: "pipe", timeout: 20_000 });
  const [out, err] = await Promise.all([new Response(p.stdout).text(), new Response(p.stderr).text()]);
  return (await p.exited) === 0 ? { ok: true, out } : { ok: false, out: err };
}

export async function differential(only: readonly string[] = []): Promise<Outcome[]> {
  const probes = [...await allProbes(), ...programProbes].filter((p) => p.source !== null && (only.length === 0 || only.includes(p.name)));
  const dir = mkdtempSync(join(tmpdir(), "b2r-differential-"));
  try {
    const jobs: { name: string; id: string; cases: number }[] = [];
    const outcomes: Outcome[] = [];
    for (const [n, { name, source }] of probes.entries()) {
      const id = `p${n}`;
      mkdirSync(join(dir, id));
      const kernelPath = join(dir, id, "probe.bend");
      writeFileSync(kernelPath, `import Base\n\n${source}\n`);
      let ir: IrModule;
      let kernel: string;
      let arity = 0;
      let proofs: boolean[] = [];
      let widths: (number | undefined)[] = [];
      let isProgram = false;
      let isStep = false;
      try {
        const bundle = await loadVerifiedBendBundle({ compilerLockPath: lock, kernelPath, allowUnsafe: true });
        ir = extractIrModule(bundle, { structural: true });
        const source = bundle.book.tlds.probe;
        if (source?.$ !== "Def") throw new TypeError("probe is not a definition");
        arity = source.n;
        const { binders, result } = telescope(bundle.bend.term_lower(source.T, 0));
        const { head } = unapply(result);
        isProgram = head.$ === "Ref" && head.k === "IO";
        isStep = result.$ === "ADT" && result.k === "IO.OP";
        // Bend passes no argument for an erased parameter, and a filler for a proof.
        const live = binders.filter((b) => b.q.$ !== "None");
        arity -= binders.slice(0, arity).filter((b) => b.q.$ === "None").length;
        proofs = live.map((b) => b.A.$ === "Eql");
        widths = live.filter((_, i) => !proofs[i]).map((b) => wordWidth(b.A));
        kernel = emitRattleCrate(bundle, ir, { crateName: "probe" }).files.find((f) => f.relPath === "src/kernel.rt")!.content;
      } catch (error) {
        // coverage.ts reports what the inventory refuses. The longer programs must all pass.
        if (programProbes.some((p) => p.name === name)) {
          outcomes.push({ name, cases: 0, stopped: 0, problem: `refused: ${error instanceof Error ? error.message : String(error)}` });
        }
        continue;
      }
      const probe = ir.defByName.get("probe")!;
      const naturals = DEPTH.has(name) ? [0, 1, 2, 3, 4] : [0, 1, 2, 3, 5, 31, 32, 40];
      const inputs = probe.params.map((p, n) => samples(p.type, ir, 3, naturals, widths[n]));
      const total = inputs.reduce((x, s) => x * s.length, 1);
      if (total === 0) {
        outcomes.push({ name, cases: 0, stopped: 0, problem: `no value to pass for ${probe.params[inputs.findIndex((s) => s.length === 0)]!.name}` });
        continue;
      }
      const count = Math.min(CASES, total);
      const rows = Array.from({ length: count }, (_, i) => {
        // Walk the whole product when it is small, otherwise stride through it.
        let index = total <= CASES ? i : Math.floor((i * total) / count) + (i % 7);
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
        // Bend exports no IO program without a parameter, so go through one.
        if (isProgram && args.length === 0) return "run(() => K.b2r_start(0n));";
        return `run(() => K.probe(${args.slice(0, arity).join(", ")})${args.slice(arity).map((a) => `(${a})`).join("")});`;
      });
      // A function that calls one from outside runs in steps too, though not in Bend.
      const returned = probe.returnType.kind === "Adt" ? ir.adtByName.get(probe.returnType.name) : undefined;
      const step = returned?.fullName === "IO.OP" && !isStep ? returned : undefined;
      if (isProgram && inputs.length === 0) {
        const result = /^def probe\(\) -> (.+):$/m.exec(source!)![1]!;
        writeFileSync(join(dir, id, "oracle.bend"), `import Base\n\n${source}\n\ndef b2r_start(n: Nat) -> ${result}:\n  probe()\n`);
      } else {
        writeFileSync(join(dir, id, "oracle.bend"), `import Base\n\n${source}\n`);
      }
      const printJs = !step ? jsPrinter(probe.returnType, ir) : isProgram ? `(p) => drive(p, "${step.shortName}")`
        : `(v) => "Emit(" + ${jsPrinter(step.ctors[0]!.fields[0]!.type, ir)}(v) + ",)"`;
      writeFileSync(join(dir, id, "oracle.mjs"), `import K from "./oracle.bend";\n${JS_SHOW}${JS_DRIVE}${jsGiven(ir)}${jsSteps(ir)}const print = ${printJs};
// Bend stops at a Nat above 2^48-1 and at a code point that is not a character.
function run(call) {
  let line;
  try { line = print(call()); } catch (e) { line = "STOPPED " + e?.message; }
  console.log(line);
}
${calls.join("\n")}
`);
      const show = step ? (x: string) => `drive_${step.shortName.toLowerCase()}(${x})` : probe.returnType.kind === "Adt" ? (x: string) => `show_${(probe.returnType as { name: string }).name.toLowerCase()}(&${x})` : probe.returnType.kind === "F32" ? (x: string) => `show_f32(&${x})` : (x: string) => `(${x}).to_string()`;
      const uses = ir.adts.length ? "use kernel::*;\n" : "";
      writeFileSync(join(dir, id, "kernel.rt"), kernel);
      writeFileSync(join(dir, id, "main.rs"), `#![allow(warnings)]\npub mod kernel;\n${uses}${rustPrinters(ir)}\n${rustDrivers(ir)}fn main() {\n` +
        rows.map((row) => `    println!("{}", ${show(`kernel::probe(${row.map((v) => v.rust).join(", ")})`)});`).join("\n") + "\n}\n");
      writeFileSync(join(dir, id, "kernel.rs"), plainRust(kernel));
      jobs.push({ name, id, cases: rows.length });
    }
    const queue = [...jobs];
    await Promise.all(Array.from({ length: Math.max(2, cpus().length - 2) }, async () => {
      for (let job = queue.shift(); job; job = queue.shift()) {
        const { name, id, cases } = job;
        const at = join(dir, id);
        const bend = await run(["bun", "--preload", join(compilerDir, "bend2/main.ts"), "oracle.mjs"], at);
        if (!bend.ok) {
          const why = bend.out.split("\n").find((l) => l.startsWith("error:")) ?? "timeout";
          outcomes.push({ name, cases: 0, stopped: 0, problem: `Bend cannot run it: ${why}` });
          continue;
        }
        const built = await run(["rustc", "--edition=2021", "-Copt-level=0", "main.rs", "-o", "run"], at);
        if (!built.ok) {
          outcomes.push({ name, cases, stopped: 0, problem: `rustc: ${built.out.split("\n").filter((l) => /^error/.test(l)).slice(0, 2).join(" | ")}` });
          continue;
        }
        const ran = await run(["./run"], at);
        const actual = ran.out.split("\n").slice(0, -1);
        const wanted = bend.out.split("\n").slice(0, -1);
        const stopped = wanted.filter((line) => line.startsWith("STOPPED")).length;
        const bad = wanted.findIndex((line, i) => !line.startsWith("STOPPED") && line !== actual[i]);
        const agreed = { name, cases: cases - stopped, stopped };
        outcomes.push(!ran.ok ? { ...agreed, problem: `run: ${ran.out.slice(0, 200)}` }
          : wanted.length !== cases || actual.length !== cases ? { ...agreed, problem: `${wanted.length} and ${actual.length} answers for ${cases} inputs` }
          : bad >= 0 ? { ...agreed, problem: `case ${bad}: Bend ${wanted[bad]!.slice(0, 120)}, translated ${String(actual[bad]).slice(0, 120)}` }
          : agreed.cases === 0 ? { ...agreed, problem: `Bend stopped on every input: ${wanted[0]!.slice(0, 160)}` }
          : agreed);
      }
    }));
    return outcomes.sort((a, b) => a.name.localeCompare(b.name));
  } finally {
    if (process.env.KEEP) console.log(`Artifacts: ${dir}`);
    else rmSync(dir, { recursive: true, force: true });
  }
}

if (import.meta.main) {
  const outcomes = await differential(process.argv.slice(2));
  const bad = outcomes.filter((o) => o.problem);
  for (const { name, problem } of bad) console.log(`DIFFERENT ${name}: ${problem}`);
  console.log(`DIFFERENTIAL probes=${outcomes.length} answers=${outcomes.reduce((n, o) => n + o.cases, 0)} stopped=${outcomes.reduce((n, o) => n + o.stopped, 0)} different=${bad.length}`);
  if (bad.length > 0) process.exitCode = 1;
}
