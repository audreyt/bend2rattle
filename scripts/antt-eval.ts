#!/usr/bin/env bun
// Evaluate specs/Lib.antt directly in AnTT and compare closed answers against
// Bend's own runtime across the examples, all 778 small libraries, and mutated
// specifications.
//
//   bun scripts/antt-eval.ts [--setup] [--if-available] [--examples-only] [--limit N] [--max-cases N]
import { cpSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { cpus, tmpdir } from "node:os";
import { basename, dirname, join } from "node:path";
import { emitRattleCrate } from "../src/emit_rattle.ts";
import { extractIrModule, qualifyPrefix, type IrAdt, type IrDef, type IrModule, type IrType } from "../src/ir.ts";
import { loadVerifiedBendBundle, type BendDef, type LoadedBendBundle } from "../src/loader.ts";
import { StructuralNames } from "../src/names.ts";
import { childField } from "../src/recursive.ts";
import { StructuralTypes, telescope, unapply } from "../src/structural.ts";
import {
  ANTT_LOCK_PATH,
  elementaryUnfolds,
  resolveAnTT,
  runAnTTBatch,
  setupAnTT,
  setupAnTTDeps,
  type BatchModule,
  type ResolvedAnTT,
} from "./antt-lock.ts";

const BATCH_SIZE = 40;
const MAX_STEPS = 12;
const CYCLIC_OBS_FUEL = 8;

const DEPTH_PROBES = new Set([
  "Array.new",
  "array of 2^d slots",
  "Image.free",
  "Nat.pow",
  "parallel let of recursive calls",
  "double a closure",
  "double a callback",
]);

// Same 17 IEEE-754 f32 bit patterns as scripts/differential.ts (including 1e20).
const F32_SAMPLES = [
  0, 0x80000000, 0x3f800000, 0x3fc00000, 0xc0200000, 0x3dcccccd, 0x40000000, 0xbf800000,
  0x4f32d05e, 0x4f800000, 0x501502f9, 0x60ad78ec, 1, 0x7f7fffff, 0x7f800000, 0xff800000, 0x7fc00000,
];

const tag = (name: string) => name.slice(name.indexOf(":") + 1);
const isProof = (adt: IrAdt) => adt.ctors[0]?.fullName === "EqProof.Shown";
const escapeRe = (s: string) => s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
const f32AnTT = (bits: number) => `(b2r_float.canonicalize (b2r_bits.of_bits b2r_float.binary32 ${bits}))`;

interface SampleVal {
  readonly js: string;
  readonly antt: string;
}

type OracleVal =
  | { t: "bool"; v: boolean }
  | { t: "nat"; v: number }
  | { t: "f32"; bits: number | "nan" }
  | { t: "adt"; ctor: string; args: OracleVal[] }
  | { t: "trace"; events: OracleEvent[] }
  | { t: "closure"; rows: OracleVal[] };

type OracleEvent =
  | { kind: "emit"; val: OracleVal }
  | { kind: "halt"; code: number; msg: number[] }
  | { kind: "exit"; code: number }
  | { kind: "more" }
  | { kind: "req"; ctor: string; args: OracleVal[] };

interface CaseOutcome {
  readonly inputs: readonly SampleVal[];
  readonly replyOffset: number;
  readonly ok: boolean;
  readonly stopped: boolean;
  readonly why?: string;
  readonly value?: OracleVal;
}

interface FunctionOracleResult {
  readonly bendName: string;
  readonly anttName: string;
  readonly returnType: IrType;
  readonly ir: IrModule;
  readonly isProgram: boolean;
  readonly isStep: boolean;
  readonly stepAdt?: IrAdt;
  readonly closureObs?: {
    readonly apply: IrDef;
    readonly rows: SampleVal[][];
    readonly stepAdt?: IrAdt;
  };
  readonly storedProgramStart?: {
    readonly startDef: IrDef;
    readonly stepAdt: IrAdt;
  };
  readonly cases: CaseOutcome[];
  readonly excluded?: string;
}

function makeTempDir(prefix: string): string {
  const base = process.env.TMPDIR || tmpdir();
  mkdirSync(base, { recursive: true });
  return mkdtempSync(join(base, prefix));
}

function removeAll(dir: string): void {
  rmSync(dir, { recursive: true, force: true });
}

async function runPool<T, R>(
  items: readonly T[],
  concurrency: number,
  fn: (item: T, idx: number) => Promise<R>,
): Promise<R[]> {
  const out = new Array<R>(items.length);
  let next = 0;
  await Promise.all(
    Array.from({ length: Math.min(Math.max(1, concurrency), items.length) }, async () => {
      while (true) {
        const idx = next++;
        if (idx >= items.length) return;
        out[idx] = await fn(items[idx]!, idx);
      }
    }),
  );
  return out;
}

function textSample(s: string, adt: IrAdt): SampleVal {
  const [nil, cons] = adt.ctors.map((c) => `S.${c.shortName}`);
  const antt = [...s].reduceRight((t, c) => `(${cons} ${c.codePointAt(0)} ${t})`, nil!);
  return { js: JSON.stringify(s), antt };
}

function wordWidth(term: unknown): number | undefined {
  if (typeof term !== "object" || term === null) return;
  const { $, f, x } = term as { $?: string; f?: { $: string; k?: string }; x?: { $?: string; k?: string; x?: unknown[] } };
  if ($ === "App" && f?.$ === "Ref" && f.k === "Word") {
    let n = 0;
    let cur = x;
    for (; cur?.$ === "Ctr" && cur.k === "Succ"; cur = cur.x?.[0] as typeof cur) n++;
    return cur?.$ === "Ctr" && cur.k === "Zero" ? n : undefined;
  }
  for (const child of Object.values(term)) {
    const found = wordWidth(child);
    if (found !== undefined) return found;
  }
}

function samplesFor(
  type: IrType,
  ir: IrModule,
  depth: number,
  naturals: readonly number[],
  width = 3,
): SampleVal[] {
  switch (type.kind) {
    case "Bool":
      return [
        { js: "false", antt: "false" },
        { js: "true", antt: "true" },
      ];
    case "Nat":
      return naturals.map((n) => ({ js: `${n}`, antt: `${n}` }));
    case "U32":
      return [0, 1, 2, 7, 31, 48, 65, 0x7fffffff, 0x80000000, 0xffffffff].map((n) => ({
        js: `${n}`,
        antt: `${n}`,
      }));
    case "F32":
      return F32_SAMPLES.map((bits) => ({ js: `f32(${bits})`, antt: f32AnTT(bits) }));
    case "Char":
      return ["a", "Z", "0", "9", " ", "\n", "é", "水", "🦀"].map((c) => ({
        js: JSON.stringify(c),
        antt: `${c.codePointAt(0)}`,
      }));
    case "Adt": {
      const adt = ir.adtByName.get(type.name)!;
      if (adt.handle) {
        return [1, 2, 3].map((id) => ({
          js: adt.given ? `given("${adt.shortName}", ${id})` : `{handle: "${adt.shortName}", id: ${id}}`,
          antt: `(S.${adt.ctors[0]!.shortName} ${id})`,
        }));
      }
      if (adt.union || adt.empty) return [];
      if (isProof(adt)) return [{ js: "null", antt: `S.${adt.ctors[0]!.shortName}` }];
      if (adt.fullName === "String") {
        return ["", "a", "ab", "ba", "0", "12", " a b ", "水🦀", "aaa"].map((s) => textSample(s, adt));
      }
      if (adt.fullName === "Word") {
        const [nil, cons] = adt.ctors.map((c) => `S.${c.shortName}`);
        const patterns = [
          () => false,
          () => true,
          (i: number) => i === 0,
          (i: number) => i === width - 1,
          (i: number) => i % 2 === 0,
          (i: number) => i % 3 === 1,
        ];
        return patterns.map((bit) =>
          Array.from({ length: width }, (_, i) => bit(i)).reduceRight<SampleVal>(
            (t, b) => ({
              js: `{$: "WCon", head: ${b}, tail: ${t.js}}`,
              antt: `(${cons} ${b ? "true" : "false"} ${t.antt})`,
            }),
            { js: '{$: "WNil"}', antt: nil! },
          ),
        );
      }
      if (adt.fullName === "Array") {
        const cell = adt.ctors[0]!.fields[0]!;
        const items = samplesFor(cell.type, ir, depth - 1, naturals, width);
        if (items.length === 0) return [];
        const [leaf, node] = adt.ctors.map((c) => `S.${c.shortName}`);
        const build = (xs: readonly SampleVal[]): string =>
          xs.length === 1
            ? `(${leaf} ${xs[0]!.antt})`
            : `(${node} ${build(xs.slice(0, xs.length / 2))} ${build(xs.slice(xs.length / 2))})`;
        return [1, 2, 4, 8].map((size) => {
          const xs = Array.from({ length: size }, (_, i) => items[(i * 3 + size) % items.length]!);
          return { js: `[${xs.map((x) => x.js).join(", ")}]`, antt: build(xs) };
        });
      }
      return adt.ctors.flatMap((ctor) => {
        if (depth <= 0 && ctor.fields.some((f) => childField(adt, f, ir.trees))) return [];
        const fields = ctor.fields.map((f) => samplesFor(f.type, ir, depth - 1, naturals, width));
        if (fields.some((f) => f.length === 0)) return [];
        const count = Math.min(6, Math.max(1, ...fields.map((f) => f.length)));
        return Array.from({ length: count }, (_, i) => {
          const args = fields.map((f, j) => f[(i * (j + 1) + j) % f.length]!);
          const js = `{${[`$: ${JSON.stringify(tag(ctor.fullName))}`, ...args.map((a, j) => `${ctor.fields[j]!.name}: ${a.js}`)].join(", ")}}`;
          const antt = args.length
            ? `(S.${ctor.shortName} ${args.map((a) => a.antt).join(" ")})`
            : `S.${ctor.shortName}`;
          return { js, antt };
        });
      });
    }
    default:
      return [];
  }
}

function answersFor(type: IrType, ir: IrModule): SampleVal[] {
  return samplesFor(type, ir, 2, [0, 1, 2, 5]).slice(0, 7);
}

function givenChoices(given: NonNullable<IrAdt["given"]>, ir: IrModule): SampleVal[][] | undefined {
  const union = given.answer.kind === "Adt" ? ir.adtByName.get(given.answer.name) : undefined;
  if (!union?.union || union.ctors.length !== 2 || given.params[0]?.kind !== "Bool") return;
  return union.ctors.map((c) =>
    answersFor(c.fields[0]!.type, ir).map((v) => ({
      js: v.js,
      antt: `(S.${c.shortName} ${v.antt})`,
    })),
  );
}

function stepOf(adt: IrAdt, ir: IrModule): string {
  const step = adt.given?.start ? ir.defByName.get(adt.given.start)?.returnType : undefined;
  return step && step.kind === "Adt" ? step.name : "";
}

function closureApplications(adt: IrAdt, ir: IrModule) {
  const apply = adt.given?.apply ? ir.defByName.get(adt.given.apply) : undefined;
  if (!apply || !adt.given || adt.kind !== "enum") return undefined;
  const inputs = adt.given.params.map((t) => answersFor(t, ir));
  const callable = !adt.given.params.some((t) => t.kind === "Adt" && ir.adtByName.get(t.name)!.empty);
  const unsampled = callable && inputs.some((xs) => !xs.length);
  const rows: SampleVal[][] = !callable || unsampled
    ? []
    : Array.from({ length: Math.max(1, ...inputs.map((xs) => xs.length)) }, (_, i) =>
        inputs.map((xs, j) => xs[(i + j) % xs.length]!),
      );
  const result = apply.returnType;
  const stepAdt = result.kind === "Adt" && ir.adtByName.get(result.name)?.fullName === "IO.OP"
    ? ir.adtByName.get(result.name)
    : undefined;
  return { apply, rows, stepAdt, callable, unsampled };
}

function parameterNames(params: string): string[] {
  const names: string[] = [];
  let depth = 0;
  let start = 0;
  for (let i = 0; i <= params.length; i++) {
    const c = params[i];
    if (c !== undefined && "(<{[".includes(c)) depth++;
    else if ((c !== undefined && ")}]".includes(c)) || (c === ">" && params[i - 1] !== "-")) depth--;
    else if ((c === undefined || c === ",") && depth === 0 && i > start) {
      const m = /^\s*[-+~]?(\w+)/.exec(params.slice(start, i));
      if (m) names.push(m[1]!);
      start = i + 1;
    }
  }
  return names;
}

function buildJsHarness(ir: IrModule): string {
  const table = Object.fromEntries(
    ir.adts.map((adt) => [
      adt.shortName,
      {
        text: adt.fullName === "String",
        array: adt.fullName === "Array",
        handle: adt.handle === true,
        handleCtor: adt.ctors[0]?.shortName ?? "",
        apply: !!adt.given?.apply,
        step: stepOf(adt, ir),
        proof: isProof(adt),
        proofCtor: adt.ctors[0]?.shortName ?? "",
        union: adt.union
          ? adt.ctors.map((c) => ({
              ctor: c.shortName,
              type: [c.fields[0]!.type.kind, c.fields[0]!.type.kind === "Adt" ? c.fields[0]!.type.name : ""],
            }))
          : null,
        ctors: Object.fromEntries(
          adt.ctors.map((c, idx) => [
            tag(c.fullName),
            {
              shortName: c.shortName,
              idx,
              fields: c.fields.map((f) => [f.name, f.type.kind, f.type.kind === "Adt" ? f.type.name : ""]),
            },
          ]),
        ),
        scon: adt.fullName === "String" ? adt.ctors[1]?.shortName ?? "" : "",
        snil: adt.fullName === "String" ? adt.ctors[0]?.shortName ?? "" : "",
        aleaf: adt.fullName === "Array" ? adt.ctors[0]?.shortName ?? "" : "",
        anode: adt.fullName === "Array" ? adt.ctors[1]?.shortName ?? "" : "",
      },
    ]),
  );

  const stepAdts = ir.adts.filter((a) => a.fullName === "IO.OP");
  const stepsObj = stepAdts.map((step) => {
    const reqs = (ir.programs?.find((p) => p.step === step.shortName)?.requests ?? []).filter(
      (r) => r.action !== ir.continueAction,
    );
    const byAction = Map.groupBy(reqs, (r) => r.action);
    const entries = [...byAction].map(([action, kinds]) => {
      const ks = kinds.map((r) => {
        const fields = step.ctors.find((c) => c.shortName === r.ctor)!.fields.slice(0, -1);
        const argTypes = fields.map((f) => [f.type.kind, f.type.kind === "Adt" ? f.type.name : ""]);
        const ans = answersFor(r.answer, ir).map((v) => v.js);
        return `{ctor: ${JSON.stringify(r.ctor)}, argTypes: ${JSON.stringify(argTypes)}, answers: [${ans.join(", ")}]}`;
      });
      return `${JSON.stringify(action)}: [${ks.join(", ")}]`;
    });
    const emitField = step.ctors[0]!.fields[0]!.type;
    const emitType = [emitField.kind, emitField.kind === "Adt" ? emitField.name : ""];
    return `${JSON.stringify(step.shortName)}: {emitType: ${JSON.stringify(emitType)}, requests: {${entries.join(", ")}}}`;
  });

  const givenEntries = ir.adts.flatMap((adt) => {
    const given = adt.given;
    if (!given) return [];
    const paramSpec: ([string, string] | null)[] = [];
    let pi = 0;
    for (const p of given.passed) {
      if (p === "nothing") continue;
      if (p === "proof") paramSpec.push(null);
      else {
        const t = given.params[pi++]!;
        paramSpec.push([t.kind, t.kind === "Adt" ? t.name : ""]);
      }
    }
    const choices = givenChoices(given, ir);
    const calls = closureApplications(adt, ir);
    const obsRows = calls?.rows.map((row) => {
      const vals = [...row];
      const args = given.passed.flatMap((p) =>
        p === "nothing" ? [] : [p === "proof" ? "null" : vals.shift()!.js],
      );
      const callExpr = args.reduce((f, a) => `${f}(${a})`, "f");
      if (given.io) return `drive(${callExpr}, ${JSON.stringify(calls.stepAdt!.shortName)}, 0)`;
      const ansType = JSON.stringify([given.answer.kind, given.answer.kind === "Adt" ? given.answer.name : ""]);
      const vExpr = `encode(${ansType}, ${callExpr})`;
      return calls.stepAdt ? `{t: "trace", events: [{kind: "emit", val: ${vExpr}}]}` : vExpr;
    });
    const jsList = (vs: readonly SampleVal[]) => `[${vs.map((v) => v.js).join(", ")}]`;
    const ansFn = choices
      ? `(first) => first ? ${jsList(choices[0]!)} : ${jsList(choices[1]!)}`
      : `() => ${jsList(answersFor(given.answer, ir))}`;
    return [
      `${JSON.stringify(adt.shortName)}: {io: ${!!given.io}, params: ${JSON.stringify(paramSpec)}, apply: (f) => ${
        calls?.unsampled
          ? `{ throw new Error("unsampled closure ${adt.shortName}"); }`
          : `({t: "closure", rows: [${obsRows?.join(", ") ?? ""}]})`
      }, answers: ${ansFn}}`,
    ];
  });

  return `
const TABLE = ${JSON.stringify(table)};
const STEPS = {${stepsObj.join(", ")}};
const GIVEN = {${givenEntries.join(", ")}};

function codes(text) {
  const found = [];
  for (let i = 0; i < text.length;) {
    const c = text.codePointAt(i);
    if (c === 0xDC00 && i + 3 < text.length) {
      found.push(((text.charCodeAt(i + 1) << 22) | (text.charCodeAt(i + 2) << 11) | text.charCodeAt(i + 3)) >>> 0);
      i += 4;
    } else {
      found.push(c);
      i += c > 0xFFFF ? 2 : 1;
    }
  }
  return found;
}
const f32 = (bits) => new Float32Array(new Uint32Array([bits]).buffer)[0];
const f32Bits = (v) => v !== v ? 2143289344 : new Uint32Array(new Float32Array([v]).buffer)[0];

function fits([kind, name], v) {
  if (kind === "Char") return typeof v === "string" && codes(v).length === 1;
  if (kind !== "Adt") return typeof v === { Bool: "boolean", Nat: "number", U32: "number", F32: "number" }[kind];
  const adt = TABLE[name];
  if (adt.proof && v === null) return true;
  if (adt.union) return adt.union.some((u) => fits(u.type, v));
  if (adt.handle) return v?.handle === name;
  return adt.text ? typeof v === "string" : adt.array ? Array.isArray(v) : v !== null && typeof v === "object" && v.$ in adt.ctors;
}

function hval(v) {
  if (v.t === "bool") return v.v ? 1 : 0;
  if (v.t === "nat") return v.v % 65521;
  if (v.t === "f32") return (v.bits === "nan" ? 2143289344 : v.bits) % 65521;
  if (v.t === "adt") {
    let h = v.idx ?? 0;
    for (const a of v.args) h = (h * 31 + hval(a)) % 65521;
    return h;
  }
  return 0;
}

function encode([kind, name], v) {
  if (kind === "Bool") {
    if (typeof v !== "boolean") throw new TypeError("not a Bool");
    return { t: "bool", v };
  }
  if (kind === "Nat" || kind === "U32") {
    if (typeof v !== "number") throw new TypeError("not a " + kind);
    return { t: "nat", v };
  }
  if (kind === "Char") {
    if (typeof v !== "string") throw new TypeError("not a Char");
    const cs = codes(v);
    if (cs.length !== 1) throw new TypeError("not a Char");
    return { t: "nat", v: cs[0] };
  }
  if (kind === "F32") {
    if (typeof v !== "number") throw new TypeError("not an F32");
    return { t: "f32", bits: v !== v ? "nan" : f32Bits(v) };
  }
  const adt = TABLE[name];
  if (adt.proof && v === null) return { t: "adt", ctor: adt.proofCtor, idx: 0, args: [] };
  if (adt.union) {
    const matches = adt.union.map((u, idx) => ({ ...u, idx })).filter((u) => fits(u.type, v));
    if (matches.length !== 1) throw new TypeError(matches.length + " union arms fit " + name);
    return { t: "adt", ctor: matches[0].ctor, idx: matches[0].idx, args: [encode(matches[0].type, v)] };
  }
  if (adt.text) {
    if (typeof v !== "string") throw new TypeError("not a String");
    let cur = { t: "adt", ctor: adt.snil, idx: 0, args: [] };
    const cs = codes(v);
    for (let i = cs.length - 1; i >= 0; i--) {
      cur = { t: "adt", ctor: adt.scon, idx: 1, args: [{ t: "nat", v: cs[i] }, cur] };
    }
    return cur;
  }
  if (adt.apply && v?.id === undefined) return GIVEN[name].apply(v);
  if (adt.step && v?.id === undefined) return drive(v, adt.step, 0);
  if (adt.handle) {
    if (v?.handle !== name) throw new TypeError("not a " + name);
    return { t: "adt", ctor: adt.handleCtor, idx: 0, args: [{ t: "nat", v: v.id }] };
  }
  if (adt.array && Array.isArray(v)) {
    const buildArr = (arr) => {
      if (arr.length === 1) {
        const leafFields = adt.ctors.ALeaf.fields;
        return { t: "adt", ctor: adt.aleaf, idx: 0, args: [encode([leafFields[0][1], leafFields[0][2]], arr[0])] };
      }
      const half = arr.length / 2;
      return { t: "adt", ctor: adt.anode, idx: 1, args: [buildArr(arr.slice(0, half)), buildArr(arr.slice(half))] };
    };
    return buildArr(v);
  }
  if (v === null || typeof v !== "object" || !(v.$ in adt.ctors)) throw new TypeError("unknown ctor " + v?.$);
  const info = adt.ctors[v.$];
  return {
    t: "adt",
    ctor: info.shortName,
    idx: info.idx,
    args: info.fields.map(([fn, fk, fadt]) => encode([fk, fadt], v[fn])),
  };
}

function drive(program, stepType, offset = 0) {
  const { emitType, requests } = STEPS[stepType];
  const go = (op, step) => {
    if (op.$ === "Emit") return [{ kind: "emit", val: encode(emitType, op.value) }];
    if (op.$ === "Halt") return [{ kind: "halt", code: op.code, msg: codes(op.message) }];
    if (op.$ === "Exit") return [{ kind: "exit", code: op.code }];
    if (step === ${MAX_STEPS}) return [{ kind: "more" }];
    let failure = new TypeError("unknown action " + op.$);
    for (const r of requests[op.$] ?? []) {
      try {
        const args = op.args.length === r.argTypes.length ? op.args : op.args.filter((a) => a !== null);
        if (args.length !== r.argTypes.length) throw new TypeError("wrong arg count for " + op.$);
        const encodedArgs = args.map((a, n) => encode(r.argTypes[n], a));
        return [{ kind: "req", ctor: r.ctor, args: encodedArgs }, ...go(op.kont(r.answers[(step + offset) % r.answers.length]), step + 1)];
      } catch (e) {
        if (!(e instanceof TypeError)) throw e;
        failure = e;
      }
    }
    throw failure;
  };
  const init = typeof program === "function" ? program((value) => ({ $: "Emit", value })) : program;
  return { t: "trace", events: go(init, 0) };
}

const collect = (n, f) => (...xs) =>
  xs.length < n ? collect(n - xs.length, (...ys) => f(...xs, ...ys))
  : xs.length > n ? f(...xs.slice(0, n))(...xs.slice(n))
  : f(...xs);

function given(name, id) {
  const { params, io, answers } = GIVEN[name];
  const call = (...passed) => {
    const xs = [];
    const types = [];
    for (let i = 0; i < params.length; i++) {
      if (params[i]) { xs.push(passed[i]); types.push(params[i]); }
    }
    if (io) return (k) => ({ $: name, args: [self, ...xs], kont: k });
    const all = answers(xs[0]);
    let h = 0;
    for (let i = 0; i < xs.length; i++) h = (h * 31 + hval(encode(types[i], xs[i]))) % 65521;
    return all[h % all.length];
  };
  const self = params.length === 0 ? call() : collect(params.length, call);
  self.id = id;
  self.handle = name;
  return self;
}
`;
}

async function runBendOracle(opts: {
  compilerDir: string;
  workDir: string;
  kernelPath: string;
  lawsPath?: string;
  bundle: LoadedBendBundle;
  ir: IrModule;
  def: IrDef;
  entry: string;
  probeName?: string;
  maxCases: number;
  fromLaws?: boolean;
}): Promise<FunctionOracleResult> {
  const { compilerDir, workDir, kernelPath, bundle, ir, def, entry, probeName = entry, maxCases } = opts;
  const ns = opts.fromLaws ? (bundle.lawsNamespace ?? "") : bundle.kernelNamespace;
  const source = bundle.book.tlds[`${qualifyPrefix(ns)}${entry}`] as BendDef | undefined;
  if (source?.$ !== "Def") {
    return {
      bendName: entry,
      anttName: def.anttName,
      returnType: def.returnType,
      ir,
      isProgram: false,
      isStep: false,
      cases: [],
      excluded: `${entry} is not a Bend Def`,
    };
  }

  let arity = source.n;
  const types = new StructuralTypes(bundle, new StructuralNames(bundle, () => true, false));
  const { binders, result } = telescope(types.normalize(bundle.bend.term_lower(source.T, 0), true));
  const { head, args } = unapply(types.normalize(result, true));
  const isProgram = head.$ === "Ref" && head.k === "IO";
  const answerType = isProgram ? bundle.bend.term_show(args[0]!) : "";
  const isStep = result.$ === "ADT" && result.k === "IO.OP";

  const live = binders.filter((b) => b.q.$ !== "None");
  arity -= binders.slice(0, arity).filter((b) => b.q.$ === "None").length;
  const proofs: boolean[] = live.map((b) => b.A.$ === "Eql");
  const widths: (number | undefined)[] = live.filter((_, i) => !proofs[i]).map((b) => wordWidth(b.A));

  const naturals = probeName === "Ackermann" ? [0, 1, 2, 3]
    : DEPTH_PROBES.has(probeName) ? [0, 1, 2, 3, 4]
    : probeName === "slot_of" ? [0, 1, 59, 60, 539, 540, 959, 960, 1439, 1440]
    : [0, 1, 2, 3, 5, 31, 32, 40];

  const inputs = def.params.map((p, n) => {
    const vals = samplesFor(p.type, ir, 3, naturals, widths[n]);
    if (probeName === "segmented natural table") return samplesFor(p.type, ir, 3, Array.from({ length: 132 }, (_, i) => i));
    if (probeName === "large natural literals" || probeName === "literal predecessor") {
      vals.push(...samplesFor(p.type, ir, 3, [64, 65, 66, 299, 300, 301]));
    }
    if (probeName === "hundred word literals") {
      for (let i = 1; i <= 101; i++) if (!vals.some((v) => v.js === String(i))) vals.push({ js: String(i), antt: `${i}` });
    }
    if (probeName === "character literals") vals.push({ js: '"A"', antt: "65" });
    if (probeName === "text with a common prefix" && p.type.kind === "Adt") {
      const adt = ir.adtByName.get(p.type.name)!;
      for (const s of ["hi", "ho", "h", "hit"]) vals.push(textSample(s, adt));
    }
    return vals;
  });

  const total = inputs.reduce((x, s) => x * s.length, 1);
  if (total === 0) {
    const missing = def.params[inputs.findIndex((s) => s.length === 0)]!;
    return {
      bendName: entry,
      anttName: def.anttName,
      returnType: def.returnType,
      ir,
      isProgram,
      isStep,
      cases: [],
      excluded: `no sample value for parameter ${missing.name} (${missing.type.kind === "Adt" ? missing.type.name : missing.type.kind})`,
    };
  }

  const count = Math.min(maxCases, total);
  const baseRows: SampleVal[][] = Array.from({ length: count }, (_, i) => {
    let index = total === count ? i : Math.floor((i * total) / count) + (i % 7);
    return inputs.map((s) => {
      const value = s[index % s.length]!;
      index = Math.floor(index / s.length);
      return value;
    });
  });

  // For 0-argument IO programs, run two host reply offsets so a hardcoded constant
  // answer cannot hide behind replies[0].
  const plan: { inputs: SampleVal[]; offset: number }[] =
    isProgram && baseRows.length === 1 && baseRows[0]!.length === 0
      ? [{ inputs: [], offset: 0 }, { inputs: [], offset: 1 }]
      : baseRows.map((row) => ({ inputs: row, offset: 0 }));

  const returnedAdt = def.returnType.kind === "Adt" ? ir.adtByName.get(def.returnType.name) : undefined;
  const stepAdt = returnedAdt?.fullName === "IO.OP" && !isStep ? returnedAdt : undefined;
  const closureInfo = returnedAdt ? closureApplications(returnedAdt, ir) : undefined;
  if (closureInfo && (!closureInfo.callable || closureInfo.unsampled)) {
    return {
      bendName: entry,
      anttName: def.anttName,
      returnType: def.returnType,
      ir,
      isProgram,
      isStep,
      cases: [],
      excluded: closureInfo.unsampled
        ? `returned closure ${returnedAdt!.shortName} has unsampled argument type`
        : `returned closure ${returnedAdt!.shortName} takes uninhabited type`,
    };
  }
  const storedStart = returnedAdt?.given?.program && returnedAdt.kind === "enum" && returnedAdt.given.start
    ? { startDef: ir.defByName.get(returnedAdt.given.start)!, stepAdt: ir.adtByName.get(stepOf(returnedAdt, ir))! }
    : undefined;

  mkdirSync(workDir, { recursive: true });
  const srcPath = opts.fromLaws && opts.lawsPath ? opts.lawsPath : kernelPath;
  const srcDir = dirname(srcPath);
  const skipDirs = new Set(["specs", "src", "roundtrip", "proofs", "mutant", "omission"]);
  for (const name of readdirSync(srcDir)) {
    if (skipDirs.has(name) || name === basename(srcPath) || name === "bend2rattle.manifest.json" || name === "Cargo.toml" || name === "BUILD.bazel") {
      continue;
    }
    cpSync(join(srcDir, name), join(workDir, name), { recursive: true });
  }
  let srcText = readFileSync(srcPath, "utf8");
  if (opts.fromLaws) {
    const laws = new Set([...srcText.matchAll(/^law\s+([^\s:]+)/gm)].map((m) => m[1]!));
    let skip = false;
    srcText = srcText.split("\n").filter((line) => {
      if (line.startsWith("#")) return false;
      if (/^\S/.test(line)) skip = laws.has(/^(?:law|def)\s+([^\s:(]+)/.exec(line)?.[1] ?? "");
      return !skip;
    }).join("\n");
  }

  // Bend's JS module export applies `str_out` to top-level Char/String returns,
  // replacing non-Unicode-scalar code points with U+FFFD. Wrapping the return
  // value in a plain ADT inside Bend preserves the exact U32 code points.
  let usesRawBox = false;
  if (isProgram) {
    const m = new RegExp(`^def ${escapeRe(entry)}\\((.*)\\) *-> *IO\\((.+)\\):`, "m").exec(srcText);
    const params = m?.[1] ?? "";
    const resultTy = m?.[2] ?? answerType;
    const names = parameterNames(params);
    srcText += `\ndef b2r_start(${["b2r_n: Nat", ...(params ? [params] : [])].join(", ")}) -> IO.OP<(${resultTy})>:\n` +
      `  ${entry}(${[...names, resultTy, "(b2r_x => Emit{b2r_x})"].join(", ")})\n`;
  } else if (
    !isStep &&
    arity === live.length &&
    (def.returnType.kind === "Char" || returnedAdt?.fullName === "String")
  ) {
    const m = new RegExp(`^def ${escapeRe(entry)}\\(([^)]*)\\)\\s*->\\s*(Char|String):\\s*(?:#.*)?$`, "m").exec(srcText);
    if (m) {
      const params = m[1]!;
      const retTy = m[2]!;
      const names = parameterNames(params);
      srcText += `\ntype B2R_Raw is Data:\n  B2R_Raw{val: ${retTy}}\ndef b2r_raw(${params}) -> B2R_Raw:\n  B2R_Raw{${entry}(${names.join(", ")})}\n`;
      usesRawBox = true;
    }
  }

  const oracleBend = join(workDir, "oracle.bend");
  writeFileSync(oracleBend, srcText);

  const calls = plan.map(({ inputs: row, offset }) => {
    const liveVals = row.map((v) => v.js);
    const callArgs = proofs.map((p) => (p ? "null" : liveVals.shift()!));
    if (isProgram) return `run(() => K.b2r_start(${[0, ...callArgs].join(", ")}), ${offset});`;
    if (usesRawBox) return `run(() => K.b2r_raw(${callArgs.join(", ")}).val, 0);`;
    const fnRef = `K[${JSON.stringify(entry)}]`;
    return `run(() => ${fnRef}(${callArgs.slice(0, arity).join(", ")})${callArgs.slice(arity).map((a) => `(${a})`).join("")}, 0);`;
  });

  const retSpec = JSON.stringify([def.returnType.kind, def.returnType.kind === "Adt" ? def.returnType.name : ""]);
  const emitStepField = stepAdt?.ctors[0]!.fields[0]!.type;
  const emitStepSpec = emitStepField
    ? JSON.stringify([emitStepField.kind, emitStepField.kind === "Adt" ? emitStepField.name : ""])
    : "";
  const encodeTop = !stepAdt
    ? `(v) => encode(${retSpec}, v)`
    : isProgram
      ? `(p, offset) => drive(p, ${JSON.stringify(stepAdt.shortName)}, offset)`
      : `(v) => ({t: "trace", events: [{kind: "emit", val: encode(${emitStepSpec}, v)}]})`;

  writeFileSync(
    join(workDir, "oracle.mjs"),
    `import K from ${JSON.stringify(oracleBend)};\n${buildJsHarness(ir)}\nconst encodeTop = ${encodeTop};\n` +
    `function run(fn, offset) {\n` +
    `  try {\n` +
    `    const val = encodeTop(fn(), offset);\n` +
    `    console.log(JSON.stringify({ ok: true, value: val }));\n` +
    `  } catch (e) {\n` +
    `    const why = String(e?.message ?? e);\n` +
    `    console.log(JSON.stringify({ ok: false, stopped: why.startsWith("bend: "), why }));\n` +
    `  }\n` +
    `}\n${calls.join("\n")}\n`,
  );

  const proc = Bun.spawn(["bun", "--preload", join(compilerDir, "bend2/main.ts"), "oracle.mjs"], {
    cwd: workDir,
    env: process.env,
    stdout: "pipe",
    stderr: "pipe",
    timeout: 20_000,
  });
  const [stdout, stderr, exitCode] = await Promise.all([
    new Response(proc.stdout).text(),
    new Response(proc.stderr).text(),
    proc.exited,
  ]);

  if (exitCode !== 0) {
    const errLine = stderr.split("\n").find((l) => l.startsWith("error:")) ?? (stderr.trim().slice(0, 180) || "timeout");
    return {
      bendName: entry,
      anttName: def.anttName,
      returnType: def.returnType,
      ir,
      isProgram,
      isStep,
      stepAdt,
      cases: [],
      excluded: `Bend runtime could not run it: ${errLine}`,
    };
  }

  const lines = stdout.split("\n").filter((l) => l.trim().length > 0);
  if (lines.length !== plan.length) {
    return {
      bendName: entry,
      anttName: def.anttName,
      returnType: def.returnType,
      ir,
      isProgram,
      isStep,
      stepAdt,
      cases: [],
      excluded: `Bend printed ${lines.length} lines for ${plan.length} inputs`,
    };
  }

  const cases: CaseOutcome[] = plan.map(({ inputs: row, offset }, i) => {
    const parsed = JSON.parse(lines[i]!) as { ok: boolean; stopped?: boolean; why?: string; value?: OracleVal };
    return parsed.ok
      ? { inputs: row, replyOffset: offset, ok: true, stopped: false, value: parsed.value }
      : { inputs: row, replyOffset: offset, ok: false, stopped: !!parsed.stopped, why: parsed.why };
  });

  if (!cases.some((c) => c.ok)) {
    return {
      bendName: entry,
      anttName: def.anttName,
      returnType: def.returnType,
      ir,
      isProgram,
      isStep,
      stepAdt,
      cases,
      excluded: `Bend stopped on every input: ${cases[0]?.why?.slice(0, 140) ?? "unknown"}`,
    };
  }

  return {
    bendName: entry,
    anttName: def.anttName,
    returnType: def.returnType,
    ir,
    isProgram,
    isStep,
    stepAdt,
    closureObs: closureInfo ? { apply: closureInfo.apply, rows: closureInfo.rows, stepAdt: closureInfo.stepAdt } : undefined,
    storedProgramStart: storedStart,
    cases,
  };
}

function rawType(t: IrType, alias: string): string {
  switch (t.kind) {
    case "Bool": return "Bool";
    case "Nat":
    case "U32":
    case "Char": return "ℕ";
    case "F32": return "b2r_float.Float";
    case "Adt": return `${alias}.${t.name}`;
    default: throw new Error(`unsupported type kind: ${t.kind}`);
  }
}

function unfoldableNamesInSpec(specText: string): string[] {
  const names: string[] = [];
  for (const m of specText.matchAll(/^unfoldable pub ([A-Za-z0-9_'-]+)\b/gm)) {
    names.push(m[1]!);
  }
  return names;
}

function findObservedAdts(ir: IrModule): Set<string> {
  const isSpecial = (adt: IrAdt) =>
    (adt.given?.apply && adt.kind === "enum") ||
    (adt.given?.program && adt.kind === "enum" && adt.given.start);

  const observed = new Set<string>();
  for (const adt of ir.adts) {
    if (isSpecial(adt)) observed.add(adt.shortName);
  }
  let changed = true;
  while (changed) {
    changed = false;
    for (const adt of ir.adts) {
      if (observed.has(adt.shortName) || adt.fullName === "IO.OP") continue;
      for (const c of adt.ctors) {
        for (const f of c.fields) {
          if (f.type.kind === "Adt" && observed.has(f.type.name)) {
            observed.add(adt.shortName);
            changed = true;
          }
        }
      }
    }
  }
  return observed;
}

function natListToAnTT(xs: readonly number[]): string {
  return xs.reduceRight((acc, x) => `(${x} ∷ ${acc})`, "[]");
}

function emitHashHelpers(
  ir: IrModule,
  neededAdts: Set<string>,
  alias: string,
  usesF32Out: { value: boolean },
): string[] {
  const ordered: IrAdt[] = [];
  const visited = new Set<string>();
  const visitType = (t: IrType) => {
    if (t.kind === "F32") usesF32Out.value = true;
    if (t.kind !== "Adt" || visited.has(t.name)) return;
    visited.add(t.name);
    const adt = ir.adtByName.get(t.name);
    if (!adt) return;
    for (const c of adt.ctors) for (const f of c.fields) visitType(f.type);
    ordered.push(adt);
  };
  for (const name of neededAdts) visitType({ kind: "Adt", name });

  const hashExpr = (t: IrType, x: string): string => {
    switch (t.kind) {
      case "Bool": return `(cond ${x} 1 0)`;
      case "Nat":
      case "U32":
      case "Char": return `(${x} % 65521)`;
      case "F32":
        usesF32Out.value = true;
        return `((cond (b2r_float.is_nan ${x}) 2143289344 (b2r_bits.to_bits b2r_float.binary32 ${x})) % 65521)`;
      case "Adt": return `(h_${t.name} ${x})`;
      default: return "0";
    }
  };

  if (ordered.length === 0) return [];
  const lines: string[] = ["abbrev mutual"];
  for (const adt of ordered) {
    lines.push(`  h_${adt.shortName} : ${alias}.${adt.shortName} → ℕ`);
    for (let idx = 0; idx < adt.ctors.length; idx++) {
      const c = adt.ctors[idx]!;
      const vars = c.fields.map((_, i) => `f${i}`);
      const pat = vars.length ? `(${alias}.${c.shortName} ${vars.join(" ")})` : `${alias}.${c.shortName}`;
      const body = c.fields.reduce(
        (acc, f, i) => `(((${acc}) * 31 + ${hashExpr(f.type, vars[i]!)}) % 65521)`,
        String(idx),
      );
      lines.push(`  h_${adt.shortName} ${pat} = ${body}`);
    }
  }
  lines.push("");
  return lines;
}

interface EmitVerifyResult {
  readonly content: string;
  readonly statements: number;
  readonly excluded?: string;
}

function findCyclicNodes(graph: Map<string, Set<string>>): Set<string> {
  // Nodes that lie on at least one directed cycle.
  const cyclic = new Set<string>();
  const canReach = (start: string, target: string): boolean => {
    const seen = new Set<string>();
    const stack = [...(graph.get(start) ?? [])];
    while (stack.length > 0) {
      const cur = stack.pop()!;
      if (cur === target) return true;
      if (seen.has(cur)) continue;
      seen.add(cur);
      for (const next of graph.get(cur) ?? []) stack.push(next);
    }
    return false;
  };
  for (const node of graph.keys()) {
    if (canReach(node, node)) cyclic.add(node);
  }
  return cyclic;
}

function emitVerifyModule(opts: {
  batchName: string;
  id: string;
  specText: string;
  rattleDir: string;
  functions: readonly FunctionOracleResult[];
}): EmitVerifyResult {
  const { batchName, id, specText, rattleDir, functions } = opts;
  const alias = "S";

  const activeFns = functions.filter((f) => !f.excluded);
  if (activeFns.length === 0) {
    return { content: "", statements: 0, excluded: functions[0]?.excluded ?? "no active functions" };
  }

  const ir = activeFns[0]!.ir;
  const observedAll = findObservedAdts(ir);
  const usesF32 = { value: specText.includes("b2r_float") };
  const neededSteps = new Set<string>();
  const neededObs = new Set<string>();
  const hashAdts = new Set<string>();
  let needsHelperImports = false;

  const requireType = (t: IrType): string | undefined => {
    if (t.kind === "F32") { usesF32.value = true; return; }
    if (t.kind !== "Adt") return;
    const adt = ir.adtByName.get(t.name);
    if (!adt) return;
    if (adt.fullName === "IO.OP") {
      if (neededSteps.has(adt.shortName)) return;
      neededSteps.add(adt.shortName);
      needsHelperImports = true;
      const err1 = requireType(adt.ctors[0]!.fields[0]!.type);
      if (err1) return err1;
      const prog = ir.programs?.find((p) => p.step === adt.shortName);
      for (const r of prog?.requests ?? []) {
        if (r.action === ir.continueAction) continue;
        const given = ir.adtByName.get(r.action)?.given;
        if (given?.io === false) continue;
        const fields = adt.ctors.find((c) => c.shortName === r.ctor)!.fields.slice(0, -1);
        for (const f of fields) {
          const err = requireType(f.type);
          if (err) return err;
        }
      }
      return;
    }
    if (!observedAll.has(adt.shortName) || neededObs.has(adt.shortName)) return;
    neededObs.add(adt.shortName);
    needsHelperImports = true;
    if (adt.given?.apply && adt.kind === "enum") {
      const calls = closureApplications(adt, ir);
      if (!calls || !calls.callable || calls.unsampled) {
        return `observed closure ${adt.shortName} cannot be sampled`;
      }
      return requireType(calls.apply.returnType);
    }
    if (adt.given?.program && adt.kind === "enum" && adt.given.start) {
      const stepName = stepOf(adt, ir);
      if (!stepName) return `stored program ${adt.shortName} has no step type`;
      return requireType({ kind: "Adt", name: stepName });
    }
    for (const c of adt.ctors) {
      for (const f of c.fields) {
        const err = requireType(f.type);
        if (err) return err;
      }
    }
  };

  for (const fn of activeFns) {
    if (fn.stepAdt) {
      const err = requireType({ kind: "Adt", name: fn.stepAdt.shortName });
      if (err) return { content: "", statements: 0, excluded: err };
    } else if (fn.closureObs) {
      const err = requireType(fn.closureObs.apply.returnType);
      if (err) return { content: "", statements: 0, excluded: err };
    } else if (fn.storedProgramStart) {
      const err = requireType({ kind: "Adt", name: fn.storedProgramStart.stepAdt.shortName });
      if (err) return { content: "", statements: 0, excluded: err };
    } else if (!fn.isStep) {
      const err = requireType(fn.returnType);
      if (err) return { content: "", statements: 0, excluded: err };
    }
  }

  // Build dependency graph among Event_* and Obs_* datatypes to detect cycles (e.g. cyclic closure ADTs).
  const dataDeps = new Map<string, Set<string>>();
  const addTypeDep = (t: IrType, selfKey: string, deps: Set<string>) => {
    if (t.kind !== "Adt") return;
    if (neededSteps.has(t.name) && `Event_${t.name}` !== selfKey) deps.add(`Event_${t.name}`);
    if (neededObs.has(t.name) && `Obs_${t.name}` !== selfKey) deps.add(`Obs_${t.name}`);
  };
  for (const stepName of neededSteps) {
    const key = `Event_${stepName}`;
    const deps = new Set<string>();
    const stepAdt = ir.adtByName.get(stepName)!;
    const prog = ir.programs?.find((p) => p.step === stepName);
    addTypeDep(stepAdt.ctors[0]!.fields[0]!.type, key, deps);
    for (const r of prog?.requests ?? []) {
      if (r.action === ir.continueAction) continue;
      const given = ir.adtByName.get(r.action)?.given;
      if (given?.io === false) continue;
      const fields = stepAdt.ctors.find((c) => c.shortName === r.ctor)!.fields.slice(0, -1);
      for (const f of fields) addTypeDep(f.type, key, deps);
    }
    dataDeps.set(key, deps);
  }
  for (const adtName of neededObs) {
    const key = `Obs_${adtName}`;
    const deps = new Set<string>();
    const adt = ir.adtByName.get(adtName)!;
    if (adt.given?.apply && adt.kind === "enum") {
      const calls = closureApplications(adt, ir)!;
      addTypeDep(calls.apply.returnType, key, deps);
    } else if (adt.given?.program && adt.kind === "enum") {
      deps.add(`Event_${stepOf(adt, ir)}`);
    } else {
      for (const c of adt.ctors) for (const f of c.fields) addTypeDep(f.type, key, deps);
    }
    dataDeps.set(key, deps);
  }

  const cyclicKeys = findCyclicNodes(dataDeps);
  for (const k of cyclicKeys) {
    if (!k.startsWith("Obs_")) {
      return { content: "", statements: 0, excluded: `cyclic Event/Obs datatype dependency involving ${k}` };
    }
  }
  const cyclicObs = new Set([...cyclicKeys].map((k) => k.slice("Obs_".length)));
  // Any Obs_X used inside a cyclic closure's return list needs a dedicated ObsList_X inside the mutual block.
  const cyclicLists = new Set<string>();
  for (const adtName of cyclicObs) {
    const adt = ir.adtByName.get(adtName)!;
    if (adt.given?.apply && adt.kind === "enum") {
      const ret = closureApplications(adt, ir)!.apply.returnType;
      if (ret.kind === "Adt" && cyclicObs.has(ret.name)) cyclicLists.add(ret.name);
    }
  }

  const obsType = (t: IrType): string => {
    if (t.kind === "Adt") {
      if (neededSteps.has(t.name)) return `List Event_${t.name}`;
      if (neededObs.has(t.name)) return `Obs_${t.name}`;
    }
    return rawType(t, alias);
  };

  const obsProject = (t: IrType, expr: string, fuelExpr = String(CYCLIC_OBS_FUEL)): string => {
    if (t.kind === "Adt") {
      if (neededSteps.has(t.name)) return `(drive_${t.name} 64 0 0 ${expr})`;
      if (neededObs.has(t.name)) {
        return cyclicObs.has(t.name) ? `(obs_${t.name} ${fuelExpr} ${expr})` : `(obs_${t.name} ${expr})`;
      }
    }
    return expr;
  };

  const valToAnTTAt = (v: OracleVal, t: IrType): string => {
    if (t.kind === "Adt" && neededSteps.has(t.name)) {
      if (v.t !== "trace") throw new Error(`expected trace for ${t.name}, got ${v.t}`);
      return traceToAnTT(v.events, t.name);
    }
    if (t.kind === "Adt" && neededObs.has(t.name)) {
      const adt = ir.adtByName.get(t.name)!;
      if (adt.given?.apply && adt.kind === "enum") {
        if (v.t === "adt" && adt.handle && v.ctor === adt.ctors[0]!.shortName) {
          return `(ObsH_${adt.shortName} ${(v.args[0] as { t: "nat"; v: number }).v})`;
        }
        if (v.t !== "closure") throw new Error(`expected closure for ${t.name}, got ${v.t}`);
        const calls = closureApplications(adt, ir)!;
        const retTy = calls.apply.returnType;
        if (cyclicObs.has(adt.shortName) && retTy.kind === "Adt" && cyclicLists.has(retTy.name)) {
          const list = v.rows.reduceRight(
            (acc, row) => `(ObsCons_${retTy.name} ${valToAnTTAt(row, retTy)} ${acc})`,
            `ObsNil_${retTy.name}`,
          );
          return `(ObsF_${adt.shortName} ${list})`;
        }
        const list = v.rows.reduceRight((acc, row) => `(${valToAnTTAt(row, retTy)} ∷ ${acc})`, "[]");
        return `(ObsF_${adt.shortName} ${list})`;
      }
      if (adt.given?.program && adt.kind === "enum") {
        if (v.t === "adt" && adt.handle && v.ctor === adt.ctors[0]!.shortName) {
          return `(ObsH_${adt.shortName} ${(v.args[0] as { t: "nat"; v: number }).v})`;
        }
        if (v.t !== "trace") throw new Error(`expected trace for ${t.name}, got ${v.t}`);
        return `(ObsP_${adt.shortName} ${traceToAnTT(v.events, stepOf(adt, ir))})`;
      }
      if (v.t !== "adt") throw new Error(`expected adt for ${t.name}, got ${v.t}`);
      const ctor = adt.ctors.find((c) => c.shortName === v.ctor)!;
      const args = v.args.map((a, i) => valToAnTTAt(a, ctor.fields[i]!.type));
      return args.length ? `(ObsC_${adt.shortName}_${ctor.shortName} ${args.join(" ")})` : `ObsC_${adt.shortName}_${ctor.shortName}`;
    }
    switch (v.t) {
      case "bool": return v.v ? "true" : "false";
      case "nat": return String(v.v);
      case "f32":
        usesF32.value = true;
        return v.bits === "nan"
          ? "b2r_float.canonical_nan"
          : `(b2r_float.canonicalize (b2r_bits.of_bits b2r_float.binary32 ${v.bits}))`;
      case "adt": {
        const adt = t.kind === "Adt" ? ir.adtByName.get(t.name) : undefined;
        const ctor = adt?.ctors.find((c) => c.shortName === v.ctor);
        const args = v.args.map((a, i) => valToAnTTAt(a, ctor ? ctor.fields[i]!.type : { kind: "Nat" }));
        return args.length === 0 ? `${alias}.${v.ctor}` : `(${alias}.${v.ctor} ${args.join(" ")})`;
      }
      default:
        throw new Error(`unexpected value kind ${v.t} for plain type ${rawType(t, alias)}`);
    }
  };

  const traceToAnTT = (events: readonly OracleEvent[], stepName: string): string => {
    const stepAdt = ir.adtByName.get(stepName)!;
    const emitType = stepAdt.ctors[0]!.fields[0]!.type;
    const ev = (e: OracleEvent): string => {
      switch (e.kind) {
        case "emit": return `(EvEmit_${stepName} ${valToAnTTAt(e.val, emitType)})`;
        case "halt": return `(EvHalt_${stepName} ${e.code} ${natListToAnTT(e.msg)})`;
        case "exit": return `(EvExit_${stepName} ${e.code})`;
        case "more": return `EvMore_${stepName}`;
        case "req": {
          const fields = stepAdt.ctors.find((c) => c.shortName === e.ctor)!.fields.slice(0, -1);
          const args = e.args.map((a, i) => valToAnTTAt(a, fields[i]!.type));
          return args.length === 0 ? `EvReq_${stepName}_${e.ctor}` : `(EvReq_${stepName}_${e.ctor} ${args.join(" ")})`;
        }
      }
    };
    return events.reduceRight((acc, e) => `(${ev(e)} ∷ ${acc})`, "[]");
  };

  const statements: { name: string; lhs: string; rhs: string }[] = [];
  for (const fn of activeFns) {
    const runnable = fn.cases.filter((c) => c.ok && c.value);
    for (let i = 0; i < runnable.length; i++) {
      const c = runnable[i]!;
      const v = c.value!;
      const argStr = c.inputs.map((x) => x.antt).join(" ");
      const callExpr = c.inputs.length ? `(${alias}.${fn.anttName} ${argStr})` : `${alias}.${fn.anttName}`;
      const prefix = `${fn.anttName}_c${i}`;

      if (fn.closureObs && v.t === "closure") {
        const { apply, rows } = fn.closureObs;
        for (let k = 0; k < rows.length; k++) {
          const obsArgs = rows[k]!.map((x) => x.antt).join(" ");
          const appExpr = `(${alias}.${apply.anttName} ${callExpr} ${obsArgs})`;
          statements.push({
            name: `${prefix}_o${k}`,
            lhs: obsProject(apply.returnType, appExpr),
            rhs: valToAnTTAt(v.rows[k]!, apply.returnType),
          });
        }
      } else if (fn.stepAdt && v.t === "trace") {
        statements.push({
          name: prefix,
          lhs: `drive_${fn.stepAdt.shortName} 64 0 ${c.replyOffset} ${callExpr}`,
          rhs: traceToAnTT(v.events, fn.stepAdt.shortName),
        });
      } else if (fn.storedProgramStart && v.t === "trace") {
        const { startDef, stepAdt } = fn.storedProgramStart;
        statements.push({
          name: prefix,
          lhs: `drive_${stepAdt.shortName} 64 0 ${c.replyOffset} (${alias}.${startDef.anttName} ${callExpr})`,
          rhs: traceToAnTT(v.events, stepAdt.shortName),
        });
      } else {
        statements.push({
          name: prefix,
          lhs: obsProject(fn.returnType, callExpr),
          rhs: valToAnTTAt(v, fn.returnType),
        });
      }
    }
  }

  if (statements.length === 0) {
    return { content: "", statements: 0, excluded: "no runnable statements generated" };
  }

  const renderDataDecl = (key: string, indent = ""): string => {
    if (key.startsWith("Event_")) {
      const stepName = key.slice("Event_".length);
      const stepAdt = ir.adtByName.get(stepName)!;
      const prog = ir.programs?.find((p) => p.step === stepName);
      const emitType = stepAdt.ctors[0]!.fields[0]!.type;
      const lines = [
        `${indent}data ${key} : Type 0 where`,
        `${indent}  EvEmit_${stepName} : ${obsType(emitType)} → ${key}`,
        `${indent}  EvHalt_${stepName} : ℕ → List ℕ → ${key}`,
        `${indent}  EvExit_${stepName} : ℕ → ${key}`,
        `${indent}  EvMore_${stepName} : ${key}`,
      ];
      for (const r of prog?.requests ?? []) {
        if (r.action === ir.continueAction) continue;
        const given = ir.adtByName.get(r.action)?.given;
        if (given?.io === false) continue;
        const fields = stepAdt.ctors.find((c) => c.shortName === r.ctor)!.fields.slice(0, -1);
        const sig = [...fields.map((f) => obsType(f.type)), key].join(" → ");
        lines.push(`${indent}  EvReq_${stepName}_${r.ctor} : ${sig}`);
      }
      return lines.join("\n");
    }
    const adtName = key.slice("Obs_".length);
    const adt = ir.adtByName.get(adtName)!;
    const isCyclic = cyclicObs.has(adtName);
    const lines = [`${indent}data ${key} : Type 0 where`];
    if (isCyclic) lines.push(`${indent}  ObsMore_${adtName} : ${key}`);
    if (adt.given?.apply && adt.kind === "enum") {
      const calls = closureApplications(adt, ir)!;
      const retTy = calls.apply.returnType;
      const listTy = isCyclic && retTy.kind === "Adt" && cyclicLists.has(retTy.name)
        ? `ObsList_${retTy.name}`
        : `List (${obsType(retTy)})`;
      if (adt.handle) lines.push(`${indent}  ObsH_${adtName} : ℕ → ${key}`);
      lines.push(`${indent}  ObsF_${adtName} : ${listTy} → ${key}`);
    } else if (adt.given?.program && adt.kind === "enum") {
      const stepName = stepOf(adt, ir);
      if (adt.handle) lines.push(`${indent}  ObsH_${adtName} : ℕ → ${key}`);
      lines.push(`${indent}  ObsP_${adtName} : List Event_${stepName} → ${key}`);
    } else {
      for (const c of adt.ctors) {
        const sig = [...c.fields.map((f) => obsType(f.type)), key].join(" → ");
        lines.push(`${indent}  ObsC_${adtName}_${c.shortName} : ${sig}`);
      }
    }
    return lines.join("\n");
  };

  // Emit acyclic Event_*/Obs_* in topological order, plus one `mutual` block for any cyclic Obs_*.
  const orderedData: string[] = [];
  const dataState = new Map<string, 1 | 2>();
  let cyclicEmitted = false;
  const emitCyclicData = () => {
    if (cyclicEmitted || cyclicKeys.size === 0) return;
    cyclicEmitted = true;
    // First emit any acyclic dependencies of the cyclic block.
    for (const k of cyclicKeys) {
      for (const d of dataDeps.get(k) ?? []) {
        if (!cyclicKeys.has(d) && dataDeps.has(d)) visitData(d);
      }
    }
    const block: string[] = ["mutual"];
    for (const k of cyclicKeys) block.push(renderDataDecl(k, "  "));
    for (const name of cyclicLists) {
      block.push(
        `  data ObsList_${name} : Type 0 where`,
        `    ObsNil_${name} : ObsList_${name}`,
        `    ObsCons_${name} : Obs_${name} → ObsList_${name} → ObsList_${name}`,
      );
    }
    orderedData.push(block.join("\n"));
  };
  const visitData = (k: string): void => {
    if (cyclicKeys.has(k)) {
      emitCyclicData();
      return;
    }
    if (dataState.get(k) === 2) return;
    dataState.set(k, 1);
    for (const d of dataDeps.get(k) ?? []) {
      if (dataDeps.has(d)) visitData(d);
    }
    dataState.set(k, 2);
    orderedData.push(renderDataDecl(k));
  };
  for (const k of dataDeps.keys()) visitData(k);

  const helperFns: string[] = [];
  const textAdt = neededSteps.size > 0 ? ir.adts.find((a) => a.fullName === "String") : undefined;
  if (textAdt) {
    const [snil, scon] = textAdt.ctors;
    helperFns.push(
      `abbrev text_codes : ${alias}.${textAdt.shortName} → List ℕ`,
      `text_codes ${alias}.${snil!.shortName} = []`,
      `text_codes (${alias}.${scon!.shortName} c rest) = c ∷ text_codes rest`,
      "",
    );
  }

  const pickFrom = (idxExpr: string, items: readonly SampleVal[]): string => {
    if (items.length === 1) return items[0]!.antt;
    let expr = items[items.length - 1]!.antt;
    for (let i = items.length - 2; i >= 0; i--) {
      expr = `(cond (eqb (${idxExpr}) ${i}) ${items[i]!.antt} ${expr})`;
    }
    return expr;
  };

  const hashField = (t: IrType, x: string): string => {
    switch (t.kind) {
      case "Bool": return `(cond ${x} 1 0)`;
      case "Nat":
      case "U32":
      case "Char": return `(${x} % 65521)`;
      case "F32":
        usesF32.value = true;
        return `((cond (b2r_float.is_nan ${x}) 2143289344 (b2r_bits.to_bits b2r_float.binary32 ${x})) % 65521)`;
      case "Adt":
        hashAdts.add(t.name);
        return `(h_${t.name} ${x})`;
      default: return "0";
    }
  };

  const defCode = new Map<string, { deps: Set<string>; lines: string[]; cyclic: boolean }>();

  for (const stepName of neededSteps) {
    const stepAdt = ir.adtByName.get(stepName)!;
    const prog = ir.programs?.find((p) => p.step === stepName);
    const [emitCtor, haltCtor, exitCtor] = stepAdt.ctors;
    const emitType = emitCtor!.fields[0]!.type;
    const deps = new Set<string>();
    const addDep = (t: IrType) => {
      if (t.kind === "Adt") {
        if (neededSteps.has(t.name) && t.name !== stepName) deps.add(`drive_${t.name}`);
        if (neededObs.has(t.name)) deps.add(`obs_${t.name}`);
      }
    };
    addDep(emitType);

    const arms: string[] = [
      `${alias}.${emitCtor!.shortName} v ↦ EvEmit_${stepName} ${obsProject(emitType, "v")} ∷ []`,
      `${alias}.${haltCtor!.shortName} c m ↦ EvHalt_${stepName} c (${textAdt ? "text_codes m" : "[]"}) ∷ []`,
      `${alias}.${exitCtor!.shortName} c ↦ EvExit_${stepName} c ∷ []`,
    ];

    for (const r of prog?.requests ?? []) {
      const resume = ir.defByName.get(r.resume)!.anttName;
      if (r.action === ir.continueAction) {
        arms.push(`${alias}.${r.ctor} val next ↦ drive_${stepName} fuel count offset (${alias}.${resume} next val)`);
        continue;
      }
      const fields = stepAdt.ctors.find((c) => c.shortName === r.ctor)!.fields.slice(0, -1);
      const fVars = fields.map((_, i) => `a${i}`);
      const pat = `${alias}.${r.ctor} ${[...fVars, "next"].join(" ")}`;
      const answers = answersFor(r.answer, ir);
      const given = ir.adtByName.get(r.action)?.given;
      const choices = given && givenChoices(given, ir);
      if (given?.io === false) {
        const hashExpr = fields.slice(1).reduce(
          (acc, f, i) => `(((${acc}) * 31 + ${hashField(f.type, fVars[i + 1]!)}) % 65521)`,
          "0",
        );
        const ansExpr = choices
          ? `(cond a1 (${pickFrom(`(${hashExpr}) % ${choices[0]!.length}`, choices[0]!)}) (${pickFrom(`(${hashExpr}) % ${choices[1]!.length}`, choices[1]!)}))`
          : pickFrom(`(${hashExpr}) % ${answers.length}`, answers);
        arms.push(`${pat} ↦ drive_${stepName} fuel count offset (${alias}.${resume} next ${ansExpr})`);
      } else {
        for (const f of fields) addDep(f.type);
        const evArgs = fields.map((f, i) => obsProject(f.type, fVars[i]!));
        const evExpr = evArgs.length ? `(EvReq_${stepName}_${r.ctor} ${evArgs.join(" ")})` : `EvReq_${stepName}_${r.ctor}`;
        const ansExpr = pickFrom(`(count + offset) % ${answers.length}`, answers);
        arms.push(
          `${pat} ↦ cond (eqb count ${MAX_STEPS}) (EvMore_${stepName} ∷ []) (${evExpr} ∷ drive_${stepName} fuel (count + 1) offset (${alias}.${resume} next ${ansExpr}))`,
        );
      }
    }

    defCode.set(`drive_${stepName}`, {
      deps,
      cyclic: false,
      lines: [
        `drive_${stepName} : ℕ → ℕ → ℕ → ${alias}.${stepName} → List Event_${stepName}`,
        `drive_${stepName} zero _ _ _ = EvMore_${stepName} ∷ []`,
        `drive_${stepName} (suc fuel) count offset st = elim st [ ${arms.join(" | ")} ]`,
        "",
      ],
    });
  }

  for (const adtName of neededObs) {
    const adt = ir.adtByName.get(adtName)!;
    const isCyclic = cyclicObs.has(adtName);
    const deps = new Set<string>();
    const addDep = (t: IrType) => {
      if (t.kind === "Adt") {
        if (neededSteps.has(t.name)) deps.add(`drive_${t.name}`);
        if (neededObs.has(t.name) && t.name !== adtName) deps.add(`obs_${t.name}`);
      }
    };
    const fuelArg = isCyclic ? "fuel" : String(CYCLIC_OBS_FUEL);
    const lines: string[] = isCyclic
      ? [`obs_${adtName} : ℕ → ${alias}.${adtName} → Obs_${adtName}`, `obs_${adtName} zero _ = ObsMore_${adtName}`]
      : [`obs_${adtName} : ${alias}.${adtName} → Obs_${adtName}`];
    const headPat = isCyclic ? `obs_${adtName} (suc fuel)` : `obs_${adtName}`;

    if (adt.given?.apply && adt.kind === "enum") {
      const calls = closureApplications(adt, ir)!;
      const retTy = calls.apply.returnType;
      addDep(retTy);
      const useCustomList = isCyclic && retTy.kind === "Adt" && cyclicLists.has(retTy.name);
      const evalList = (xVar: string) =>
        calls.rows.reduceRight((acc, row) => {
          const app = `(${alias}.${calls.apply.anttName} ${xVar} ${row.map((v) => v.antt).join(" ")})`;
          const proj = obsProject(retTy, app, fuelArg);
          return useCustomList ? `(ObsCons_${retTy.name} ${proj} ${acc})` : `(${proj} ∷ ${acc})`;
        }, useCustomList ? `ObsNil_${retTy.name}` : "[]");
      if (adt.handle) {
        const hCtor = adt.ctors[0]!.shortName;
        const arms = [
          `${alias}.${hCtor} id ↦ ObsH_${adtName} id`,
          ...adt.ctors.slice(1).map((c) => {
            const vs = c.fields.map((_, i) => `v${i}`);
            const pat = vs.length ? `${alias}.${c.shortName} ${vs.join(" ")}` : `${alias}.${c.shortName}`;
            const reconstructed = vs.length ? `(${alias}.${c.shortName} ${vs.join(" ")})` : `${alias}.${c.shortName}`;
            return `${pat} ↦ ObsF_${adtName} (${evalList(reconstructed)})`;
          }),
        ];
        lines.push(`${headPat} x = elim x [ ${arms.join(" | ")} ]`);
      } else {
        lines.push(`${headPat} x = ObsF_${adtName} (${evalList("x")})`);
      }
    } else if (adt.given?.program && adt.kind === "enum") {
      const stepName = stepOf(adt, ir);
      const startDef = ir.defByName.get(adt.given.start!)!;
      deps.add(`drive_${stepName}`);
      if (adt.handle) {
        const hCtor = adt.ctors[0]!.shortName;
        const arms = [
          `${alias}.${hCtor} id ↦ ObsH_${adtName} id`,
          ...adt.ctors.slice(1).map((c) => {
            const vs = c.fields.map((_, i) => `v${i}`);
            const pat = vs.length ? `${alias}.${c.shortName} ${vs.join(" ")}` : `${alias}.${c.shortName}`;
            const reconstructed = vs.length ? `(${alias}.${c.shortName} ${vs.join(" ")})` : `${alias}.${c.shortName}`;
            return `${pat} ↦ ObsP_${adtName} (drive_${stepName} 64 0 0 (${alias}.${startDef.anttName} ${reconstructed}))`;
          }),
        ];
        lines.push(`${headPat} x = elim x [ ${arms.join(" | ")} ]`);
      } else {
        lines.push(`${headPat} x = ObsP_${adtName} (drive_${stepName} 64 0 0 (${alias}.${startDef.anttName} x))`);
      }
    } else {
      for (const c of adt.ctors) {
        const vs = c.fields.map((_, i) => `f${i}`);
        const pat = vs.length ? `(${alias}.${c.shortName} ${vs.join(" ")})` : `${alias}.${c.shortName}`;
        for (const f of c.fields) addDep(f.type);
        const args = c.fields.map((f, i) => obsProject(f.type, vs[i]!, fuelArg));
        const rhs = args.length ? `ObsC_${adtName}_${c.shortName} ${args.join(" ")}` : `ObsC_${adtName}_${c.shortName}`;
        lines.push(`${headPat} ${pat} = ${rhs}`);
      }
    }
    if (!isCyclic) lines.push("");
    defCode.set(`obs_${adtName}`, { deps, lines, cyclic: isCyclic });
  }

  // Emit acyclic helper functions in topological order, plus one `mutual` block for any cyclic obs_*.
  const orderedDefBlocks: string[] = [];
  const allHelperNames: string[] = [];
  const defState = new Map<string, 1 | 2>();
  let cyclicDefsEmitted = false;
  const cyclicDefNames = new Set([...cyclicObs].map((n) => `obs_${n}`));

  const emitCyclicDefs = (): boolean => {
    if (cyclicDefsEmitted || cyclicDefNames.size === 0) return true;
    cyclicDefsEmitted = true;
    for (const name of cyclicDefNames) {
      for (const dep of defCode.get(name)?.deps ?? []) {
        if (!cyclicDefNames.has(dep) && defCode.has(dep) && !visitDef(dep)) return false;
      }
    }
    const block: string[] = ["mutual"];
    for (const name of cyclicDefNames) {
      allHelperNames.push(name);
      for (const l of defCode.get(name)!.lines) block.push(`  ${l}`);
    }
    block.push("");
    orderedDefBlocks.push(block.join("\n"));
    return true;
  };

  const visitDef = (name: string): boolean => {
    if (cyclicDefNames.has(name)) return emitCyclicDefs();
    const st = defState.get(name);
    if (st === 2) return true;
    if (st === 1) return false;
    defState.set(name, 1);
    for (const dep of defCode.get(name)?.deps ?? []) {
      if (defCode.has(dep) && !visitDef(dep)) return false;
    }
    defState.set(name, 2);
    allHelperNames.push(name);
    orderedDefBlocks.push(defCode.get(name)!.lines.join("\n"));
    return true;
  };
  for (const name of defCode.keys()) {
    if (!visitDef(name)) {
      return { content: "", statements: 0, excluded: `cyclic Step/Obs helper dependency involving ${name}` };
    }
  }

  const hashLines = hashAdts.size > 0 ? emitHashHelpers(ir, hashAdts, alias, usesF32) : [];
  const specUnfolds = unfoldableNamesInSpec(specText).map((n) => `${alias}.${n}`);
  const elem = elementaryUnfolds(rattleDir, specText);
  const allUnfolds = [...specUnfolds, ...elem.names, ...allHelperNames];

  const header: string[] = [
    "from std.Path use refl, ◌≡◌",
    `use ${batchName}.Spec_${id} as ${alias}`,
  ];
  if (usesF32.value) {
    header.push("use RattleIeee.Bits as b2r_bits");
    header.push("use RattleIeee.Float as b2r_float");
  }
  if (needsHelperImports || hashAdts.size > 0) {
    header.push("from Prim.Native.Nat use zero, suc, ℕ, ◌+◌, ◌*◌, ◌%◌");
    header.push("from RattleGenerated.Prelude use Bool, List, cond, eqb, false, true, [], ◌∷◌");
  } else {
    header.push("from RattleGenerated.Prelude use false, true");
  }
  header.push(...elem.imports);

  const body: string[] = [...header, ""];
  if (orderedData.length > 0) {
    body.push(orderedData.join("\n\n"));
    body.push("");
  }
  if (hashLines.length > 0) body.push(...hashLines);
  if (helperFns.length > 0) body.push(...helperFns);
  for (const blk of orderedDefBlocks) body.push(blk);

  body.push("mod _ where");
  if (allUnfolds.length > 0) {
    body.push(`  unfolding ${allUnfolds.join(" ")}`);
  }
  for (const st of statements) {
    body.push(`  ${st.name} : ${st.lhs} ≡ ${st.rhs}`);
    body.push(`  ${st.name} = refl`);
  }
  body.push("");

  return { content: body.join("\n"), statements: statements.length };
}

interface ExampleSpec {
  readonly name: string;
  readonly kernel: string;
  readonly laws?: string;
  readonly proof?: string;
}

const EXAMPLES_ROOT = join(import.meta.dir, "..", "examples");

const EXAMPLES: readonly ExampleSpec[] = [
  {
    name: "transfer",
    kernel: join(EXAMPLES_ROOT, "transfer/kernel.bend"),
    laws: join(EXAMPLES_ROOT, "transfer/LAWS.bend"),
    proof: join(EXAMPLES_ROOT, "transfer/PROOF.bend"),
  },
  {
    name: "laws",
    kernel: join(EXAMPLES_ROOT, "laws/kernel.bend"),
    laws: join(EXAMPLES_ROOT, "laws/LAWS.bend"),
  },
  {
    name: "lists",
    kernel: join(EXAMPLES_ROOT, "lists/kernel.bend"),
    laws: join(EXAMPLES_ROOT, "lists/LAWS.bend"),
  },
  {
    name: "checkin",
    kernel: join(EXAMPLES_ROOT, "checkin/kernel.bend"),
    laws: join(EXAMPLES_ROOT, "checkin/LAWS.bend"),
    proof: join(EXAMPLES_ROOT, "checkin/PROOF.bend"),
  },
  {
    name: "press",
    kernel: join(EXAMPLES_ROOT, "press/press_kernel.bend"),
    laws: join(EXAMPLES_ROOT, "press/LAWS.bend"),
    proof: join(EXAMPLES_ROOT, "press/PROOF.bend"),
  },
  {
    name: "prefix",
    kernel: join(EXAMPLES_ROOT, "prefix/kernel.bend"),
    laws: join(EXAMPLES_ROOT, "prefix/LAWS.bend"),
    proof: join(EXAMPLES_ROOT, "prefix/PROOF.bend"),
  },
  {
    name: "higher",
    kernel: join(EXAMPLES_ROOT, "higher/kernel.bend"),
    laws: join(EXAMPLES_ROOT, "higher/LAWS.bend"),
    proof: join(EXAMPLES_ROOT, "higher/PROOF.bend"),
  },
  {
    name: "recursive",
    kernel: join(EXAMPLES_ROOT, "recursive/kernel.bend"),
    laws: join(EXAMPLES_ROOT, "recursive/LAWS.bend"),
    proof: join(EXAMPLES_ROOT, "recursive/PROOF.bend"),
  },
  {
    name: "brackets",
    kernel: join(EXAMPLES_ROOT, "brackets/kernel.bend"),
    laws: join(EXAMPLES_ROOT, "brackets/LAWS.bend"),
    proof: join(EXAMPLES_ROOT, "brackets/PROOF.bend"),
  },
  {
    name: "probe",
    kernel: join(EXAMPLES_ROOT, "probe.bend"),
  },
];

function exampleEntryDefs(bundle: LoadedBendBundle, ir: IrModule): { def: IrDef; entry: string; fromLaws: boolean }[] {
  const kPrefix = qualifyPrefix(bundle.kernelNamespace);
  const lPrefix = bundle.lawsNamespace !== null ? qualifyPrefix(bundle.lawsNamespace) : null;
  const moduleOf = (name: string) => name.slice(0, Math.max(0, name.lastIndexOf(":")));
  const entries: { def: IrDef; entry: string; fromLaws: boolean }[] = [];
  for (const def of ir.defs) {
    const tld = bundle.book.tlds[def.fullName];
    if (tld?.$ !== "Def" || tld.l || tld.x > 0) continue;
    const mod = moduleOf(def.fullName);
    if (mod === bundle.kernelNamespace && !bundle.libraryNames.has(def.fullName)) {
      entries.push({ def, entry: def.fullName.slice(kPrefix.length), fromLaws: false });
    } else if (lPrefix !== null && mod === bundle.lawsNamespace) {
      entries.push({ def, entry: def.fullName.slice(lPrefix.length), fromLaws: true });
    }
  }
  return entries;
}

// Same targeted specification mutations as scripts/readback-mutation.ts.
function mutateProbeSpec(specText: string, anttName: string, returnType: IrType): { kind: string; spec: string } | undefined {
  const lines = specText.split("\n");
  const rows = lines.map((s, i) => ({ s, i })).filter(({ s }) => s.startsWith(anttName + " ") && s.includes(" = "));
  const literal = /\b(true|false|\d+)\b(?!\s*↦)/;
  const picked = rows.find(({ s }) => literal.test(s.slice(s.indexOf(" = ") + 3))) ?? rows[0];
  if (!picked) return;
  const { i } = picked;
  let stop = i + 1;
  while (stop < lines.length && /^\s+\S/.test(lines[stop]!)) stop++;
  const s = lines.slice(i, stop).join("\n");
  lines.splice(i, stop - i, s);
  const start = s.indexOf(" = ") + 3;
  const body = s.slice(start);
  const resume = lines.findIndex((l) => /^resume_.* = .*↦ \(Emit(?:Nat|U32) \(b2r_answer\)\) \]\)$/.test(l));

  let kind: string | undefined;
  let replacement: string | undefined;
  if (resume >= 0 && /^\(IO\w+ \(After\w+\)\)$/.test(body)) {
    kind = "IO answer";
    lines[resume] = lines[resume]!.replace("(b2r_answer)", "(0)");
    return { kind, spec: lines.join("\n") };
  }
  if (/^\(cond \(x0\) \(x1\) \(x2\)\)$/.test(body)) {
    kind = "swap branches";
    replacement = "(cond (x0) (x2) (x1))";
  } else if (/^\(\(x0\) - \(x1\)\)$|^\(\(\(x0\) \+ 4294967296 - \(x1\)\) % 4294967296\)$/.test(body)) {
    kind = "swap arguments";
    replacement = body.replace(/\bx[01]\b/g, (x) => (x === "x0" ? "x1" : "x0"));
  } else if (body === "(String_append (a) (b))") {
    kind = "swap arguments";
    replacement = "(String_append (b) (a))";
  } else if (/^\(List_(?:take|drop)_Nat \(x0\) \(x1\)\)$/.test(body)) {
    kind = "drop call";
    replacement = "x0";
  } else if (returnType.kind === "F32" && body.includes("b2r_arith.add")) {
    kind = "swap float op";
    replacement = body.replace("b2r_arith.add", "b2r_arith.sub");
  } else if (returnType.kind === "Bool") {
    kind = "invert bool";
    replacement = `(not (${body}))`;
  } else if (returnType.kind === "Nat") {
    kind = "bump nat";
    replacement = `((${body}) + 1)`;
  } else if (returnType.kind === "U32" || returnType.kind === "Char") {
    kind = "bump u32";
    replacement = `(((${body}) + 1) % 4294967296)`;
  } else if (returnType.kind === "Adt" && returnType.name.startsWith("Step") && lines.some((l) => l.trim() === `Exit${returnType.name.slice(4)} : ℕ → ${returnType.name}`)) {
    kind = "step exit";
    replacement = `(Exit${returnType.name.slice(4)} (7))`;
  } else if (literal.test(body)) {
    kind = "flip literal";
    replacement = body.replace(literal, (x) => (x === "true" ? "false" : x === "false" ? "true" : x === "0" ? "1" : "0"));
  } else if (returnType.kind === "Adt" && lines.some((l) => new RegExp(`^  [a-zA-Z_]\\w* : ${returnType.name}$`).test(l) && !l.includes(`  ${body} :`))) {
    kind = "swap ctor";
    const ctor = lines.find((l) => new RegExp(`^  [a-zA-Z_]\\w* : ${returnType.name}$`).test(l) && !l.includes(`  ${body} :`))!;
    replacement = ctor.trim().split(" ")[0]!;
  } else {
    return;
  }
  lines[i] = s.slice(0, start) + replacement;
  return { kind, spec: lines.join("\n") };
}

const MUTATION_PROBES = [
  "Nat.add",
  "Nat.sub",
  "Nat.cmp",
  "Bool.pick",
  "operators over U32",
  "bit operators",
  "shift operators",
  "Char.from_u32",
  "string append operator",
  "text with a common prefix",
  "one word literal",
  "List.take",
  "Map.get.skip",
  "recursive datatype",
  "array write, then read",
  "IO.print",
  "IO.now",
  "IO.try",
  "function parameter",
  "function result",
  "stored addition",
  "a type chosen by a value",
  "nested same closure",
  "F32.add",
];

async function runAll(resolved: ResolvedAnTT, opts: { examplesOnly: boolean; limit?: number; maxCases: number }) {
  const { allProbes, compilerDir, lock, programProbes, writeProbe } = await import("./coverage-probes.ts");
  const t0 = performance.now();
  const workers = Math.max(2, Math.min(8, cpus().length));
  const anttJobs = Math.max(2, Math.min(4, cpus().length));
  const work = makeTempDir("b2r-antt-eval-");
  let exitFailed = false;

  try {
    const depsDir = join(work, "deps");
    setupAnTTDeps(depsDir, resolved);

    // 1. Examples.
    const exBatch: BatchModule[] = [];
    const exMeta = new Map<string, { fns: number; answers: number; specText: string; fnResults: FunctionOracleResult[] }>();
    const exPrepared = await runPool(EXAMPLES, workers, async (ex) => {
      const bundle = await loadVerifiedBendBundle({
        compilerLockPath: lock,
        kernelPath: ex.kernel,
        ...(ex.laws ? { lawsPath: ex.laws } : {}),
        ...(ex.proof ? { proofPath: ex.proof } : ex.laws ? { allowUnprovedLaws: true } : {}),
        structural: true,
      });
      const ir = extractIrModule(bundle, { structural: true });
      const emitted = emitRattleCrate(bundle, ir, {
        crateName: ex.name,
        ...(ex.laws ? { lawsSource: readFileSync(ex.laws, "utf8") } : {}),
      });
      const specText = emitted.files.find((f) => f.relPath === "specs/Lib.antt")!.content;
      const entries = exampleEntryDefs(bundle, ir);

      const fnResults: FunctionOracleResult[] = [];
      for (const e of entries) {
        fnResults.push(
          await runBendOracle({
            compilerDir,
            workDir: join(work, `ex_${ex.name}_${e.def.anttName}`),
            kernelPath: ex.kernel,
            lawsPath: ex.laws,
            bundle,
            ir,
            def: e.def,
            entry: e.entry,
            maxCases: opts.maxCases,
            fromLaws: e.fromLaws,
          }),
        );
      }
      const ver = emitVerifyModule({
        batchName: "ExamplesBatch",
        id: ex.name,
        specText,
        rattleDir: resolved.rattle,
        functions: fnResults,
      });
      if (ver.excluded) throw new Error(`Example ${ex.name} excluded: ${ver.excluded}`);
      return { ex, specText, fnResults, ver };
    });

    for (const item of exPrepared) {
      exBatch.push({ id: item.ex.name, specContent: item.specText, verifyContent: item.ver.content });
      exMeta.set(item.ex.name, {
        fns: item.fnResults.filter((f) => !f.excluded).length,
        answers: item.ver.statements,
        specText: item.specText,
        fnResults: item.fnResults,
      });
    }

    const exRes = await runAnTTBatch(depsDir, join(work, "examples"), "ExamplesBatch", exBatch, resolved, {
      jobs: anttJobs,
      stepLimit: 50_000_000,
      memoryLimit: "2GiB",
    });

    let exPassed = 0;
    let exFns = 0;
    let exAnswers = 0;
    for (const ex of EXAMPLES) {
      const m = exMeta.get(ex.name)!;
      const r = exRes.results.get(ex.name)!;
      if (r.ok) {
        exPassed++;
        exFns += m.fns;
        exAnswers += m.answers;
      } else {
        exitFailed = true;
        console.error(`FAIL example=${ex.name}: ${r.errors.join(" | ")}`);
      }
    }
    console.log(`EXAMPLES compared=${exPassed}/${EXAMPLES.length} functions=${exFns} answers=${exAnswers} antt_s=${exRes.elapsedSec.toFixed(2)}`);

    // 2. All 778 small libraries (unless --examples-only).
    interface ProbePrepared {
      readonly idx: number;
      readonly id: string;
      readonly name: string;
      readonly specText?: string;
      readonly verifyContent?: string;
      readonly answers: number;
      readonly oracle?: FunctionOracleResult;
      readonly excluded?: string;
    }

    let probeCompared = 0;
    let probeFailed = 0;
    let probeExcluded = 0;
    let probeAnswers = 0;
    let probeAnTTSec = 0;
    const probeByName = new Map<string, ProbePrepared>();

    if (!opts.examplesOnly) {
      const all = [...(await allProbes()), ...programProbes].filter((item) => item.source !== null && item.name !== "hole");
      const items = opts.limit ? all.slice(0, opts.limit) : all;

      const tOracle0 = performance.now();
      const prepared = await runPool(items, workers, async (item, idx): Promise<ProbePrepared> => {
        const id = `p${idx}`;
        const probeDir = join(work, `probe_${id}`);
        mkdirSync(probeDir, { recursive: true });
        const kernelPath = join(probeDir, "probe.bend");
        writeProbe(kernelPath, item);
        try {
          const bundle = await loadVerifiedBendBundle({
            compilerLockPath: lock,
            kernelPath,
            structural: true,
          });
          const ir = extractIrModule(bundle, { structural: true });
          const specText = emitRattleCrate(bundle, ir, { crateName: "roundtrip" })
            .files.find((f) => f.relPath === "specs/Lib.antt")!.content;
          const def = ir.defByName.get("probe");
          if (!def) return { idx, id, name: item.name, answers: 0, excluded: "probe not in IR" };
          const oracle = await runBendOracle({
            compilerDir,
            workDir: join(work, `oracle_${id}`),
            kernelPath,
            bundle,
            ir,
            def,
            entry: "probe",
            probeName: item.name,
            maxCases: opts.maxCases,
          });
          if (oracle.excluded) return { idx, id, name: item.name, answers: 0, excluded: oracle.excluded };
          const batchIdx = Math.floor(idx / BATCH_SIZE);
          const ver = emitVerifyModule({
            batchName: `ProbeBatch${batchIdx}`,
            id,
            specText,
            rattleDir: resolved.rattle,
            functions: [oracle],
          });
          if (ver.excluded) return { idx, id, name: item.name, answers: 0, excluded: ver.excluded };
          return { idx, id, name: item.name, specText, verifyContent: ver.content, answers: ver.statements, oracle };
        } catch (e) {
          return {
            idx,
            id,
            name: item.name,
            answers: 0,
            excluded: `prepare error: ${e instanceof Error ? e.message : String(e)}`,
          };
        }
      });
      const oracleSec = (performance.now() - tOracle0) / 1000;

      const groups = new Map<string, ProbePrepared[]>();
      const excludedList: ProbePrepared[] = [];
      for (const p of prepared) {
        if (p.verifyContent && p.specText) {
          const bName = `ProbeBatch${Math.floor(p.idx / BATCH_SIZE)}`;
          const g = groups.get(bName) ?? [];
          g.push(p);
          groups.set(bName, g);
        } else {
          excludedList.push(p);
        }
      }
      probeExcluded = excludedList.length;

      const failedList: { id: string; name: string; errors: string[] }[] = [];
      for (const [bName, group] of groups) {
        const batchItems: BatchModule[] = group.map((p) => ({
          id: p.id,
          specContent: p.specText!,
          verifyContent: p.verifyContent!,
        }));
        const res = await runAnTTBatch(depsDir, join(work, bName), bName, batchItems, resolved, {
          jobs: anttJobs,
          stepLimit: 50_000_000,
          memoryLimit: "2GiB",
        });
        probeAnTTSec += res.elapsedSec;
        for (const p of group) {
          const r = res.results.get(p.id)!;
          if (r.ok) {
            probeCompared++;
            probeAnswers += p.answers;
            probeByName.set(p.name, p);
          } else {
            probeFailed++;
            exitFailed = true;
            failedList.push({ id: p.id, name: p.name, errors: r.errors });
          }
        }
      }

      console.log(
        `PROBES tried=${items.length} compared=${probeCompared} failed=${probeFailed} excluded=${probeExcluded} answers=${probeAnswers} oracle_s=${oracleSec.toFixed(2)} antt_s=${probeAnTTSec.toFixed(2)}`,
      );
      for (const ex of excludedList) {
        console.log(`EXCLUDED ${ex.name}: ${ex.excluded}`);
      }
      for (const f of failedList) {
        console.error(`FAILED ${f.name}: ${f.errors.join(" | ").slice(0, 300)}`);
      }
    }

    // 3. Negative controls: honest specs pass beside mutated specs that AnTT must refuse.
    const mutItems: BatchModule[] = [];
    const mutExpect: { id: string; label: string; expectOk: boolean }[] = [];

    const addMut = (id: string, label: string, specText: string, fnResults: readonly FunctionOracleResult[], expectOk: boolean) => {
      const ver = emitVerifyModule({
        batchName: "MutBatch",
        id,
        specText,
        rattleDir: resolved.rattle,
        functions: fnResults,
      });
      if (ver.excluded) throw new Error(`Mutation control ${label} excluded: ${ver.excluded}`);
      mutItems.push({ id, specContent: specText, verifyContent: ver.content });
      mutExpect.push({ id, label, expectOk });
    };

    // Example controls: transfer + checkin.
    const tr = exMeta.get("transfer")!;
    const trBadNum = tr.specText.replace("((b2r_local0) + (b2r_local1))", "(((b2r_local0) + (b2r_local1)) + 1)");
    const trBadOp = tr.specText.replace("((b2r_local0) + (b2r_local1))", "((b2r_local0) - (b2r_local1))");
    const trBadBranch = tr.specText.replace(
      "((TupleNatNat (((payer) - (amount))) (((payee) + (amount))))) ((TupleNatNat (payer) (payee)))",
      "((TupleNatNat (payer) (payee))) ((TupleNatNat (((payer) - (amount))) (((payee) + (amount)))))",
    );
    const trBadImport = tr.specText.replace(
      ", ◌+◌, ",
      ", ",
    ).replace(
      "from Prim.Native.Nat use ◌-◌",
      "from Prim.Native.Nat use ◌-◌, ◌*◌ as ◌+◌",
    );
    if (
      trBadNum === tr.specText ||
      trBadOp === tr.specText ||
      trBadBranch === tr.specText ||
      trBadImport === tr.specText
    ) {
      throw new Error("Failed to construct transfer negative controls");
    }
    addMut("ex_transfer_orig", "transfer (honest)", tr.specText, tr.fnResults, true);
    addMut("ex_transfer_num", "transfer (+1 in sum)", trBadNum, tr.fnResults, false);
    addMut("ex_transfer_op", "transfer (- for + in sum)", trBadOp, tr.fnResults, false);
    addMut("ex_transfer_branch", "transfer (swapped branches)", trBadBranch, tr.fnResults, false);
    addMut("ex_transfer_import", "transfer (import alias * as +)", trBadImport, tr.fnResults, false);

    const ck = exMeta.get("checkin")!;
    const ckBadSlot = ck.specText.replace("(540)", "(541)");
    const ckBadHelper = ck.specText.replace(
      "ByHelper ↦ (elim (person) [ First ↦ true | Second ↦ false ])",
      "ByHelper ↦ (elim (person) [ First ↦ true | Second ↦ true ])",
    );
    if (ckBadSlot === ck.specText || ckBadHelper === ck.specText) {
      throw new Error("Failed to construct checkin negative controls");
    }
    addMut("ex_checkin_orig", "checkin (honest)", ck.specText, ck.fnResults, true);
    addMut("ex_checkin_slot", "checkin (slot boundary 540->541)", ckBadSlot, ck.fnResults, false);
    addMut("ex_checkin_helper", "checkin (helper answers for second)", ckBadHelper, ck.fnResults, false);

    // Probe controls (honest + mutated pairs across diverse language features).
    let mutProbeCount = 0;
    for (const name of MUTATION_PROBES) {
      const p = probeByName.get(name);
      if (!p || !p.specText || !p.oracle) continue;
      const m = mutateProbeSpec(p.specText, p.oracle.anttName, p.oracle.returnType);
      if (!m || m.spec === p.specText) continue;
      mutProbeCount++;
      addMut(`mp_${mutProbeCount}_orig`, `${name} (honest)`, p.specText, [p.oracle], true);
      addMut(`mp_${mutProbeCount}_bad`, `${name} (${m.kind})`, m.spec, [p.oracle], false);
    }

    const mutRes = await runAnTTBatch(depsDir, join(work, "mutations"), "MutBatch", mutItems, resolved, {
      jobs: anttJobs,
      stepLimit: 50_000_000,
      memoryLimit: "2GiB",
    });

    let honestTotal = 0;
    let honestPassed = 0;
    let mutTotal = 0;
    let mutRefused = 0;
    for (const exp of mutExpect) {
      const r = mutRes.results.get(exp.id)!;
      if (exp.expectOk) {
        honestTotal++;
        if (r.ok) honestPassed++;
        else {
          exitFailed = true;
          console.error(`FAIL honest control ${exp.label}: ${r.errors.join(" | ")}`);
        }
      } else {
        mutTotal++;
        if (!r.ok) mutRefused++;
        else {
          exitFailed = true;
          console.error(`FAIL mutation accepted by AnTT: ${exp.label}`);
        }
      }
    }
    console.log(`MUTATIONS honest=${honestPassed}/${honestTotal} refused=${mutRefused}/${mutTotal} antt_s=${mutRes.elapsedSec.toFixed(2)}`);

    const totalSec = (performance.now() - t0) / 1000;
    console.log(
      `ANTT_EVAL source=${resolved.source} libraries=${exPassed + probeCompared} answers=${exAnswers + probeAnswers} excluded=${probeExcluded} mutations_refused=${mutRefused}/${mutTotal} antt_s=${(exRes.elapsedSec + probeAnTTSec + mutRes.elapsedSec).toFixed(2)} total_s=${totalSec.toFixed(2)}`,
    );
    if (exitFailed) process.exitCode = 1;
  } finally {
    removeAll(work);
  }
}

async function main() {
  const args = process.argv.slice(2);
  const setup = args.includes("--setup");
  const ifAvailable = args.includes("--if-available");
  const examplesOnly = args.includes("--examples-only");
  const optNum = (flag: string): number | undefined => {
    const i = args.indexOf(flag);
    return i >= 0 ? Number(args[i + 1]) : undefined;
  };
  const limit = optNum("--limit");
  const maxCases = optNum("--max-cases") ?? 50;

  if (setup) {
    await setupAnTT(ANTT_LOCK_PATH);
    return;
  }

  const resolved = resolveAnTT(ANTT_LOCK_PATH);
  if (!resolved) {
    if (ifAvailable) {
      console.log("ANTT_EVAL skipped: AnTT is not installed (run bun run setup:antt to install pinned AnTT)");
      return;
    }
    throw new Error("Pinned AnTT is not installed. Run `bun run setup:antt` or set ANTT, ANTT_HOME and RATTLE.");
  }

  await runAll(resolved, { examplesOnly, limit, maxCases });
}

if (import.meta.main) {
  await main().catch((err: unknown) => {
    console.error(err instanceof Error ? err.message : String(err));
    process.exitCode = 1;
  });
}
