// not Bend: b2r's untrusted proof generator proposes rows for Bend to check.
// Finds the trees of the F32 table (f32.bend) in a specification. Nothing here
// is trusted: Bend puts each tree back and compares it with the file.
import type { Catalog, Function as CatalogFn } from "../catalog.ts";
import { wideParts } from "./wide_parts.ts";
import { FREE, LOW } from "./ranges.ts";
import { collectDefs, FallbackReason, parseExprTree, quote, unwindLhs, type SpecFileAst, type Tree } from "./spec_common.ts";

export const F32_TYPE = "b2r_float.Float";
export const TAKEN_APART = "F32 taken apart into its bits";

interface Operation { shape: Tree; args: number; bend: string; from: string; to: string }
const operations = new Map<string, Operation>();
function operation(name: string, shape: string, bend: string, from = "F32T", to = "F32T") {
  operations.set(name, { shape: parseExprTree(shape), args: /\bB\b/.test(shape) ? 2 : 1, bend, from, to });
}
const literal = (n: number | string) => `(b2r_float.canonicalize (b2r_bits.of_bits b2r_float.binary32 ${n}))`;
const narrow = (x: string) => `(b2r_convert.rounded b2r_float.binary32 (b2r_core.${x}))`;
const wide = (x: string) => `(b2r_convert.rounded b2r_float.binary64 (${x}))`;
const unlessNaN = (x: string, t: string) => `(cond (b2r_float.is_nan (${x})) (${x}) ${t})`;
const two = (model: string) => unlessNaN("A", unlessNaN("B", narrow(`${model} ${wide("A")} ${wide("B")}`)));
operation("#lit", literal("N"), "", "Big");
operation("#to_u32", `(cond (b2r_compare.lt (A) ${literal(0x4f800000)}) (b2r_numbers.float_as_unsigned 32 (A)) 0)`, "B.u32_to_bin(F32.to_u32($0))", "F32T", "Big");
operation("#pow", `(cond (b2r_compare.eq (A) ${literal(0x3f800000)} || b2r_compare.eq (B) ${literal(0)}) ${literal(0x3f800000)} ${two("power_model.powf")})`, "F32.pow($0, $1)");
operation("#atan2", two("arc_model.atan2"), "F32.atan2($0, $1)");
for (const [model, names] of Object.entries({
  exp_model: { exp: "exp64", sinh: "sinh", cosh: "cosh", tanh: "tanh" }, log_model: { log: "ln64", log2: "log2", log10: "log10" },
  trig_model: { sin: "sin", cos: "cos", tan: "tan" }, arc_model: { asin: "asin", acos: "acos", atan: "atan" },
})) {
  for (const [name, f] of Object.entries(names)) operation(`#${name}`, unlessNaN("A", narrow(`${model}.${f} ${wide("A")}`)), `F32.${name}($0)`);
}
for (const [name, f] of Object.entries({ add: "add", sub: "sub", mul: "mul", div: "div", mod: "rem" })) {
  operation(`#${name}`, `(b2r_arith.${f} b2r_float.binary32 (A) (B))`, `F32.${name}($0, $1)`);
}
operation("#neg", "(b2r_float.canonicalize (b2r_float.neg (A)))", "F32.neg($0)");
operation("#abs", "(b2r_float.with_sign false (A))", "F32.abs($0)");
operation("#sqrt", "(b2r_arith.sqrt b2r_float.binary32 (A))", "F32.sqrt($0)");
for (const [name, direction] of Object.entries({ floor: "negative", ceil: "positive", trunc: "zero" })) {
  operation(`#${name}`, `(b2r_arith.to_whole b2r_arith.toward_${direction} b2r_float.binary32 (A))`, `F32.${name}($0)`);
}
operation("#is_ne", "(not (b2r_compare.eq (A) (B)))", "F32.is_ne($0, $1)", "F32T", "Boo");
for (const [name, args] of Object.entries({ is_eq: "eq (A) (B)", is_lt: "lt (A) (B)", is_le: "le (A) (B)", is_gt: "lt (B) (A)", is_ge: "le (B) (A)" })) {
  operation(`#${name}`, `(b2r_compare.${args})`, `F32.${name}($0, $1)`, "F32T", "Boo");
}
const integer = "(b2r_convert.of_int b2r_float.binary32 (b2r_integer.pos (A)))";
operation("#of_nat", integer, "F32.from_nat($0)", "Num");
operation("#of_u32", integer, "f32_of_bin($0)", "Big");

/** The operations with the same tree, and what the source calls them. */
const TWINS = [["#is_lt", "#is_gt"], ["#is_le", "#is_ge"], ["#of_nat", "#of_u32"]] as const;
const SOURCE: Record<string, RegExp> = {
  "#is_lt": /\bF32\.is_lt\(/g, "#is_gt": /\bF32\.is_gt\(/g, "#is_le": /\bF32\.is_le\(/g, "#is_ge": /\bF32\.is_ge\(/g,
  "#of_nat": /\bF32\.from_nat\(/g, "#of_u32": /\bU32\.to_f32\(/g,
};

export const f32Calls = [...operations].filter(([name]) => name !== "#lit").map(([name, { args, bend, from, to }]) =>
  [name, { tpl: bend, argCodes: Array.from({ length: args }, () => from), resCode: to }] as const);

export const f32Ranges = [...operations].map(([name, { args, to }]) => ({ name, args: Array.from({ length: args }, () => FREE), ret: to === "Big" ? LOW : FREE }));

export function f32Literal(t: Tree): string | null {
  return t.k === "Ap" && t.f.k === "Nm" && t.f.s === "#lit" && t.x.k === "Nu" ? `F32{B.word_from_bin(32n, B.dec_to_bin("${t.x.s}"))}` : null;
}

function same(a: Tree, b: Tree): boolean {
  return JSON.stringify(a) === JSON.stringify(b);
}

function match(shape: Tree, t: Tree, found: Map<string, Tree>): boolean {
  if (shape.k === "Nm" && ["A", "B", "N"].includes(shape.s)) {
    if (shape.s === "N" && t.k !== "Nu") return false;
    const known = found.get(shape.s);
    if (known) return same(known, t);
    found.set(shape.s, t);
    return true;
  }
  if (shape.k !== t.k) return false;
  switch (shape.k) {
    case "Nm":
    case "Nu": return shape.s === (t as typeof shape).s;
    case "Pa": return match(shape.t, (t as typeof shape).t, found);
    case "Ap": return match(shape.f, (t as typeof shape).f, found) && match(shape.x, (t as typeof shape).x, found);
    case "Op": return shape.o === (t as typeof shape).o && match(shape.x, (t as typeof shape).x, found) && match(shape.y, (t as typeof shape).y, found);
    default: return false;
  }
}

type Call = Extract<Tree, { k: "Ap" }>;
const named = (name: string, args: Tree[]) => args.reduce<Tree>((f, x) => ({ k: "Ap", f, x }), { k: "Nm", s: name }) as Call;

function fold(t: Tree, calls: Call[]): Tree {
  if (t.k === "Pa") {
    for (const [name, { shape, args }] of operations) {
      const found = new Map<string, Tree>();
      if (!match(shape, t, found)) continue;
      const call = named(name, [found.get("A") ?? found.get("N")!, ...(args === 2 ? [found.get("B")!] : [])]);
      calls.push(call);
      if (args === 2) (call.f as Call).x = fold((call.f as Call).x, calls);
      call.x = fold(call.x, calls);
      return call;
    }
  }
  const go = (u: Tree) => fold(u, calls);
  switch (t.k) {
    case "Nm":
      if (/^b2r_(?:arith|bits|compare|convert|core|float|integer|numbers)\./.test(t.s)) {
        throw new FallbackReason(/^b2r_(?:bits|float)\./.test(t.s) ? TAKEN_APART : `F32 shape outside the table (${t.s})`);
      }
      return t;
    case "Nu": return t;
    case "Pa": return { k: "Pa", t: go(t.t) };
    case "Ap":
    case "ApNl": return { k: t.k, f: go(t.f), x: go(t.x) };
    case "Op": return { ...t, x: go(t.x), y: go(t.y) };
    case "Le": return { ...t, x: go(t.x), t: go(t.t) };
    case "El": return { ...t, x: go(t.x), arms: t.arms.map((a) => ({ ...a, body: go(a.body) })) };
  }
}

const nameOf = (call: Call) => (call.f.k === "Ap" ? call.f.f : call.f) as Extract<Tree, { k: "Nm" }>;

// The caller uses `name` in application order; `run` matches the LHS from
// the right. Require the same result even for pairs no caller ever supplies.
export function productDispatch(part: string): string {
  return `law dispatch_${part}:
  for +x: F32
  for +y: F32
  {run(d_${part}(), ${quote(part)}, [Ok{F32T{}, y}, Ok{F32T{}, x}]) == name(${quote(part)}, [Ok{F32T{}, x}, Ok{F32T{}, y}]) : Val}
def dispatch_${part}(x, y):
  mean_${part}(x, y)
`;
}

export class F32Spec {
  private readonly calls = new Map<string, Call[]>();
  constructor(readonly file: SpecFileAst) {}

  has(def: string): boolean { return this.calls.has(def); }

  static read(original: SpecFileAst): F32Spec | undefined {
    if (!original.imports.some((i) => i.k === "ImpUse" && i.alias === "b2r_float")) return;
    const spec = new F32Spec(structuredClone(original));
    for (const d of collectDefs(spec.file)) {
      const calls: Call[] = [];
      for (const eq of d.eqs) eq.r = fold(eq.r, calls);
      if (calls.length) spec.calls.set(d.name, calls);
    }
    return spec;
  }

  // A wide recursive step can put its products in a separate definition.
  // Suggest the pinned primitive as the goal, not as a replacement for the
  // equation: mean_* must still run the helper's own tree on two free inputs.
  productParts(catalog: Catalog): Map<string, CatalogFn> {
    const parts = new Map<string, CatalogFn>();
    const key = "F32.mul";
    const decl = catalog.source.engine.base.tlds[key];
    if (decl?.$ !== "Def" || !catalog.generated.size) return parts;
    const defs = new Map(collectDefs(this.file).map(d => [d.name, d]));
    for (const { name, parent, def } of wideParts(catalog, key)) {
      const part = defs.get(name);
      if (!defs.has(parent.name) || !part || part.eqs.length !== 1 ||
          part.sig.length !== 3 || !part.sig.every(t => t === F32_TYPE)) continue;
      const [eq] = part.eqs;
      if (!eq) continue;
      const { l, r } = eq;
      const args = unwindLhs(l);
      const [x, y] = args;
      if (args.length !== 2 || x?.k !== "Nm" || y?.k !== "Nm" || x.s === y.s ||
          !same(l, named(name, args)) || !same(r, named("#mul", args))) continue;
      parts.set(name, { ...catalog.source.signature(decl.T), def, key, callee: key, prefix: [], fixed: new Map() });
    }
    return parts;
  }

  /** Two operations can have one tree. Take the one that the source has. */
  choose(def: string, laws: string): void {
    for (const [first, second] of TWINS) {
      const calls = (this.calls.get(def) ?? []).filter((c) => nameOf(c).s === first);
      if (!calls.length) continue;
      const uses = [first, second].flatMap((name) => [...laws.matchAll(SOURCE[name]!)].map((m) => ({ at: m.index, name }))).sort((a, b) => a.at - b.at);
      const names = new Set(uses.map((u) => u.name));
      if (names.size === 2 && uses.length !== calls.length) throw new FallbackReason(`both ${first.slice(1)} and ${second.slice(1)} of F32 in ${def}`);
      for (const [i, call] of calls.entries()) {
        if ((names.size === 2 ? uses[i]!.name : [...names][0]) !== second) continue;
        nameOf(call).s = second;
        if (call.f.k === "Ap") [call.f.x, call.x] = [call.x, call.f.x];
      }
    }
  }
}

export const F32_LEMMAS = `law f32_of_u32:
  for +a: U32
  {f32_of_bin(B.u32_to_bin(a)) == U32.to_f32(a) : F32}
def f32_of_u32(a):
  %Equal.sym(Bool, B.bin_is_lt(B.u32_to_bin(a), B.bin_pow2(32n)), True{}, UL.u32_to_bin_lt_pow2(a)) : {Bool.pick(F32, _, U32.to_f32(B.u32_from_bin(B.u32_to_bin(a))), F32.from_nat(B.bin_to_nat(B.u32_to_bin(a)))) == U32.to_f32(a) : F32}
  %Equal.sym(U32, B.u32_from_bin(B.u32_to_bin(a)), a, UL.u32_from_to_bin(a)) : {U32.to_f32(_) == U32.to_f32(a) : F32}
  {==}
`;

export const F32_FILE_PROOF = "def file_f32_names_ok() -> {f32_names_ok(spec()) == True{} : Bool}:\n  {==}\n";
