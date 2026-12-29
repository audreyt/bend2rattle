// not Bend: b2r's reader infers the Bend domain of an AnTT elimination.
import { parseExpr, type Expr } from "./antt.ts";
import { readerInstance } from "./indexed_instance.ts";
import { subst } from "./book.ts";
import { app, reduce, type Scope } from "./clauses.ts";
import type { Catalog } from "./catalog.ts";
import { Reader } from "./reader.ts";
import { reject } from "./source.ts";

// Match the *whole* model of a primitive. In particular, require both the
// modulus of a wrapping operation and every occurrence of a guarded divisor.
type Rule = { pattern: Expr; op: string; inputs: string[] };
const rules: Rule[] = [];
function rule(pattern: string, op: string, ...inputs: string[]) {
  rules.push({ pattern: parseExpr(pattern), op, inputs });
}
for (const [op, symbol] of Object.entries({ add: "+", sub: "+ 4294967296 -", mul: "*" })) {
  rule(`(X ${symbol} Y) % 4294967296`, `U32.${op}`, "U32", "U32");
}
for (const [op, symbol] of Object.entries({ and: "bit_and", or: "bit_or", xor: "bit_xor" })) rule(`${symbol} X Y`, `U32.${op}`, "U32", "U32");
rule("4294967295 - X", "U32.not", "U32");
rule("cond (eqb Y 0) 0 (X / Y)", "U32.div", "U32", "U32");
rule("cond (eqb Y 0) X (X % Y)", "U32.mod", "U32", "U32");
rule("cond (ltb Y 32) ((X * (2 ^ Y)) % 4294967296) 0", "U32.shln", "U32", "Nat");
rule("cond (ltb Y 32) (X / (2 ^ Y)) 0", "U32.shrn", "U32", "Nat");
for (const op of ["add", "sub", "mul", "div", "rem"]) rule(`b2r_arith.${op} b2r_float.binary32 X Y`, `F32.${op === "rem" ? "mod" : op}`, "F32", "F32");
rule("b2r_arith.sqrt b2r_float.binary32 X", "F32.sqrt", "F32");
rule("b2r_float.canonicalize (b2r_float.neg X)", "F32.neg", "F32");
rule("b2r_float.with_sign false X", "F32.abs", "F32");
for (const [op, direction] of Object.entries({ floor: "negative", ceil: "positive", trunc: "zero" })) {
  rule(`b2r_arith.to_whole b2r_arith.toward_${direction} b2r_float.binary32 X`, `F32.${op}`, "F32");
}
const bits = (n: number) => `(b2r_float.canonicalize (b2r_bits.of_bits b2r_float.binary32 ${n}))`;
rule(`cond (b2r_compare.lt X ${bits(1333788672)}) (b2r_numbers.float_as_unsigned 32 X) 0`, "F32.to_u32", "F32");
const wide = (x: string) => `(b2r_convert.rounded b2r_float.binary64 ${x})`;
const rounded = (model: string) => `(b2r_convert.rounded b2r_float.binary32 (b2r_core.${model}))`;
for (const op of ["exp", "log", "log2", "log10", "sin", "cos", "tan", "asin", "acos", "atan", "sinh", "cosh", "tanh"]) {
  const model = op.startsWith("log") ? `log_model.${op === "log" ? "ln64" : op}` : op === "exp" || op.endsWith("h") ? `exp_model.${op === "exp" ? "exp64" : op}`
    : `${op.startsWith("a") ? "arc" : "trig"}_model.${op}`;
  rule(`cond (b2r_float.is_nan X) X ${rounded(`${model} ${wide("X")}`)}`, `F32.${op}`, "F32");
}
const binary = (model: string) => `(cond (b2r_float.is_nan X) X (cond (b2r_float.is_nan Y) Y ${rounded(`${model} ${wide("X")} ${wide("Y")}`)}))`;
rule(binary("arc_model.atan2"), "F32.atan2", "F32", "F32");
rule(`cond ((b2r_compare.eq X ${bits(1065353216)}) || (b2r_compare.eq Y ${bits(0)})) ${bits(1065353216)} ${binary("power_model.powf")}`, "F32.pow", "F32", "F32");
rule("not (b2r_compare.eq X Y)", "F32.is_ne", "F32", "F32");
for (const [name, op] of Object.entries({ "&&": "and", "||": "or" })) rule(`X ${name} Y`, `Bool.${op}`, "Bool", "Bool");
rule("not X", "Bool.not", "Bool");
rule("cond (eqb Y 0) (TupleNatNat 0 X) (TupleNatNat (X / Y) (X % Y))", "Nat.divmod", "Nat", "Nat");

export function match(pattern: Expr, term: Expr, env: Map<string, Expr>): boolean {
  if (["X", "Y"].includes(pattern.head) && !pattern.args.length) {
    const known = env.get(pattern.head);
    if (known) return JSON.stringify(known) === JSON.stringify(term);
    env.set(pattern.head, term);
    return true;
  }
  return pattern.head === term.head && pattern.args.length === term.args.length && pattern.args.every((p, i) => match(p, term.args[i]!, env));
}
export function infer(c: Catalog, e: Expr, scope: Scope): string | undefined {
  const { head: h } = e;
  if (h === "let") return infer(c, reduce(c, e), scope);
  if (c.models.has(h)) return c.models.get(h) === "unpack" ? "Word(32n)" : "U32";
  if (h === "cond" && e.args[1]?.head === "b2r_numbers.float_as_unsigned") return "U32";
  const known = scope.get(h)?.wrapped ?? scope.get(h)?.type;
  if (known) return known;
  const fn = c.functions.get(h);
  if (fn) {
    if (fn.def.typeParams?.length) {
      const r = new Reader(c, 0);
      const bindings = new Map<string, string>();
      fn.def.typeParams.forEach((tp, i) => {
        if (e.args[i]) bindings.set(tp, r.readType(e.args[i]!, scope));
      });
      return subst(fn.result, bindings);
    }
    return readerInstance(c, fn, scope).result;
  }
  if (h === "suc" || h === "zero") return "Nat";
  if (["true", "false", "not", "ltb", "leb", "eqb", "&&", "||"].includes(h) || h.startsWith("b2r_compare.")) return "Bool";
  if (["min", "max", "+", "*"].includes(h)) return "Nat";
  if (h === "-") return e.args[0]?.head === "4294967295" ? "U32" : "Nat";
  if (h.startsWith("bit_") || (h === "%" && e.args[1]?.head === "4294967296")) return "U32";
  if (h.startsWith("b2r_float.") || h.startsWith("b2r_arith.")) return "F32";
  if (h === "cond" && e.args[0]?.head === "ltb" && e.args[0]?.args[1]?.head === "32") return "U32";
  if (h === "cond" && e.args[0]?.head === "eqb" && e.args[0]?.args[1]?.head === "0" &&
      ["/", "%"].includes(e.args[2]?.head ?? "")) {
    return infer(c, e.args[2]!.args[0]!, scope) ?? infer(c, e.args[2]!.args[1]!, scope);
  }
  if (h === "cond") return infer(c, e.args[1]!, scope) ?? infer(c, e.args[2]!, scope);
  const target = c.byCtor.get(h) ?? "";
  return c.byTarget.get(target) ?? (c.byName.has(target) ? target : c.byName.has(`K.${target}`) ? `K.${target}` : undefined);
}

export type Decode = (e: Expr, type: string) => string;
export type Choice = (a: string, b: string, preferSecondForDirectOrder?: boolean) => string;
// Division is not here: the rules above take it together with its zero case.
const arithmetic: ReadonlyMap<string, string> = new Map(Object.entries({ "+": "add", "-": "sub", "*": "mul", min: "min", max: "max" }));

export function primitive(e: Expr, type: string, ctx: { read: Decode; choose: Choice; infer: (e: Expr) => string | undefined }): string {
  const { read, choose, infer } = ctx;
  const { head: h, args } = e;
  const [x, y, z] = args;
  const pickNum = (...es: Expr[]) => {
    const isNum = (a: Expr) => !a.args.length && /^\d+$/.test(a.head);
    const nums = es.filter(isNum).map((a) => BigInt(a.head));
    if (nums.some((n) => n >= 1000n) && nums.every((n) => n < 4294967296n)) {
      return es.every(isNum) ? "U32" : choose("U32", "Nat");
    }
    return choose("Nat", "U32");
  };
  if (!args.length && /^\d+$/.test(h)) {
    if (type === "Nat") return `${h}n`;
    if (type === "U32" && Number(h) < 2 ** 32) return h;
    if (type === "Char" && Number(h) < 2 ** 32) return `Chr{${h}}`;
    reject(`numeral ${h} at ${type}`);
  }
  if (h === "b2r_float.canonicalize" && args.length === 1 && x?.head === "b2r_bits.of_bits" && x.args.length === 2 &&
      x.args[0]?.head === "b2r_float.binary32" && !x.args[0].args.length && /^\d+$/.test(x.args[1]!.head) && !x.args[1]!.args.length) {
    const n = Number(x.args[1]!.head);
    if (n >= 2 ** 32 || !Number.isInteger(n)) reject("non-finite float literal");
    const value = new Float32Array(new Uint32Array([n]).buffer)[0]!;
    if (!Number.isFinite(value)) {
      if ((n & 0x7fffffff) > 0x7f800000 && n !== 0x7fc00000) reject("non-finite float literal");
      let word = "WNil{}";
      for (let i = 31; i >= 0; i--) word = `WCon{${(n >>> i) & 1 ? "True" : "False"}{}, ${word}}`;
      return `F32{${word}}`;
    }
    return Object.is(value, -0) ? "-0.0" : String(value).replace(/^(-?\d+)(?=e|$)/, "$1.0");
  }
  if (h === "b2r_convert.of_int" && args.length === 2 && x?.head === "b2r_float.binary32" && !x.args.length && y?.head === "b2r_integer.pos" && y.args.length === 1) {
    const t = infer(y.args[0]!) ?? pickNum(y.args[0]!);
    return app(t === "U32" ? "U32.to_f32" : "F32.from_nat", [read(y.args[0]!, t)]);
  }
  if (h === "%" && args.length === 2 && y?.head === "4294967296" && !y.args.length && x) {
    const [value, factor] = x.args;
    if (value && factor && !factor.args.length && x.args.length === 2 && infer(value) !== "Nat") {
      if (x.head === "+" && factor.head === "1") {
        const n = read(value, "U32");
        return choose(app("U32.add", [n, "1"]), app("U32.inc", [n]));
      }
      if (x.head === "*" && factor.head === "2") {
        const n = read(value, "U32");
        return choose(app("U32.shl", [n]), app("U32.mul", [n, "2"]));
      }
    }
    const subWrap = x.head === "-" && x.args[0]?.head === "+" && x.args[0].args[1]?.head === "4294967296";
    if (!["+", "-", "*"].includes(x.head) || (x.head === "-" && !subWrap) || (x.head !== "-" && x.args.some((a) => infer(a) === "Nat"))) {
      return app("U32.from_nat", [read(x, "Nat")]);
    }
  }
  if (h === "/" && type === "U32" && args.length === 2 && y?.head === "2" && !y.args.length) return app("U32.shr", [read(x!, "U32")]);
  const cmpArgs = new Map<string, Expr>();
  if (match(parseExpr("cond (ltb X Y) LT (cond (eqb X Y) EQ GT)"), e, cmpArgs)) {
    const a = cmpArgs.get("X")!, b = cmpArgs.get("Y")!;
    const number = infer(a) ?? infer(b) ?? pickNum(a, b);
    return app(`${number}.cmp`, [read(a, number), read(b, number)]);
  }
  for (const rule of rules) {
    const env = new Map<string, Expr>();
    if (!match(rule.pattern, e, env)) continue;
    return app(rule.op, rule.inputs.map((t, i) => {
      const arg = env.get(i ? "Y" : "X")!;
      if ((rule.op === "U32.shln" || rule.op === "U32.shrn") && i === 1 && !infer(arg) && arg.args.length) {
        return choose(read(arg, "Nat"), app("U32.to_nat", [read(arg, "U32")]));
      }
      return read(arg, t);
    }));
  }
  if (h === "cond" && args.length === 3) return app("Bool.pick", [type, read(x!, "Bool"), read(y!, type), read(z!, type)]);
  const cmp = /^(?:b2r_compare\.(eq|le|lt)|(eq|le|lt)b)$/.exec(h);
  if (cmp && x && y && args.length === 2) {
    const ix = infer(x), iy = infer(y);
    const t = cmp[1] ? "F32" : ix === "Nat" || iy === "Nat" ? "Nat" : ix ?? iy ?? pickNum(x, y);
    const op = cmp[1] ?? cmp[2]!;
    const a = read(x, t), b = read(y, t);
    const direct = app(`${t}.is_${op}`, [a, b]);
    const flipped = app(`${t}.is_${op === "lt" ? "gt" : "ge"}`, [b, a]);
    const isLit = (e: Expr) => (!e.args.length && /^\d+$/.test(e.head)) || e.head === "b2r_float.canonicalize";
    return op === "eq" ? direct : isLit(x) && !isLit(y) ? choose(flipped, direct, true) : choose(direct, flipped);
  }
  if (x && y && args.length === 2 && arithmetic.has(h) && type === "Nat") {
    const a = read(x, type), b = read(y, type);
    const direct = app(`Nat.${arithmetic.get(h)}`, [a, b]);
    if (h === "*" && b === "2n") return choose(direct, app("Nat.double", [a]));
    return h === "+" && b === "1n" ? choose(direct, `(1n+${a})`) : direct;
  }
  return reject(`unsupported ${h} at ${type}`);
}
