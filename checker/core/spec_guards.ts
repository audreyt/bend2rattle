import { FallbackReason, hasEl, quote, renderTree, type Tree } from "./spec_common.ts";

// A guard compares a Nat with 2^64, so its meaning converts that Nat to Bin.
// Nat.mul recurses on its first operand: (65 + p) * 256 shows 65 * 256
// successors before Bend reaches p. `{==}` turns each into a bin_inc and
// normalizes the rest again below it, so the check is quadratic in them.
// State such a Nat on binary operands instead, and prove the guard node by
// node. The lemmas keep every operand abstract, so nothing counts down.
const SUCCESSORS = 1_024;

/** The successors that Bend finds in a Nat before a variable stops it. */
interface Lead {
  readonly n: number;
  readonly closed: boolean;
}

export interface GuardExpr {
  code: string;
  isBin: boolean;
  ty?: string;
  lead?: Lead;
  /** For a Nat that is stated as `B.bin_to_nat(bits)`. */
  bits?: string;
}

const STUCK: Lead = { n: 0, closed: false };

function leading(op: string, { n: a, closed }: Lead, { n: b, closed: shut }: Lead): Lead {
  const all = closed && shut;
  switch (op) {
    case "+": return { n: closed ? a + b : a, closed: all };
    case "-": return { n: shut ? Math.max(a - b, 0) : 0, closed: all };
    case "*": return { n: a && (shut ? a * b : b), closed: all };
    case "/": return { n: all && b ? Math.floor(a / b) : 0, closed: all };
    case "%": return { n: all && b ? a % b : all ? a : 0, closed: all };
    default: return STUCK;
  }
}

const bitsOf = (e: GuardExpr) => e.bits ?? `B.nat_to_bin(${e.code})`;

/** Arithmetic on two Nats, on binary operands if Bend would count too far. */
export function natArithmetic(op: string, [natOp, binOp]: readonly [string, string], x: GuardExpr, y: GuardExpr): GuardExpr {
  const lead = leading(op, x.lead ?? STUCK, y.lead ?? STUCK);
  if (lead.n <= SUCCESSORS) return { code: `${natOp}(${x.code}, ${y.code})`, isBin: false, ty: "Nat", lead };
  const bits = `${binOp}(${bitsOf(x)}, ${bitsOf(y)})`;
  return { code: `B.bin_to_nat(${bits})`, isBin: false, ty: "Nat", lead, bits };
}

const EVAL = "eval(x, env, Nil{})";
const arithmetic = ([op, name]: readonly [string, string]) => {
  const goal = (value: string) => `{eval(Op{"${op}", x, y}, env, Nil{}) == Ok{Num{}, ${value}} : Val}`;
  const [p, q, bits] = ["B.bin_to_nat(p)", "B.bin_to_nat(q)", `B.bin_to_nat(B.bin_${name}(p, q))`];
  return `def guard_${name}(+env: List<&2, Bind>, +x: T, +y: T, +a: Nat, +b: Nat, +p: B.Bin, +q: B.Bin,
  hx: {${EVAL} == Ok{Num{}, a} : Val}, hy: {eval(y, env, Nil{}) == Ok{Num{}, b} : Val},
  ha: {${p} == a : Nat}, hb: {${q} == b : Nat}) -> ${goal(bits)}:
  %sym(Nat, ${bits}, Nat.${name}(${p}, ${q}), BL.bin_to_nat_${name}(p, q)) : ${goal("_")}
  %sym(Nat, ${p}, a, ha) : ${goal(`Nat.${name}(_, ${q})`)}
  %sym(Nat, ${q}, b, hb) : ${goal(`Nat.${name}(a, _)`)}
  guard_op("${op}", env, x, y, Ok{Num{}, a}, Ok{Num{}, b}, Ok{Num{}, Nat.${name}(a, b)}, hx, hy, {==})
`;
};

const NAMES: Readonly<Record<string, string>> = { "+": "add", "-": "sub", "*": "mul", "/": "div", "%": "mod" };

const application = (node: string) => `def guard_${node}(+env: List<&2, Bind>, +f: T, +x: T, +xs: List<&2, Val>, +t: Ty, +a: El(t), +v: Val,
  hx: {${EVAL} == Ok{t, a} : Val}, hf: {eval(f, env, Ok{t, a} <> xs) == v : Val}) -> {eval(${node}{f, x}, env, xs) == v : Val}:
  %sym(Val, ${EVAL}, Ok{t, a}, hx) : {strict(_, b2r_v => eval_m(f, env, EvExpr{b2r_v <> xs})) == v : Val}
  hf
`;

/** Each rule of eval, for operands that have a proof already. They need `BL`. */
export const GUARD_LEMMAS = [
  `def guard_Pa(+env: List<&2, Bind>, +x: T, +xs: List<&2, Val>, +v: Val, h: {eval(x, env, xs) == v : Val}) -> {eval(Pa{x}, env, xs) == v : Val}:
  h
`,
  application("Ap"),
  application("ApNl"),
  `def guard_Le(+env: List<&2, Bind>, +k: String, +ty: Maybe<&2, String>, +x: T, +u: T, +t: Ty, +a: El(t), +v: Val,
  hx: {${EVAL} == Ok{t, a} : Val}, hu: {eval(u, Bind{k, Ok{t, a}} <> env, Nil{}) == v : Val}) -> {eval(Le{k, ty, x, u}, env, Nil{}) == v : Val}:
  %sym(Val, ${EVAL}, Ok{t, a}, hx) : {strict(_, b2r_v => eval_m(u, Bind{k, b2r_v} <> env, EvExpr{Nil{}})) == v : Val}
  hu
`,
  `def guard_op(+o: String, +env: List<&2, Bind>, +x: T, +y: T, +a: Val, +b: Val, +v: Val,
  hx: {${EVAL} == a : Val}, hy: {eval(y, env, Nil{}) == b : Val}, h: {op(o, a, b) == v : Val}) -> {eval(Op{o, x, y}, env, Nil{}) == v : Val}:
  %sym(Val, ${EVAL}, a, hx) : {op(o, _, eval(y, env, Nil{})) == v : Val}
  %sym(Val, eval(y, env, Nil{}), b, hy) : {op(o, a, _) == v : Val}
  h
`,
  ...Object.entries(NAMES).map(arithmetic),
].join("\n");

type Lets = ReadonlyMap<string, GuardExpr>;

export interface GuardContext {
  readonly render: (t: Tree, lets: Lets) => GuardExpr;
  readonly codeOf: (type: string) => string | undefined;
}

/**
 * The value of a guard body on binary operands, with a proof that `eval` gives
 * it. Undefined if `{==}` is cheap, or for an elim that no pattern has opened.
 */
export function binaryGuard(body: Tree, bindings: readonly string[], { render, codeOf }: GuardContext): { code: string; proof: string } | undefined {
  const isBinary = (t: Tree, lets: Lets): boolean => {
    switch (t.k) {
      case "Pa": return isBinary(t.t, lets);
      case "Op": return render(t, lets).bits !== undefined || isBinary(t.x, lets) || isBinary(t.y, lets);
      case "Ap":
      case "ApNl": return isBinary(t.f, lets) || isBinary(t.x, lets);
      case "Le": return isBinary(t.x, lets) || isBinary(t.t, new Map(lets).set(t.v, render(t.x, lets)));
      default: return false;
    }
  };
  if (hasEl(body) || !isBinary(body, new Map())) return;

  const typed = (e: GuardExpr) => {
    const code = e.isBin ? "Big" : codeOf(e.ty ?? "") ?? (() => { throw new FallbackReason("a guard value without a type in the table"); })();
    return `${code}{}, ${e.code}`;
  };
  const list = (xs: readonly string[]) => `[${xs.join(", ")}]`;
  const decoded = (e: GuardExpr) => (e.bits ? "{==}" : `BL.bin_to_nat_nat_to_bin(${e.code})`);

  const prove = (t: Tree, env: readonly string[], lets: Lets): string => {
    if (!isBinary(t, lets)) return "{==}";
    const e = render(t, lets);
    const value = `Ok{${typed(e)}}`;
    const spine = (f: Tree, xs: readonly string[]): string => {
      if (f.k === "Pa") return `guard_Pa(${list(env)}, ${renderTree(f.t)}, ${list(xs)}, ${value}, ${spine(f.t, xs)})`;
      if (f.k !== "Ap" && f.k !== "ApNl") return "{==}";
      const x = typed(render(f.x, lets));
      return `guard_${f.k}(${list(env)}, ${renderTree(f.f)}, ${renderTree(f.x)}, ${list(xs)}, ${x}, ${value}, ${prove(f.x, env, lets)}, ${spine(f.f, [`Ok{${x}}`, ...xs])})`;
    };
    switch (t.k) {
      case "Pa": return `guard_Pa(${list(env)}, ${renderTree(t.t)}, Nil{}, ${value}, ${prove(t.t, env, lets)})`;
      case "Le": {
        const x = render(t.x, lets);
        const type = t.ty === null ? "None{}" : `Some{${quote(t.ty)}}`;
        return `guard_Le(${list(env)}, ${quote(t.v)}, ${type}, ${renderTree(t.x)}, ${renderTree(t.t)}, ${typed(x)}, ${value}, ${prove(t.x, env, lets)}, ${
          prove(t.t, [`Bind{${quote(t.v)}, Ok{${typed(x)}}}`, ...env], new Map(lets).set(t.v, x))})`;
      }
      case "Op": {
        const [x, y] = [render(t.x, lets), render(t.y, lets)];
        const operands = `${list(env)}, ${renderTree(t.x)}, ${renderTree(t.y)}`;
        const proofs = `${prove(t.x, env, lets)}, ${prove(t.y, env, lets)}`;
        return e.bits
          ? `guard_${NAMES[t.o]}(${operands}, ${x.code}, ${y.code}, ${bitsOf(x)}, ${bitsOf(y)}, ${proofs}, ${decoded(x)}, ${decoded(y)})`
          : `guard_op(${quote(t.o)}, ${operands}, Ok{${typed(x)}}, Ok{${typed(y)}}, ${value}, ${proofs}, {==})`;
      }
      default: return spine(t, []);
    }
  };
  return { code: render(body, new Map()).code, proof: prove(body, bindings, new Map()) };
}
