// not Bend: b2r's proof generator proposes the two headers checked by Bend.
import { qualifyInstance, type Instance, type Sep } from "./law_instances.ts";
import { FallbackReason, quote } from "./spec_common.ts";
import { reject } from "../source.ts";

export type BT =
  | { readonly tag: "BVar" | "BNat" | "BWord" | "BStr" | "BQuoted" | "BChar"; readonly s: string }
  | { readonly tag: "BSucc"; readonly x: BT }
  | { readonly tag: "BCons" | "BAppend"; readonly h: BT; readonly s1: Sep; readonly s2: Sep; readonly t: BT }
  | { readonly tag: "BParen"; readonly pre: Sep; readonly x: BT; readonly post: Sep }
  | { readonly tag: "BLet"; readonly name: string; readonly value: BT; readonly gap: Sep; readonly body: BT }
  | { readonly tag: "BCon"; readonly name: string; readonly args: BT }
  | { readonly tag: "BCall"; readonly name: string; readonly inst: Instance; readonly args: BT }
  | { readonly tag: "BList"; readonly items: BT }
  | { readonly tag: "BTNil" }
  | { readonly tag: "BTOne"; readonly pre: Sep; readonly x: BT }
  | { readonly tag: "BTMore"; readonly pre: Sep; readonly x: BT; readonly rest: BT };

export type BProp =
  | { readonly tag: "BPLet"; readonly name: string; readonly value: BT; readonly body: BProp }
  | { readonly tag: "BPEq" | "BPNe"; readonly s0: Sep; readonly l: BT; readonly s1: Sep; readonly s2: Sep; readonly r: BT; readonly s3: Sep; readonly s4: Sep; readonly ty: string; readonly s5: Sep }
  | { readonly tag: "BPAnd" | "BPOrBar"; readonly a: BProp; readonly s1: Sep; readonly s2: Sep; readonly b: BProp }
  | { readonly tag: "BPOrCall"; readonly a: BProp; readonly s1: Sep; readonly b: BProp }
  | { readonly tag: "BPPred"; readonly name: string; readonly args: BT };

interface Step {
  readonly forward: string;
  readonly backward: string;
  readonly args: string;
  readonly motive: string;
}
interface Part {
  readonly source: string;
  readonly model: string;
  readonly steps: readonly Step[];
}

export const unchanged = (text: string): Part => ({ source: text, model: text, steps: [] });

// Compose contexts left to right. Each cast changes exactly one occurrence:
// its left neighbours are already translated, its right neighbours are not.
function join(...parts: readonly (Part | string)[]): Part {
  return parts.reduce<Part>((l, part) => {
    const r = typeof part === "string" ? unchanged(part) : part;
    return {
      source: l.source + r.source,
      model: l.model + r.model,
      steps: [
        ...l.steps.map((s) => ({ ...s, motive: s.motive + r.source })),
        ...r.steps.map((s) => ({ ...s, motive: l.model + s.motive })),
      ],
    };
  }, unchanged(""));
}

interface Context {
  readonly names: ReadonlySet<string>;
  readonly indexed: ReadonlyMap<string, { readonly target: string; readonly representative: string }>;
  readonly variable: (name: string, operand: boolean) => string;
  readonly type: (name: string) => string;
  readonly ctor: (name: string) => string;
  readonly call: (name: string) => string;
}

function numeral(t: BT): boolean {
  return t.tag === "BNat" || (t.tag === "BSucc" && numeral(t.x));
}

// Propose only proof terms. Bend checks their types in both directions
// against the interpreted tree and the original (unmodified) law header.
export function proposition(ctx: Context, prop: BProp): Part {
  let hole = "b2r_pivot";
  while (ctx.names.has(hole)) hole += "_";
  // Preserve the binding in both headers, including when the whole
  // proposition is a closed let used as the type of `given`. A cast
  // mentioning a local cannot be lifted out through this binder.
  const local = (name: string, value: Part, body: Part): Part => {
    if (ctx.names.has(name) || value.steps.length || body.steps.length) {
      throw new FallbackReason(`shadowing or scoped rewrite in law local ${name}`);
    }
    return join(`(+${name} = `, value, "; ", body, ")");
  };
  const term = (t: BT, operand = false): Part => {
    const child = (x: BT) => term(x, operand);
    switch (t.tag) {
      case "BVar": return unchanged(ctx.variable(t.s, operand));
      case "BNat": return unchanged(`${t.s}n`);
      case "BStr": return unchanged(quote(t.s));
      case "BWord": case "BQuoted": case "BChar": return unchanged(t.s);
      case "BSucc": {
        const x = term(t.x, true);
        const literal = join("1n+", x);
        if (numeral(t.x)) return literal;
        return {
          source: literal.source, model: `Nat.add(${x.model}, 1n)`,
          steps: [...literal.steps, { forward: "cast_succ_to_add", backward: "cast_add_to_succ", args: x.model, motive: hole }],
        };
      }
      case "BCons": return join("(", child(t.h), " <> ", child(t.t), ")");
      case "BAppend": return join("String.append(", child(t.h), ", ", child(t.t), ")");
      case "BParen": return child(t.x);
      case "BLet": return local(t.name, child(t.value), child(t.body));
      case "BCon": return join(`${ctx.ctor(t.name)}{`, child(t.args), "}");
      case "BCall": {
        const name = ctx.call(t.name);
        if (t.inst.tag === "ErasedNames" || t.inst.tag === "ErasedRefl") {
          const entry = ctx.indexed.get(`${t.name}#-`) ?? reject(`missing indexed operation ${t.name}`);
          const prefix = qualifyInstance(t.inst, ctx.type);
          const args = term(t.args, true);
          // First transport the live operands under the original prefix.
          // Only the final step replaces that prefix by the table's witness.
          const call = join(`${name}(${prefix}`, args, ")");
          return {
            source: call.source, model: `${name}(${entry.representative}${args.model})`,
            steps: [...call.steps, {
              forward: `index_to_model_${entry.target}`, backward: `index_to_source_${entry.target}`,
              args: prefix + args.model, motive: hole,
            }],
          };
        }
        if (name !== "Nat.is_ge" && name !== "Nat.is_gt") return join(`${name}(${qualifyInstance(t.inst, ctx.type)}`, child(t.args), ")");
        if (t.args.tag !== "BTMore" || t.args.rest.tag !== "BTOne") reject(`wrong ${name} arity`);
        const a = term(t.args.x, true), b = term(t.args.rest.x, true);
        // Transport the operands first. The comparison lemma then sees their
        // model forms, even when a successor itself contains a comparison.
        const cmp = join(`${name}(`, a, ", ", b, ")");
        const strict = name === "Nat.is_gt";
        const model = `${strict ? "Nat.is_lt" : "Nat.is_le"}(${b.model}, ${a.model})`;
        const eq = `${strict ? "BL.nat_is_gt_lt" : "ge_eq_le"}(${a.model}, ${b.model})`;
        return {
          source: cmp.source, model,
          steps: [...cmp.steps, {
            forward: "cast_cmp", backward: "cast_cmp_back", args: `${cmp.model}, ${model}, ${eq}`, motive: hole,
          }],
        };
      }
      case "BList": return join("[", child(t.items), "]");
      case "BTNil": return unchanged("");
      case "BTOne": return child(t.x);
      case "BTMore": return join(child(t.x), ", ", child(t.rest));
    }
  };
  const claim = (p: BProp): Part => {
    switch (p.tag) {
      case "BPLet": return local(p.name, term(p.value), claim(p.body));
      case "BPEq": case "BPNe": return join("{", term(p.l), p.tag === "BPEq" ? " == " : " != ", term(p.r), ` : ${ctx.type(p.ty)}}`);
      case "BPAnd": return join("Pair(", claim(p.a), ", ", claim(p.b), ")");
      case "BPOrBar": case "BPOrCall": return join("Or(", claim(p.a), ", ", claim(p.b), ")");
      case "BPPred": return join(`${ctx.call(p.name)}(`, term(p.args), ")");
    }
  };
  const result = claim(prop);
  return { ...result, steps: result.steps.map((s) => ({ ...s, motive: `${hole} => ${s.motive}` })) };
}

interface Binder {
  readonly q: string;
  readonly name: string;
  readonly ty: Part;
  readonly shared: boolean;
  readonly elem?: string;
}

interface Statement {
  readonly binders: readonly Binder[];
  readonly goal: Part;
}

type Side = "source" | "model";

// The model telescope uses ordinary binders for both linear and shared
// values. The source telescope must keep the exact original quantities.
function arrowFrom(law: Statement, side: Side, start: number): string {
  const suffix = law.binders.slice(start).map((b) => {
    const q = side === "model" && b.q === "+" ? "" : b.q;
    const ty = b.ty[side];
    return `@${q}${b.name}: ${/->| & | \| /.test(ty) ? `(${ty})` : ty}`;
  });
  return [...suffix, law.goal[side]].join(" -> ");
}

function forward(p: Part, proof: string) {
  return p.steps.reduce((h, s) => `${s.forward}(${s.args}, ${s.motive}, ${h})`, proof);
}
function backward(p: Part, proof: string) {
  return p.steps.reduceRight((h, s) => `${s.backward}(${s.args}, ${s.motive}, ${h})`, proof);
}

export function groundLaw(name: string, qs: string, render: (variable: Context["variable"]) => Statement) {
  const operands = new Set<string>();
  const values = new Map<string, string>();
  const variable = (s: string, operand = false) => {
    if (operand) operands.add(s);
    return values.get(s) ?? s;
  };
  const law = render(variable);
  // Each elimination abstracts over the rest of the telescope, including
  // hypotheses mentioning this list. Re-render only BVar nodes in its scope.
  const lifts = new Map<string, (side: Side, body: string) => string>();
  let inner = law;
  for (const [i, b] of law.binders.entries()) {
    if (!operands.has(b.name) || b.shared) continue;
    if (!b.elem || b.q !== "") throw new FallbackReason(`linear rewrite operand ${b.name}`);
    const before = inner;
    lifts.set(b.name, (side, body) =>
      `on_linear(${b.elem}, ${b.name}, ${b.name} => ${arrowFrom(before, side, i + 1)}, ${b.name} => ${body})`);
    values.set(b.name, `as_linear(${b.elem}, ${b.name})`);
    inner = render(variable);
  }
  const { binders, goal } = inner;
  const params = binders.map((b) => b.name);
  const args = params.length ? `, ${params.join(", ")}` : "";
  const helperLines = (side: Side) => binders.map((b) => {
    if (lifts.has(b.name)) return `  for +${b.name}: List<&2, ${b.elem}>\n`;
    return `  for ${b.shared ? "+" : b.q}${b.name}: ${b.ty[side]}\n`;
  }).join("");
  const arrow = arrowFrom(law, "source", 0);
  const header = law.binders.map((b) => `  for ${b.q}${b.name}: ${b.ty.source}\n`).join("") + `  ${law.goal.source}\n`;
  const rt = `says_rt(real_ops(), rt_${name}(), ${qs}, `;
  const proved = `  for proved: ${rt}True{})\n`;
  const given = `  for given: ${arrow}\n`;
  const intro = (side: Side, proof: string) => params.reduceRight((rest, x) =>
    `${x} => ${lifts.get(x)?.(side, rest) ?? rest}`, proof);
  const cast = goal.steps.length > 0 || binders.some((b) => b.ty.steps.length > 0);
  const fromArgs = binders.map((b) => `, ${forward(b.ty, variable(b.name))}`).join("");
  const toArgs = binders.map((b) => backward(b.ty, variable(b.name)));
  const fromBody = backward(goal, `from_rattle_${name}(real_ops(), proved${fromArgs})`);
  const toBody = forward(goal, toArgs.length ? `given(${toArgs.join(", ")})` : "given");
  // Leave all domain limits, tuple unpacking and binder order to the same
  // parametric adapters as an ordinary law. Only transport the source side.
  const helpers = cast ? `law real_from_rattle_${name}_go:
${proved}${helperLines("source")}  ${goal.source}
def real_from_rattle_${name}_go(proved${args}):
  ${fromBody}

law real_to_rattle_${name}_go:
${given}${helperLines("model")}  ${goal.model}
def real_to_rattle_${name}_go(given${args}):
  ${toBody}

` : "";
  const from = cast ? `real_from_rattle_${name}_go(proved${args})` : fromBody;
  const body = `${helpers}law real_from_rattle_${name}:
${proved}${header}def real_from_rattle_${name}(proved${lifts.size ? "" : args}):
  ${lifts.size ? intro("source", from) : from}

law real_to_rattle_${name}:
${given}  ${rt}False{})
def real_to_rattle_${name}(given):
  to_rattle_${name}(real_ops(), ${intro("model", cast ? `real_to_rattle_${name}_go(given${args})` : toBody)})
`;
  return { header, arrow, body };
}
