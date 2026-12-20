import { reject, type Signature } from "./source.ts";

export interface FunctionBody extends Signature {
  readonly ir: string;
  readonly params: readonly string[];
  readonly body: string;
}

interface Environment {
  readonly functions: ReadonlyMap<string, FunctionBody>;
  readonly variants: ReadonlyMap<string, readonly string[]>;
  readonly literals: ReadonlyMap<string, string>;
}

interface Expression {
  readonly bend: string;
  readonly spec: string;
  readonly type: string;
}

// Invert the small, fully parenthesized runtime language. Each parse consumes
// the same tokens for both the Bend proof operand and the AnTT equation.
export function decode(fn: FunctionBody, env: Environment): Expression {
  const tokens = fn.body.match(/"(?:[^"\\\n]|\\["\\nrt])*"|\w+|::|=>|&&|\|\||==|\S/gu) ?? [];
  let pos = 0;
  function take(): string {
    return tokens[pos++] ?? reject(`truncated body of ${fn.name}`);
  }
  function requireTokens(text: string) {
    for (const part of text.split(" ")) {
      if (take() !== part) reject(`expected ${part} in ${fn.name}`);
    }
  }
  function literal(text: string): Expression {
    if (!text.startsWith('"')) reject(`expected literal in ${fn.name}`);
    const value: unknown = JSON.parse(text);
    if (typeof value !== "string" || JSON.stringify(value) !== text) reject("noncanonical string");
    const bytes = [...Buffer.from(value)].join(", ");
    const spec = value === "" ? "[]" : env.literals.get(bytes) ?? reject("missing AnTT literal");
    return { bend: text, spec, type: "String" };
  }
  function variable(id: string): Expression {
    const index = fn.params.indexOf(id);
    const type = fn.inputs[index] ?? reject(`unknown variable ${id} in ${fn.name}`);
    return { bend: `p${index}`, spec: id, type };
  }
  function ctor(type: string, id: string): Expression {
    const name = `K.${id}`;
    if (!env.variants.get(type)?.includes(name)) reject(`invalid ${type} variant ${id}`);
    return { bend: `${name}{}`, spec: id, type };
  }
  function binary(a: Expression, op: string, b: Expression): Expression {
    const args = `(${a.bend}, ${b.bend})`;
    const infix = `((${a.spec}) ${op} (${b.spec}))`;
    switch (op) {
      case "&&": return { bend: `Bool.and${args}`, spec: infix, type: "Bool" };
      case "||": return { bend: `Bool.or${args}`, spec: infix, type: "Bool" };
      case "+": return { bend: `Nat.add${args}`, spec: infix, type: "Nat" };
      case "++": return { bend: `String.append${args}`, spec: infix, type: "String" };
      case "<": return { bend: `Nat.is_lt${args}`, spec: `(ltb (${a.spec}) (${b.spec}))`, type: "Bool" };
      case "==": return { bend: `Nat.is_eq${args}`, spec: `(eqb (${a.spec}) (${b.spec}))`, type: "Bool" };
      default: return reject(`unsupported operator ${op}`);
    }
  }
  function pick(c: Expression, yes: Expression, no: Expression): Expression {
    return {
      type: yes.type,
      bend: `Bool.pick(${yes.type}, ${c.bend}, ${yes.bend}, ${no.bend})`,
      spec: `(cond (${c.spec}) (${yes.spec}) (${no.spec}))`,
    };
  }
  function match(): Expression {
    const subject = expr();
    requireTokens("{");
    const options = env.variants.get(subject.type) ?? reject(`cannot match ${subject.type}`);
    const arms = new Map<string, Expression>();
    const specs: string[] = [];
    while (tokens[pos] !== "}") {
      let name: string;
      let label: string;
      if (subject.type === "Bool") {
        label = take();
        name = label === "true" ? "True" : label === "false" ? "False" : reject("invalid Bool arm");
      } else {
        requireTokens(`${subject.type.slice(2)} ::`);
        label = take();
        name = `K.${label}`;
      }
      if (arms.has(name) || !options.includes(name)) reject(`unexpected arm ${name}`);
      requireTokens("=>");
      const body = expr();
      arms.set(name, body);
      specs.push(`${label} ↦ ${body.spec}`);
      requireTokens(",");
    }
    requireTokens("}");
    if (arms.size !== options.length) reject(`missing arm in ${fn.name}`);
    const t = arms.get("True");
    const f = arms.get("False");
    const bend = t && f ? pick(subject, t, f).bend :
      `match ${subject.bend}:` + [...arms].map(([k, v]) => `\n    case ${k}{}:\n      ${v.bend}`).join("");
    return { bend, spec: `(elim (${subject.spec}) [ ${specs.join(" | ")} ])`, type: fn.result };
  }
  function expr(): Expression {
    const id = take();
    switch (id) {
      case "true": return { bend: "True{}", spec: id, type: "Bool" };
      case "false": return { bend: "False{}", spec: id, type: "Bool" };
      case "match": return match();
      case "if": {
        const c = expr();
        requireTokens("{");
        const yes = expr();
        requireTokens("} else {");
        const no = expr();
        requireTokens("}");
        return pick(c, yes, no);
      }
      case "(": {
        if (tokens[pos] === "!") {
          take();
          const a = expr();
          requireTokens(")");
          return { bend: `Bool.not(${a.bend})`, spec: `(not (${a.spec}))`, type: "Bool" };
        }
        const result = binary(expr(), take(), expr());
        requireTokens(")");
        return result;
      }
      case "String": {
        requireTokens(":: from (");
        const arg = take();
        const value = arg.startsWith('"') ? literal(arg) : variable(arg);
        requireTokens(")");
        if (value.type !== "String") reject("invalid string conversion");
        return value;
      }
      case "{": {
        if (fn.params.includes("s")) reject("append shadows a parameter");
        requireTokens("let mut s =");
        const a = expr();
        requireTokens(". clone ( ) ; s . push_str (");
        const b = expr();
        requireTokens(". as_str ( ) ) ; s }");
        return binary(a, "++", b);
      }
    }
    if (/^(0|[1-9]\d*)u64$/.test(id)) {
      const n = id.slice(0, -3);
      return { bend: `${n}n`, spec: n, type: "Nat" };
    }
    if (id.startsWith('"')) return literal(id);
    if (tokens[pos] === "::") {
      take();
      return ctor(`K.${id}`, take());
    }
    if (tokens[pos] !== "(") return variable(id);
    const callee = env.functions.get(id) ?? reject(`unknown scalar call ${id}`);
    if (fn.params.includes(id)) reject(`shadowed callee ${id}`);
    requireTokens("(");
    const args = callee.inputs.map((_, i) => {
      if (i) requireTokens(",");
      return expr();
    });
    requireTokens(")");
    return {
      type: callee.result,
      bend: `${callee.ir}(${args.map(a => a.bend).join(", ")})`,
      spec: `(${id}${args.map(a => ` (${a.spec})`).join("")})`,
    };
  }
  const result = expr();
  if (pos !== tokens.length || result.type !== fn.result) reject(`unexpected body of ${fn.name}`);
  return result;
}
