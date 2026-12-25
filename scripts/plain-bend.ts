// Turn a generated kernel back into Bend, to run it next to the program it came
// from. This reads the text of the kernel and nothing else. So a mistake of the
// translator is still there afterwards, and the two programs disagree.
import { plainRust } from "../src/plain-rust.ts";

/** A type by its Rust name, without the box around it. */
type Type = string;

type Pattern =
  | { readonly k: "any" }
  | { readonly k: "name"; readonly name: string }
  | { readonly k: "bool"; readonly value: boolean }
  | { readonly k: "tuple"; readonly of: readonly Pattern[] }
  | { readonly k: "ctor"; readonly ctor: string; readonly of: readonly Pattern[]; readonly fields?: readonly string[] };

type Expr =
  | { readonly k: "name"; readonly name: string }
  | { readonly k: "number"; readonly value: bigint; readonly type: Type | undefined }
  | { readonly k: "bool"; readonly value: boolean }
  | { readonly k: "tuple" | "op" | "call" | "method"; readonly name: string; readonly of: readonly Expr[] }
  | { readonly k: "ctor"; readonly ctor: string; readonly of: readonly Expr[]; readonly fields?: readonly string[] }
  | { readonly k: "cast"; readonly on: Expr; readonly type: Type }
  | { readonly k: "field"; readonly on: Expr; readonly name: string }
  | { readonly k: "match"; readonly on: Expr; readonly arms: readonly Arm[] }
  | { readonly k: "let"; readonly pattern: Pattern; readonly value: Expr; readonly then: Expr }
  | { readonly k: "unreachable" };

interface Arm { readonly pattern: Pattern; readonly then: Expr }
interface Field { readonly name: string; readonly type: Type }
interface Ctor { readonly name: string; readonly type: Type; readonly fields: readonly Field[] }
interface Fn { readonly name: string; readonly params: readonly Field[]; readonly returns: Type; readonly body: Expr }

export class NotPlain extends Error {}

const TOKEN = /\s+|\/\/[^\n]*|#!?\[[^\]]*\]|([A-Za-z_]\w*(?:!(?=\())?|\d+(?:u64|u32)?|::|=>|->|==|!=|<=|>=|&&|\|\||<<|>>|[-+*/%&|^!<>=.,;:(){}])/y;

/** From the weakest to the strongest, as in Rust. */
const LEVELS = [["||"], ["&&"], ["==", "!=", "<", ">", "<=", ">="], ["|"], ["^"], ["&"], ["<<", ">>"], ["+", "-"], ["*", "/", "%"]];

class Reader {
  private readonly tokens: string[] = [];
  private at = 0;

  constructor(text: string) {
    TOKEN.lastIndex = 0;
    while (TOKEN.lastIndex < text.length) {
      const from = TOKEN.lastIndex;
      const found = TOKEN.exec(text);
      if (!found) throw new NotPlain(`cannot read ${JSON.stringify(text.slice(from, from + 40))}`);
      if (found[1]) this.tokens.push(found[1]);
    }
  }

  items(): { readonly ctors: Map<string, Ctor>; readonly types: Map<Type, Ctor[]>; readonly fns: Map<string, Fn> } {
    const ctors = new Map<string, Ctor>();
    const types = new Map<Type, Ctor[]>();
    const fns = new Map<string, Fn>();
    while (this.at < this.tokens.length) {
      this.skip("pub");
      const word = this.next();
      if (word === "use") while (this.next() !== ";");
      else if (word === "impl" || word === "trait") this.skipBody();
      else if (word === "fn") {
        const fn = this.fn();
        fns.set(fn.name, fn);
      } else if (word === "struct") {
        const type = this.next();
        this.expect("{");
        const ctor = { name: type, type, fields: this.list("}", () => this.field()) };
        ctors.set(type, ctor);
        types.set(type, [ctor]);
      } else if (word === "enum") {
        const type = this.next();
        this.expect("{");
        const all = this.list("}", (): Ctor => {
          const name = this.next();
          const parts = this.skip("(") ? this.list(")", () => this.type()) : [];
          return { name, type, fields: parts.map((t, n) => ({ name: `f${n}`, type: t })) };
        });
        types.set(type, all);
        for (const ctor of all) ctors.set(`${type}::${ctor.name}`, ctor);
      } else throw new NotPlain(`unknown item '${word}'`);
    }
    return { ctors, types, fns };
  }

  private next(): string {
    const token = this.tokens[this.at++];
    if (token === undefined) throw new NotPlain("the kernel ends too early");
    return token;
  }

  private skip(token: string): boolean {
    if (this.tokens[this.at] !== token) return false;
    this.at++;
    return true;
  }

  private expect(token: string): void {
    const found = this.next();
    if (found !== token) throw new NotPlain(`expected '${token}' but found '${found}'`);
  }

  private list<T>(end: string, read: () => T): T[] {
    const all: T[] = [];
    while (!this.skip(end)) {
      all.push(read());
      if (!this.skip(",")) {
        this.expect(end);
        break;
      }
    }
    return all;
  }

  private skipBody(): void {
    while (this.next() !== "{");
    for (let depth = 1; depth > 0;) {
      const token = this.next();
      depth += token === "{" ? 1 : token === "}" ? -1 : 0;
    }
  }

  private type(): Type {
    const name = this.next();
    if (name !== "Box") return name;
    this.expect("<");
    const inner = this.type();
    this.expect(">");
    return inner;
  }

  private field(): Field {
    this.skip("pub");
    const name = this.next();
    this.expect(":");
    return { name, type: this.type() };
  }

  private fn(): Fn {
    const name = this.next();
    this.expect("(");
    const params = this.list(")", () => this.field());
    this.expect("->");
    const returns = this.type();
    this.expect("{");
    return { name, params, returns, body: this.block() };
  }

  /** The rest of a block, after its opening brace. */
  private block(): Expr {
    if (this.skip("let")) {
      const pattern = this.pattern();
      this.expect("=");
      const value = this.expr();
      this.expect(";");
      return { k: "let", pattern, value, then: this.block() };
    }
    const value = this.expr();
    this.expect("}");
    return value;
  }

  private pattern(): Pattern {
    if (this.skip("(")) return { k: "tuple", of: this.list(")", () => this.pattern()) };
    const word = this.next();
    if (word === "_") return { k: "any" };
    if (word === "true" || word === "false") return { k: "bool", value: word === "true" };
    if (/^[a-z]/.test(word)) return { k: "name", name: word };
    if (!/^[A-Z]/.test(word)) throw new NotPlain(`unknown pattern '${word}'`);
    if (this.skip("::")) {
      const ctor = `${word}::${this.next()}`;
      return { k: "ctor", ctor, of: this.skip("(") ? this.list(")", () => this.pattern()) : [] };
    }
    this.expect("{");
    const parts = this.list("}", () => {
      const name = this.next();
      return { name, pattern: this.skip(":") ? this.pattern() : { k: "name", name } satisfies Pattern };
    });
    return { k: "ctor", ctor: word, of: parts.map((p) => p.pattern), fields: parts.map((p) => p.name) };
  }

  /** Before the brace of an 'if' or a 'match', a name is not the start of a struct. */
  private expr(level = 0, open = true): Expr {
    const ops = LEVELS[level];
    if (!ops) return this.cast(open);
    let left = this.expr(level + 1, open);
    for (let op = this.tokens[this.at]; op !== undefined && ops.includes(op); op = this.tokens[this.at]) {
      this.at++;
      left = { k: "op", name: op, of: [left, this.expr(level + 1, open)] };
    }
    return left;
  }

  private cast(open: boolean): Expr {
    let on = this.unary(open);
    while (this.skip("as")) on = { k: "cast", on, type: this.type() };
    return on;
  }

  private unary(open: boolean): Expr {
    // Bend has no boxes and no borrows.
    if (this.skip("*") || this.skip("&")) return this.unary(open);
    if (this.skip("!")) return { k: "op", name: "!", of: [this.unary(open)] };
    let on = this.primary(open);
    while (this.skip(".")) {
      const name = this.next();
      on = this.skip("(") ? { k: "method", name, of: [on, ...this.list(")", () => this.expr())] } : { k: "field", on, name };
    }
    return on;
  }

  private primary(open: boolean): Expr {
    const word = this.next();
    if (/^\d/.test(word)) {
      const [, digits, type] = /^(\d+)(\w*)$/.exec(word)!;
      return { k: "number", value: BigInt(digits!), type: type || undefined };
    }
    if (word === "true" || word === "false") return { k: "bool", value: word === "true" };
    if (word === "{") return this.block();
    if (word === "(") {
      const parts = this.list(")", () => this.expr());
      return parts.length === 1 ? parts[0]! : { k: "tuple", name: "", of: parts };
    }
    if (word === "if") return this.choice();
    if (word === "match") {
      const on = this.expr(0, false);
      this.expect("{");
      const arms: Arm[] = [];
      while (!this.skip("}")) {
        const pattern = this.pattern();
        this.expect("=>");
        arms.push({ pattern, then: this.expr() });
        this.skip(",");
      }
      return { k: "match", on, arms };
    }
    if (word === "unreachable!") {
      this.expect("(");
      this.expect(")");
      return { k: "unreachable" };
    }
    if (word === "Box") {
      for (const token of ["::", "new", "("]) this.expect(token);
      return this.list(")", () => this.expr())[0]!;
    }
    if (word === "u64") {
      for (const token of ["::", "from", "("]) this.expect(token);
      return { k: "cast", on: this.list(")", () => this.expr())[0]!, type: word };
    }
    if (/^[A-Z]/.test(word)) {
      if (this.skip("::")) {
        const ctor = `${word}::${this.next()}`;
        return { k: "ctor", ctor, of: this.skip("(") ? this.list(")", () => this.expr()) : [] };
      }
      if (!open || !this.skip("{")) throw new NotPlain(`unknown name '${word}'`);
      const parts = this.list("}", () => {
        const name = this.next();
        return { name, value: this.skip(":") ? this.expr() : { k: "name", name } satisfies Expr };
      });
      return { k: "ctor", ctor: word, of: parts.map((p) => p.value), fields: parts.map((p) => p.name) };
    }
    if (!/^[a-z]\w*$/.test(word)) throw new NotPlain(`unknown expression '${word}'`);
    return this.skip("(") ? { k: "call", name: word, of: this.list(")", () => this.expr()) } : { k: "name", name: word };
  }

  private choice(): Expr {
    const on = this.expr(0, false);
    this.expect("{");
    const yes = this.block();
    this.expect("else");
    const no = this.skip("if") ? this.choice() : (this.expect("{"), this.block());
    return { k: "match", on, arms: [{ pattern: { k: "bool", value: true }, then: yes }, { pattern: { k: "bool", value: false }, then: no }] };
  }
}

const NATIVE = new Map([["bool", "Bool"], ["u64", "Nat"], ["u32", "U32"]]);
const COMPARE: Readonly<Record<string, string>> = { "==": "is_eq", "!=": "is_ne", "<": "is_lt", "<=": "is_le", ">": "is_gt", ">=": "is_ge" };
const NAT: Readonly<Record<string, string>> = { "+": "add", "-": "sub", "*": "mul", "/": "div", "%": "mod" };
// Rust stops when a plain sum of two u32 is too large. The translator never writes one.
const U32: Readonly<Record<string, string>> = { "/": "div", "%": "mod", "&": "and", "|": "or", "^": "xor" };
const WRAPPING: Readonly<Record<string, string>> = { wrapping_add: "add", wrapping_sub: "sub", wrapping_mul: "mul" };

/** The name in the Bend that comes back. Base has its own `SNil`, `Text` and so on. */
export const backName = (name: string): string => `R${name}`;

type Env = ReadonlyMap<string, Field>;

class Writer {
  private readonly out: string[] = [];
  private current = "";
  private count = 0;

  constructor(private readonly kernel: ReturnType<Reader["items"]>) {}

  write(): string {
    const { types, fns } = this.kernel;
    for (const [name, ctors] of types) {
      this.out.push(`type ${backName(name)} is Data:\n${ctors.map((c) => `  ${backName(c.name)}{${c.fields.map((f, n) => `f${n}: ${this.type(f.type)}`).join(", ")}}\n`).join("")}`);
    }
    for (const fn of fns.values()) {
      this.current = fn.name;
      this.count = 0;
      const env = new Map(fn.params.map((p) => [p.name, this.fresh(p.type)]));
      this.def(fn.name, [...env.values()], fn.returns, this.body(fn.body, env, fn.returns));
    }
    return `import Base\n\n${this.out.join("\n")}`;
  }

  private type(name: Type): string {
    const known = NATIVE.get(name) ?? (this.kernel.types.has(name) ? backName(name) : undefined);
    if (!known) throw new NotPlain(`unknown type '${name}'`);
    return known;
  }

  private fresh(type: Type): Field {
    return { name: `v${this.count++}`, type };
  }

  // Bend sees that a function ends if it takes its argument apart itself. Here a
  // helper does that, because a match cannot look at a computed value.
  private def(name: string, params: readonly Field[], returns: Type, lines: readonly string[]): void {
    this.out.push(`@unsafe def ${name}(${params.map((p) => `+${p.name}: ${this.type(p.type)}`).join(", ")}) -> ${this.type(returns)}:\n${lines.map((l) => `  ${l}\n`).join("")}`);
  }

  /** Give `lines` a function of its own, and call it with `on` and with what they use of `env`. */
  private lift(uses: readonly Expr[], env: Env, returns: Type, lines: (first?: string) => readonly string[], on?: { readonly text: string; readonly type: Type }): string {
    const names = new Set(uses.flatMap(mentioned));
    const kept = [...env].filter(([name]) => names.has(name)).map(([, field]) => field);
    const first = on && this.fresh(on.type);
    const name = `${this.current}__${this.count++}`;
    this.def(name, [...(first ? [first] : []), ...kept], returns, lines(first?.name));
    return `${name}(${[...(on ? [on.text] : []), ...kept.map((k) => k.name)].join(", ")})`;
  }

  private typeOf(e: Expr, env: Env): Type | undefined {
    switch (e.k) {
      case "name": return env.get(e.name)?.type;
      case "number": case "cast": return e.type;
      case "bool": return "bool";
      case "call": return this.fn(e.name).returns;
      case "ctor": return this.ctor(e.ctor).type;
      case "method": return this.typeOf(e.of[0]!, env);
      case "op": return e.name in COMPARE || e.name === "&&" || e.name === "||" ? "bool" : this.common(e.of, env);
      case "field": return this.ctor(this.typeOf(e.on, env) ?? "").fields.find((f) => f.name === e.name)?.type;
      case "match": {
        const on = this.typeOf(e.on, env);
        for (const { pattern, then } of e.arms) {
          const found = this.typeOf(then, this.bind(pattern, on, env).env);
          if (found) return found;
        }
        return;
      }
      case "let": return this.typeOf(e.then, this.bind(e.pattern, this.typeOf(e.value, env), env, e.value).env);
      case "tuple": case "unreachable": return;
    }
  }

  private common(all: readonly Expr[], env: Env): Type | undefined {
    for (const e of all) {
      const type = this.typeOf(e, env);
      if (type) return type;
    }
  }

  private known(e: Expr, env: Env): Type {
    const type = this.typeOf(e, env);
    if (!type) throw new NotPlain(`no type for a value in ${this.current}`);
    return type;
  }

  private fn(name: string): Fn {
    const fn = this.kernel.fns.get(name);
    if (!fn) throw new NotPlain(`unknown function '${name}'`);
    return fn;
  }

  private ctor(name: string): Ctor {
    const ctor = this.kernel.ctors.get(name);
    if (!ctor) throw new NotPlain(`unknown constructor '${name}'`);
    return ctor;
  }

  /** What a pattern looks like in Bend, and the names it brings. A name for the whole value is `whole`. */
  private bind(pattern: Pattern, type: Type | undefined, env: Env, value?: Expr, whole?: string): { readonly text: string; readonly env: Map<string, Field> } {
    const inner = new Map(env);
    const read = (p: Pattern, t: Type | undefined, top: boolean): string => {
      switch (p.k) {
        case "any": return "_";
        case "bool": return p.value ? "True{}" : "False{}";
        case "name": {
          if (!t) throw new NotPlain(`no type for '${p.name}' in ${this.current}`);
          const field = top && whole ? { name: whole, type: t } : this.fresh(t);
          inner.set(p.name, field);
          return top && whole ? "_" : `+${field.name}`;
        }
        case "tuple": {
          if (value?.k !== "tuple") throw new NotPlain("a tuple that is not taken apart at once");
          return p.of.map((part, n) => read(part, this.typeOf(value.of[n]!, env), false)).join(" ");
        }
        case "ctor": {
          const { name, fields } = this.ctor(p.ctor);
          return `${backName(name)}{${fields.map((f, n) => {
            const part = p.fields ? p.of[p.fields.indexOf(f.name)] : p.of[n];
            return part ? read(part, f.type, false) : "_";
          }).join(", ")}}`;
        }
      }
    };
    return { text: read(pattern, type, true), env: inner };
  }

  private body(e: Expr, env: Env, want: Type): readonly string[] {
    if (e.k !== "let") return [this.text(e, env, want)];
    const { pattern, value, then } = e;
    if (pattern.k === "ctor") return [this.text({ k: "match", on: value, arms: [{ pattern, then }] }, env, want)];
    // Opening a box: `let x = *x;`
    if (pattern.k === "name" && value.k === "name" && pattern.name === value.name) return this.body(then, env, want);
    const values = pattern.k === "tuple" && value.k === "tuple" ? value.of : [value];
    const patterns = pattern.k === "tuple" ? pattern.of : [pattern];
    const lines: string[] = [];
    const inner = new Map(env);
    patterns.forEach((p, n) => {
      if (p.k === "any") return;
      if (p.k !== "name") throw new NotPlain("a nested pattern in a let");
      const field = this.fresh(this.known(values[n]!, env));
      lines.push(`+${field.name} = {${this.text(values[n]!, env, field.type)} : ${this.type(field.type)}}`);
      inner.set(p.name, field);
    });
    return [...lines, ...this.body(then, inner, want)];
  }

  private text(e: Expr, env: Env, want: Type): string {
    switch (e.k) {
      case "name": {
        const field = env.get(e.name);
        if (!field) throw new NotPlain(`unknown variable '${e.name}'`);
        return field.name;
      }
      case "bool": return e.value ? "True{}" : "False{}";
      case "number": return e.type === "u32" || (!e.type && want === "u32") ? `${e.value}` : nat(e.value);
      case "call": {
        const { params } = this.fn(e.name);
        return `${e.name}(${e.of.map((a, n) => this.text(a, env, params[n]!.type)).join(", ")})`;
      }
      case "ctor": {
        const { name, fields } = this.ctor(e.ctor);
        return `${backName(name)}{${fields.map((f, n) => this.text(e.of[e.fields ? e.fields.indexOf(f.name) : n]!, env, f.type)).join(", ")}}`;
      }
      case "op": return this.op(e.name, e.of, env);
      case "method": return this.method(e.name, e.of, env);
      case "cast": {
        const from = this.known(e.on, env);
        const on = this.text(e.on, env, from);
        if (from === e.type) return on;
        if (from === "u64" && e.type === "u32") return `U32.from_nat(${on})`;
        if (from === "u32" && e.type === "u64") return `U32.to_nat(${on})`;
        throw new NotPlain(`a cast from ${from} to ${e.type}`);
      }
      case "field": {
        const type = this.known(e.on, env);
        const { name, fields } = this.ctor(type);
        const field = fields.find((f) => f.name === e.name)!;
        return this.lift([], env, field.type, (first) => [`match ${first}:`, `  case ${backName(name)}{${fields.map((f) => (f === field ? "+x" : "_")).join(", ")}}:`, "    x"],
          { text: this.text(e.on, env, type), type });
      }
      case "match": {
        const type = this.known(e.on, env);
        return this.lift(e.arms.map((a) => a.then), env, want, (first) => [`match ${first}:`, ...e.arms.flatMap(({ pattern, then }) => {
          const bound = this.bind(pattern, type, env, undefined, first);
          return [`  case ${bound.text}:`, ...this.body(then, bound.env, want).map((l) => `    ${l}`)];
        })], { text: this.text(e.on, env, type), type });
      }
      case "let": return this.lift([e], env, want, () => this.body(e, env, want));
      case "unreachable": {
        // No input that meets the precondition gets here, so any value will do.
        const any = this.any(want);
        if (!any) throw new NotPlain(`no value of type '${want}'`);
        return any;
      }
      case "tuple": throw new NotPlain("a tuple as a value");
    }
  }

  private op(name: string, of: readonly Expr[], env: Env): string {
    const type = this.common(of, env);
    if (!type) throw new NotPlain(`no type for '${name}' in ${this.current}`);
    const [a, b] = of.map((x) => this.text(x, env, this.typeOf(x, env) ?? type));
    if (name === "!") return type === "bool" ? `Bool.not(${a})` : type === "u32" ? `U32.not(${a})` : this.refuse(name, type);
    if (name === "&&" || name === "||") return `Bool.${name === "&&" ? "and" : "or"}(${a}, ${b})`;
    if (name in COMPARE && type === "bool") return name === "==" ? `Bool.not(Bool.xor(${a}, ${b}))` : name === "!=" ? `Bool.xor(${a}, ${b})` : this.refuse(name, type);
    if (type !== "u64" && type !== "u32") return this.refuse(name, type);
    if (type === "u32" && (name === "<<" || name === ">>")) return `U32.${name === "<<" ? "shln" : "shrn"}(${a}, U32.to_nat(${b}))`;
    const known = COMPARE[name] ?? (type === "u64" ? NAT : U32)[name];
    return known ? `${NATIVE.get(type)}.${known}(${a}, ${b})` : this.refuse(name, type);
  }

  private method(name: string, of: readonly Expr[], env: Env): string {
    const type = this.known(of[0]!, env);
    const [a, b] = of.map((x) => this.text(x, env, this.typeOf(x, env) ?? type));
    if (name === "clone") return a!;
    if (type === "u64" && name === "saturating_sub") return `Nat.sub(${a}, ${b})`;
    if (type !== "u32") return this.refuse(name, type);
    // Rust uses only the lowest five bits of the distance.
    if (name === "wrapping_shl") return `U32.shln(${a}, U32.to_nat(U32.mod(${b}, 32)))`;
    return WRAPPING[name] ? `U32.${WRAPPING[name]}(${a}, ${b})` : this.refuse(name, type);
  }

  private refuse(name: string, type: Type): never {
    throw new NotPlain(`'${name}' on ${type}`);
  }

  private any(type: Type, seen: readonly Type[] = []): string | undefined {
    if (NATIVE.has(type)) return type === "bool" ? "False{}" : type === "u64" ? "0n" : "0";
    if (seen.includes(type)) return;
    for (const { name, fields } of this.kernel.types.get(type) ?? []) {
      const parts = fields.map((f) => this.any(f.type, [...seen, type]));
      if (parts.every((p) => p !== undefined)) return `${backName(name)}{${parts.join(", ")}}`;
    }
  }
}

/** Bend writes a number up to 2^32 - 1 as it is. */
function nat(value: bigint): string {
  const most = 4294967295n;
  return value <= most ? `${value}n` : `Nat.add(Nat.mul(${nat(value / most)}, ${most}n), ${value % most}n)`;
}

function mentioned(e: Expr): string[] {
  switch (e.k) {
    case "name": return [e.name];
    case "bool": case "number": case "unreachable": return [];
    case "tuple": case "op": case "call": case "method": case "ctor": return e.of.flatMap(mentioned);
    case "cast": case "field": return mentioned(e.on);
    case "match": return [...mentioned(e.on), ...e.arms.flatMap((a) => mentioned(a.then))];
    case "let": return [...mentioned(e.value), ...mentioned(e.then)];
  }
}

export function plainBend(kernel: string): string {
  return new Writer(new Reader(plainRust(kernel)).items()).write();
}
