import { expr, type Expr } from "./antt.ts";
import { type Catalog, type Function } from "./catalog.ts";
import { app, boundNames, ctor, reduce, select, type Scope } from "./clauses.ts";
import { construct, elim } from "./constructors.ts";
import { subst } from "./book.ts";
import { infer, primitive } from "./primitives.ts";
import { displayLiteral, literal, sequence } from "./literals.ts";
import { action, applyHandle } from "./effects.ts";
import { args, arrow, io, live, root } from "./types.ts";
import { reject } from "./source.ts";
import { NAN_PAYLOAD_REASON, NaNPayload } from "./tables.ts";

export class Reader {
  choices = 0;
  private fuel = 5000;
  private serial = 0;
  private suspended?: { answer: string; result: string; k: string };
  readonly used = new Set<string>();
  request?: { call: string; result?: string; fresh: string; answer: string; next: Expr; text: string; used: Set<string> };
  constructor(readonly c: Catalog, readonly attempt: number) {}

  private readonly decisions = new Map<string, number>();
  choose = (a: string, b: string) => {
    const key = `${a}\0${b}`;
    const i = this.decisions.get(key) ?? this.choices++;
    this.decisions.set(key, i);
    return (this.attempt >> i) & 1 ? b : a;
  };

  private fresh(prefix: string, scope: Scope): string {
    let name: string;
    do name = `${prefix}${this.serial++}`;
    while (scope.has(name) || [...scope.values()].some((v) => v.text === name));
    return name;
  }

  call(fn: Function, xs: Expr[], scope: Scope): string {
    let n = 0;
    const bindings = new Map(fn.fixed);
    const calls = this.c.calls.get(fn.key) ?? [];
    const values = fn.params.map((p) => {
      const t = subst(p.type, bindings);
      const pos = fn.params.indexOf(p);
      const original = calls.length === 1 ? calls[0]?.[pos] : undefined;
      const value = fn.fixed.get(p.name) ?? (live(p) ? this.read(xs[n++] ?? reject(`missing ${p.name}`), t, scope)
        : original?.$ === "Lit" ? this.c.source.show(original)
        : t === "Kind(&1)" && fn.def.name.includes("Hidden") ? scope.get(p.name)?.text ?? [...scope.values()].find((v) => v.erased && v.type === "Type")?.text ?? reject("no hidden type")
        : scope.get(p.name)?.text ?? [...scope.values()].find((v) => v.type === t)?.text ??
          (p.proof ? "{==}" : reject(`no erased argument ${p.name}: ${t}`)));
      bindings.set(p.name, value);
      return value;
    });
    if (n !== xs.length) reject(`wrong arguments of ${fn.callee}`);
    return app(fn.callee, [...fn.prefix, ...values]);
  }

  read(term: Expr, type: string, scope: Scope): string {
    if (--this.fuel < 0) reject("expansion limit");
    const c = this.c;
    const e = literal(c, reduce(c, term), this.used);
    if (e.head === "SCon" || e.head.startsWith("Con") && root(type) === "List") {
      const items = sequence(c, e, type, this.used);
      if (items) return displayLiteral(items, type);
    }
    const { head: h, args: xs } = e;
    const known = scope.get(h);
    if (known) {
      if (xs.length) reject(`applied variable ${h}`);
      if (known.wrapped) {
        const value = ctor(known.wrapped, [known.text]);
        if (type === "Char" && known.wrapped === "U32") return ctor("Chr", [value]);
        return type === "Nat" && known.wrapped === "U32" ? app("U32.to_nat", [value]) : value;
      }
      if (type === "Nat" && known.type === "U32") return app("U32.to_nat", [known.text]);
      if (type === "Char" && known.type === "U32") return ctor("Chr", [known.text]);
      return known.text;
    }
    if (h === "elim") return elim(this, e, type, scope);
    if (h === "b2r_float.canonicalize" && xs.length === 1 && xs[0]?.head === "b2r_bits.of_bits" && xs[0].args.length === 2) {
      const [size, rawPacked] = xs[0].args;
      if (size?.head === "b2r_float.binary32" && !size.args.length && rawPacked) {
        const packed = reduce(c, rawPacked);
        if (packed.args.length || !/^\d+$/.test(packed.head)) {
          if (c.models.get(packed.head) === "pack" && packed.args.length === 2 &&
              packed.args[0]?.head === "32" && !packed.args[0].args.length) {
            const inner = reduce(c, packed.args[1]!);
            if (c.models.get(inner.head) === "unpack" && inner.args.length === 2 &&
                inner.args[0]?.head === "32" && !inner.args[0].args.length) {
              const bitsArg = reduce(c, inner.args[1]!);
              if (c.models.get(bitsArg.head) === "bits" && bitsArg.args.length === 1) {
                this.used.add(packed.head);
                this.used.add(inner.head);
                this.used.add(bitsArg.head);
                return this.read(bitsArg.args[0]!, "F32", scope);
              }
            }
          }
          throw new NaNPayload(NAN_PAYLOAD_REASON);
        }
      }
    }
    const model = c.models.get(h);
    if (model) {
      this.used.add(h);
      if (model === "bits" && xs.length === 1) return app("F32.bits", [this.read(xs[0]!, "F32", scope)]);
      const [width, rawX] = xs;
      if (xs.length !== 2 || !rawX || width?.head !== "32" || width.args.length) reject(`non-native width for ${h}`);
      if (model === "pack") return ctor("U32", [this.read(rawX, "Word(32n)", scope)]);
      const x = reduce(c, rawX);
      if (c.models.get(x.head) === "bits" && x.args.length === 1) {
        this.used.add(x.head);
        throw new NaNPayload(NAN_PAYLOAD_REASON);
      }
      const known = scope.get(x.head);
      if (!x.args.length && known?.wrapped === "U32") return known.text;
      return `({\\{U32: w => w; \\{}} : U32 -> Word(32n)})(${this.read(x, "U32", scope)})`;
    }
    const fn = c.functions.get(h);
    if (fn?.frame) {
      const state = xs.at(-1)!;
      const value = this.call(fn, xs.slice(0, -1), scope);
      const frame = fn.frame;
      const under = scope.get(state.head);
      const pure = !io(fn.result);
      if (under && !state.args.length) return pure ? app(under.text, [value]) : `${value}(${frame.result}, ${under.text})`;
      return this.follow(state, type, scope, { call: value, target: frame.target, answer: frame.answer, result: pure ? undefined : frame.result });
    }
    if (fn) {
      const value = this.call(fn, xs, scope);
      if (io(fn.result) && root(type) === "IO.OP") return this.run(value, args(type)[0]!);
      if (type === "Nat" && fn.result === "U32") return app("U32.to_nat", [value]);
      return value;
    }
    const target = c.byCtor.get(h);
    if (type === "Empty" && h === "EmptyNever" && !xs.length) return h;
    if (target) {
      const arm = c.choice(type, h, boundNames(scope));
      if (arm) {
        if (h !== arm.choice) reject(`wrong choice ${h} at ${type}`);
        if (arm.direct) return this.read(e, arm.normalized, scope);
        if (xs.length !== 1) reject(`bad tag ${h}`);
        return this.read(xs[0]!, arm.normalized, scope);
      }
    }
    if (target && type.startsWith("K.")) {
      const normalized = c.normalize(type, boundNames(scope));
      if (normalized.startsWith("@")) return this.closure(e, normalized, scope, target);
    }
    if (target && c.isStep(target) && !type.startsWith("@") && !io(type)) return this.step(e, type, scope);
    if (target && (type.startsWith("@") || io(type))) return this.closure(e, type, scope, target);
    if (target) return construct(this, e, type, scope);
    const helper = c.specs.defs.get(h);
    if (helper && h.startsWith("hide_") && xs.length === 1 && xs[0]) {
      const item = args(type).at(-1);
      if (!item || helper.types.join() !== `List${item},ListHidden` || helper.clauses.length !== 2) reject(`bad packing ${h}`);
      const nil = select(c, helper, [expr(`Nil${item}`)]);
      const con = select(c, helper, [expr(`Con${item}`, expr("#x"), expr("#xs"))]);
      const expected = expr("ConHidden", expr(`Hidden${item}`, expr("#x")), expr(h, expr("#xs")));
      if (nil.head !== "NilHidden" || nil.args.length || JSON.stringify(con) !== JSON.stringify(expected)) reject(`changed packing ${h}`);
      this.used.add(h);
      return this.read(xs[0], type, scope);
    }
    if (helper && /^(?:apply|start)\./.test(c.generated.get(h) ?? "") && xs[0]) {
      const f = xs[0];
      const known = scope.get(f.head);
      if (!known) {
        return this.read(select(c, helper, xs, this.used), type, scope);
      }
      const applied = applyHandle(this, helper, xs, scope);
      if (applied) return this.read(applied, type, scope);
      const { inputs, result } = arrow(c.normalize(known.type, boundNames(scope)));
      if (xs.length !== inputs.filter((p) => !p.startsWith("{")).length + 1) reject(`bad application ${h}`);
      let i = 1;
      const call = inputs.length ? app(known.text, inputs.map((p) => p.startsWith("{") ? "{==}" : this.read(xs[i++]!, p, scope))) : known.text;
      const answer = io(result);
      return answer && root(type) === "IO.OP" ? this.run(call, args(type)[0]!) : call;
    }
    if (helper && c.generated.get(h)?.startsWith("resume.Frames") && xs.length === 2) {
      this.used.add(h);
      return this.pop(xs[0]!, xs[1]!, type, scope, helper.types[0]!);
    }
    if (helper && /\.(?:part\d+|then|(?:U32|F32|Nat)\.\w+)(?: |$)/.test(c.generated.get(h) ?? "")) {
      this.used.add(h);
      return this.read(select(c, helper, xs), type, scope);
    }
    // The choice can be between two characters, or between two numbers for one.
    const chars = type === "Char" && h === "cond" && this.choose("Char", "U32") === "Char";
    if (type === "Char" && !chars) return ctor("Chr", [this.read(e, "U32", scope)]);
    if (type === "Nat" && infer(this.c, e, scope) === "U32") return app("U32.to_nat", [this.read(e, "U32", scope)]);
    return primitive(e, type, { choose: this.choose, read: (x, t) => this.read(x, t, scope), infer: (x) => infer(this.c, x, scope) });
  }

  private run(value: string, result: string): string {
    const k = this.suspended;
    return `${value}(${result}, ${k?.result === result ? k.k : "v => Emit{v}"})`;
  }

  private closure(e: Expr, t: string, scope: Scope, target: string): string {
    const kind = io(t) ? "start." : "apply.";
    const entry = [...this.c.generated].find(([k, n]) => n.startsWith(kind) && this.c.specs.defs.get(k)?.types[0] === target);
    if (!entry) reject(`no ${kind} for ${target}`);
    const [name] = entry;
    const def = this.c.specs.defs.get(name)!;
    this.used.add(name);
    const { inputs, result } = arrow(t);
    const inner = new Map(scope);
    const vars = inputs.map((type) => {
      const x = this.fresh("arg", inner);
      inner.set(x, { text: x, type });
      return x;
    });
    const liveArgs = vars.filter((_, i) => !inputs[i]?.startsWith("{"));
    const selected = select(this.c, def, [e, ...liveArgs.map((x) => expr(x))], this.used);
    const answer = io(result);
    const previous = this.suspended;
    if (answer) {
      const result = this.fresh("R", inner), k = this.fresh("k", inner);
      vars.push(result, k);
      this.suspended = { answer, result, k };
    }
    const body = this.read(selected, answer ? `IO.OP<${this.suspended!.result}>` : result, inner);
    this.suspended = previous;
    return `(${[...vars, body].join(" => ")})`;
  }

  private step(e: Expr, type: string, scope: Scope): string {
    const target = this.c.byCtor.get(e.head)!;
    const fields = this.c.data.get(target)!.get(e.head)!;
    if (fields.length !== e.args.length) reject(`wrong arity of ${e.head}`);
    const result = root(type) === "IO.OP" ? args(type)[0]! : type;
    if (e.head.startsWith("Emit") && fields.length === 1) {
      const k = this.suspended;
      if (k && result === k.result) return app(k.k, [this.read(e.args[0]!, k.answer, scope)]);
      const value = this.read(e.args[0]!, result, scope);
      return result === type ? value : ctor("Emit", [value]);
    }
    if (e.head.startsWith("Halt") || e.head.startsWith("Exit")) {
      const inputs = ["U32", "String"];
      return ctor(e.head.startsWith("Exit") ? "Exit" : "Halt", e.args.map((a, i) => this.read(a, inputs[i]!, scope)));
    }
    if (e.head.startsWith("Continue") && fields.length === 2 && fields[1]!.startsWith("Frames")) {
      return this.pop(e.args[1]!, e.args[0]!, type, scope, fields[1]!);
    }
    const state = e.args.at(-1) ?? reject(`no continuation in ${e.head}`);
    const xs = e.args.slice(0, -1);
    const [call, answer, pure] = action(this, e.head, xs, scope);
    return this.follow(state, type, scope, { call, target: fields.at(-1)!, answer, result: pure ? undefined : result });
  }

  private follow(state: Expr, type: string, scope: Scope, op: { call: string; target: string; answer: string; result?: string }) {
    const { call, target, answer, result } = op;
    const fresh = this.fresh("answer", scope);
    const inner = new Map(scope);
    inner.set(fresh, { text: result ? fresh : `(${call})`, type: answer, inline: !result });
    const next = this.resume(state, expr(fresh), target);
    const used = new Set(this.used);
    const value = this.read(next, type, inner);
    const text = result ? `${call}(${result}, ${fresh} => ${value})` : value;
    this.request = { call, result, fresh, answer, next, text, used };
    return text;
  }

  private pop(state: Expr, value: Expr, type: string, scope: Scope, target: string): string {
    const k = scope.get(state.head);
    if (!k) return this.read(this.resume(state, value, target), type, scope);
    const { inputs } = arrow(k.type);
    if (state.args.length || inputs.length !== 1) reject("invalid frame parameter");
    return app(k.text, [this.read(value, inputs[0]!, scope)]);
  }

  resume(state: Expr, value: Expr, target: string): Expr {
    const name = [...this.c.generated].find(([k, n]) => n.startsWith("resume.") && this.c.specs.defs.get(k)?.types[0] === target)?.[0];
    if (!name) reject(`no resume for ${target}`);
    this.used.add(name);
    return select(this.c, this.c.specs.defs.get(name)!, [state, value], this.used);
  }
}
