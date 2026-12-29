// not Bend: b2r's AnTT reader constructs the right side of Bend-checked laws.
import { expr, type Expr } from "./antt.ts";
import { readerInstance } from "./indexed_instance.ts";
import { type Catalog, type Function } from "./catalog.ts";
import { app, boundNames, ctor, reduce, select, type Scope } from "./clauses.ts";
import { construct, elim } from "./constructors.ts";
import { subst } from "./book.ts";
import { infer, primitive } from "./primitives.ts";
import { displayLiteral, literal, sequence } from "./literals.ts";
import { action, applyHandle } from "./effects.ts";
import { storedApplication } from "./stored.ts";
import { readStoredBind } from "./stored_io.ts";
import { args, arrow, io, live, root, split, unparen } from "./types.ts";
import { reject } from "./source.ts";
import { NAN_PAYLOAD_REASON, NaNPayload } from "./tables.ts";

export function isClosed(node: unknown): boolean {
  if (!node || typeof node !== "object") return true;
  if ("$" in node && node.$ === "Var") return false;
  return Object.values(node).every(isClosed);
}

export function basicWitness(type: string, choose: (a: string, b: string) => string): string | undefined {
  switch (type) {
    case "Nat": return "0n";
    case "U32": return "0";
    case "Char": return "Chr{0}";
    case "F32": return "0.0";
    case "String": return '""';
    case "Bool": return "False{}";
    case "Unit": return "Unit{}";
    case "Quant": return choose("&1", "&2");
    default: return undefined;
  }
}

function arrowParams(t: string) {
  const parts = split(t, " -> ");
  const result = parts.pop() ?? reject("empty type");
  const params = parts.map((p) => {
    const erased = p.startsWith("@-");
    const type = p.replace(/^@[-+]?\w+:/, "").replace(/^\((.*)\)$/, "$1");
    return { type, erased, proof: type.startsWith("{") };
  });
  return { params, result };
}

// Keep the original 33-attempt budget. With many comparisons, put their
// original operand order in the search even if only some have literal LHSs.
export function readingMasks(choices: number, directOrder = 0): number[] {
  const masks = new Set<number>();
  if (choices > 5 && directOrder) masks.add(directOrder);
  for (let bit = 0; bit < Math.min(20, choices); bit++) masks.add(1 << bit);
  for (let m = 1; m < Math.min(32, 2 ** choices) && masks.size < 31; m++) masks.add(m);
  if (choices > 5) masks.add(-1);
  return [...masks];
}

export class Reader {
  // Equation and reachability checks can compute a call. A law statement
  // must keep it opaque for Source.agree, even if its value is known.
  unfoldForwardedPairs = false;
  choices = 0;
  directOrder = 0;
  private fuel = 5000;
  private readonly storedSteps = new Map<string, Set<string>>();
  private depth = 0;
  private serial = 0;
  readonly used = new Set<string>();
  request?: { call: string; result?: string; fresh: string; answer: string; next: Expr; text: string; used: Set<string> };
  constructor(readonly c: Catalog, readonly attempt: number, private suspended?: { answer: string; result: string; k: string }) {}

  private readonly decisions = new Map<string, number>();
  choose = (a: string, b: string, preferSecondForDirectOrder = false) => {
    const key = `${a}\0${b}`;
    const i = this.decisions.get(key) ?? this.choices++;
    this.decisions.set(key, i);
    if (preferSecondForDirectOrder) this.directOrder |= 1 << i;
    return (this.attempt >> i) & 1 ? b : a;
  };

  private fresh(prefix: string, scope: Scope): string {
    let name: string;
    do name = `${prefix}${this.serial++}`;
    while (scope.has(name) || [...scope.values()].some((v) => v.text === name));
    return name;
  }

  private inferErased(fn: Function, pName: string, pType: string, xs: Expr[], scope: Scope, bindings: Map<string, string>): string | undefined {
    const livePos = new Map<string, { idx: number; type: string }>();
    let li = 0;
    for (const q of fn.params) if (live(q) && !fn.fixed.has(q.name)) livePos.set(q.name, { idx: li++, type: q.type });
    // Equality proof constraint such as `{owner == original : Owner}` ties an erased param to a live param.
    for (const q of fn.params) {
      if (!q.proof) continue;
      const m = /^\{(\w+)\s*==\s*(\w+)\s*:/.exec(q.type);
      if (!m) continue;
      const peer = m[1] === pName ? m[2]! : m[2] === pName ? m[1]! : undefined;
      const lp = peer ? livePos.get(peer) : undefined;
      if (lp && xs[lp.idx]) return this.read(xs[lp.idx]!, pType, scope);
    }
    // Dependent live argument type such as `Box<original>` filled by a call `pick(...) : Box<original>`.
    for (const q of fn.params) {
      const lp = livePos.get(q.name);
      if (!lp || !xs[lp.idx]) continue;
      const qArgs = args(q.type);
      const argIdx = qArgs.indexOf(pName);
      if (argIdx < 0) continue;
      const subExpr = reduce(this.c, xs[lp.idx]!);
      const subFn = this.c.functions.get(subExpr.head);
      if (!subFn || root(subFn.result) !== root(q.type)) continue;
      const resParam = args(subFn.result)[argIdx];
      if (!resParam) continue;
      const subBind = new Map(subFn.fixed);
      const values = subExpr.args.slice(subFn.def.typeParams?.length ?? 0);
      const val = this.inferErased(subFn, resParam, pType, values, scope, subBind);
      if (val) return val;
    }
    return bindings.get(pName);
  }

  readType(e: Expr, scope: Scope): string {
    if (e.args.length !== (this.c.specs.dataParams?.get(e.head)?.length ?? 0)) reject(`type argument arity for ${e.head}`);
    const known = scope.get(e.head);
    if (known?.typeVar && !e.args.length) return known.text;
    if (!e.args.length) {
      if (e.head === "Bool") return "Bool";
      if (e.head === "ℕ") return this.choose("Nat", "U32");
      if (e.head === "b2r_float.Float") return "F32";
      if (e.head === "Text") return "String";
      const mapped = this.c.byTarget.get(e.head);
      if (mapped) return mapped;
      const key = this.c.byName.get(e.head) ?? this.c.byName.get(`K.${e.head}`) ?? this.c.byName.get(`L.${e.head}`);
      if (key) return this.c.source.name(key);
      reject(`unknown type argument ${e.head}`);
    }
    const mapped = this.c.byTarget.get(e.head);
    const base = mapped ? root(mapped) : e.head.startsWith("Own") ? e.head.slice(3) : e.head;
    const rendered = e.args.map((a) => this.readType(a, scope));
    if (base === "Sigma" || base === "Pair") return `Pair(${rendered.join(", ")})`;
    const key = this.c.byName.get(base) ?? this.c.byName.get(`K.${base}`) ?? this.c.byName.get(`L.${base}`);
    const adt = key ? this.c.source.book.tlds[key] : undefined;
    const name = key ? this.c.source.name(key) : base;
    if (adt?.$ === "ADT") {
      const sig = this.c.source.signature(adt.T);
      const q = [...scope.values()].find((v) => v.type === "Quant")?.text ?? this.choose("&2", "&1");
      let ri = 0;
      const full = sig.params.map((p) => p.type === "Quant" ? q : rendered[ri++] ?? reject(`type argument arity for ${base}`));
      if (ri !== rendered.length) reject(`type argument arity for ${base}`);
      return `${name}<${full.join(", ")}>`;
    }
    return `${name}<${rendered.join(", ")}>`;
  }

  call(target: Function, xs: Expr[], scope: Scope): string {
    const fn = readerInstance(this.c, target, scope);
    const nTypes = fn.def.typeParams?.length ?? 0;
    const typeXs = xs.slice(0, nTypes);
    const valXs = xs.slice(nTypes);
    if (fn.caseWrap) return this.call(fn.caseWrap.parent, [...typeXs, ...fn.caseWrap.wrap(valXs)], scope);
    let n = 0;
    let tIdx = 0;
    const bindings = new Map(fn.fixed);
    const calls = this.c.calls.get(fn.key) ?? [];
    const values = fn.params.map((p, pos) => {
      const t = subst(p.type, bindings);
      const pickClosed = () => {
        const candidates = calls.map((args) => args[pos]);
        if (candidates.some((a) => !a)) return;
        const closed = [...new Set(candidates.flatMap((a) => a && isClosed(a) ? [this.c.source.show(a)] : []))];
        // A recursive call can forward the index. Only one closed literal may supply it.
        if (closed.length === 1) return closed[0];
        if (candidates.some((a) => a?.$ === "Lit")) return;
        if (closed.length > 1 && closed.length <= 4) return closed.reduce((a, b) => this.choose(a, b));
        return p.erased ? basicWitness(t, this.choose) : undefined;
      };
      const original = calls[0]?.[pos];
      // Repeated calls can supply the same erased index. Never choose between
      // different indices, or infer a literal from a partial call.
      const literal = !live(p) && original?.$ === "Lit" ? this.c.source.show(original) : undefined;
      const value = fn.fixed.get(p.name) ?? (fn.typeParamOf?.has(p.name)
        ? this.readType(typeXs[tIdx++] ?? reject(`missing type argument ${p.name}`), scope)
        : live(p) ? this.read(valXs[n++] ?? reject(`missing ${p.name}`), t, scope)
        : literal !== undefined && calls.every((args) => args[pos]?.$ === "Lit" && this.c.source.show(args[pos]) === literal) ? literal
        : t === "Kind(&1)" && fn.def.name.includes("Hidden") ? scope.get(p.name)?.text ?? [...scope.values()].find((v) => v.erased && v.type === "Type")?.text ?? reject("no hidden type")
        : scope.get(p.name)?.text ?? [...scope.values()].find((v) => v.type === t)?.text ??
          (p.proof ? "{==}" : t === "Quant" ? this.choose("&2", "&1")
            : this.inferErased(fn, p.name, t, valXs, scope, bindings) ?? pickClosed() ?? reject(`no erased argument ${p.name}: ${t}`)));
      bindings.set(p.name, value);
      const anttTp = fn.typeParamOf?.get(p.name);
      if (anttTp) bindings.set(anttTp, value);
      return value;
    });
    if (n !== valXs.length || tIdx !== typeXs.length) reject(`wrong arguments of ${fn.callee}`);
    return app(fn.callee, [...fn.prefix, ...values]);
  }

  read(term: Expr, rawType: string, scope: Scope): string {
    if (--this.fuel < 0) reject("expansion limit");
    this.depth++;
    try {
      return this.readInner(term, unparen(rawType), scope);
    } finally {
      this.depth--;
    }
  }

  private readInner(term: Expr, type: string, scope: Scope): string {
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
    if (type.startsWith("IO.OP<") && (h === "elim" || c.generated.get(h)?.startsWith("bind."))) {
      const result = readStoredBind(this, e, type, scope, this.storedSteps);
      if (result !== undefined) return result;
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
      if (model === "bits" && xs.length === 1) throw new NaNPayload(NAN_PAYLOAD_REASON);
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
    if (target === "EqProof" && h === "Shown" && !xs.length && type.startsWith("{")) {
      return [...scope.values()].find((v) => v.type === type)?.text ?? "{==}";
    }
    if (target === "Hidden" && h === `Hidden${c.label(type)}` && xs.length === 1) return this.read(xs[0]!, type, scope);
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
      const unfoldedIo = c.isStep(target) && /^@-?(\w+):Type -> @\w+:\(@[^:]*:(.*) -> IO\.OP<\1>\) -> IO\.OP<\1>$/.exec(normalized);
      if (unfoldedIo) {
        const inner = new Map(scope);
        const R = this.fresh("R", inner), k = this.fresh("k", inner);
        inner.set(R, { text: R, type: "Type" });
        inner.set(k, { text: k, type: `@_:${unfoldedIo[2]!} -> IO.OP<${R}>` });
        const previous = this.suspended;
        this.suspended = { answer: unfoldedIo[2]!, result: R, k };
        const body = this.step(e, `IO.OP<${R}>`, inner);
        this.suspended = previous;
        return `(${R} => ${k} => ${body})`;
      }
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
      const f = reduce(c, xs[0]);
      const args1 = [f, ...xs.slice(1)];
      const known = !f.args.length ? scope.get(f.head) : undefined;
      if (!known && c.byCtor.has(f.head)) {
        return this.read(select(c, helper, args1, this.used), type, scope);
      }
      if (known) {
        const applied = applyHandle(this, helper, args1, scope);
        if (applied) return this.read(applied, type, scope);
      }
      const fnType = known?.type ?? infer(c, f, scope);
      if (!fnType) return this.read(select(c, helper, args1, this.used), type, scope);
      const into = /\.into\./.test(c.generated.get(h) ?? "") && /^(?:Frames|After)/.test(helper.types.at(-2) ?? "");
      const argXs = into ? xs.slice(1, -1) : xs.slice(1);
      const { params, result } = arrowParams(c.normalize(fnType, boundNames(scope)));
      if (argXs.length !== params.filter((p) => !p.erased && !p.proof).length) reject(`bad application ${h}`);
      const callee = known ? known.text : this.read(f, fnType, scope);
      let i = 0;
      const call = params.length ? app(callee, params.map((p) =>
        p.proof ? "{==}"
        : p.erased ? ([...scope.values()].find((v) => v.type === p.type)?.text ?? basicWitness(p.type, this.choose) ?? reject(`no erased argument for ${h}: ${p.type}`))
        : this.read(argXs[i++]!, p.type, scope))) : callee;
      const answer = io(result);
      if (into) {
        const state = xs.at(-1)!;
        const under = !state.args.length ? scope.get(state.head) : undefined;
        const resType = root(type) === "IO.OP" ? args(type)[0]! : type;
        if (under) return answer ? `${call}(${resType}, ${under.text})` : app(under.text, [call]);
        return this.follow(state, type, scope, { call, target: helper.types.at(-2)!, answer: answer ?? result, result: answer ? resType : undefined });
      }
      return answer && root(type) === "IO.OP" ? this.run(call, args(type)[0]!) : call;
    }
    if (helper && c.generated.get(h)?.startsWith("resume.Frames") && xs.length === 2) {
      this.used.add(h);
      return this.pop(xs[0]!, xs[1]!, type, scope, helper.types[0]!);
    }
    if (helper && c.generated.get(h)?.startsWith("bind.")) {
      const stored = storedApplication(this, e, type, scope);
      if (stored) {
        const call = this.read(stored.call, stored.program, scope);
        return this.follow(stored.state, type, scope, { call, target: stored.frame, answer: stored.answer, result: stored.answer });
      }
    }
    if (helper && c.generated.has(h) && !/^(?:apply|start|resume)\./.test(c.generated.get(h)!) && xs.length === helper.types.length - 1) {
      const args = xs.map((x, i) => {
        const rx = reduce(c, x);
        if (!rx.args.length && /^\d+$/.test(rx.head) && Number.isSafeInteger(Number(rx.head)) &&
            helper.clauses.some((cl) => cl.patterns[i]?.head === "zero" || cl.patterns[i]?.head === "suc")) {
          return rx.head === "0" ? expr("zero") : expr("suc", expr(String(Number(rx.head) - 1)));
        }
        return rx;
      });
      this.used.add(h);
      return this.read(select(c, helper, args), type, scope);
    }
    const norm = c.normalize(type, boundNames(scope));
    if (norm !== type) return this.read(e, norm, scope);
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
    const entry = [...this.c.generated].find(([k, n]) => n.startsWith(kind) && !n.includes(".into.") && this.c.specs.defs.get(k)?.types[0] === target);
    if (!entry) reject(`no ${kind} for ${target}`);
    const [name] = entry;
    const def = this.c.specs.defs.get(name)!;
    this.used.add(name);
    const { params, result } = arrowParams(t);
    const inner = new Map(scope);
    const vars = params.map((p) => {
      const x = this.fresh("arg", inner);
      inner.set(x, { text: x, type: p.type, erased: p.erased });
      return x;
    });
    const liveArgs = vars.filter((_, i) => !params[i]!.proof && !params[i]!.erased);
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
    if (e.head.startsWith("Continue") && fields.length === 2 && /^(?:Frames|After)/.test(fields[1]!)) {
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
    try {
      const value = this.read(next, type, inner);
      const text = result ? `${call}(${result}, ${fresh} => ${value})` : value;
      this.request = { call, result, fresh, answer, next, text, used };
      return text;
    } catch (e) {
      // A nested request (for example in a closure) is not the operation
      // at the head of the equation and cannot justify splitting it.
      this.request = this.depth === 1 ? { call, result, fresh, answer, next, text: "", used } : undefined;
      throw e;
    }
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
