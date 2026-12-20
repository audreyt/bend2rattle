import type { IrAdt, IrPattern, IrType } from "./ir.ts";
import type { LTerm } from "./loader.ts";
import { at, bool, close, nat, strip, Terms, unsupported, variable } from "./dependent-terms.ts";
import type { Closure, Live, Value } from "./dependent-terms.ts";

interface Plain {
  readonly kind: "plain";
  readonly repr: IrType;
}
export interface Equation {
  readonly kind: "equation";
  readonly left: Closure;
  readonly right: Closure;
  readonly domain: "Nat" | "Bool";
}
interface Field {
  readonly name: string;
  readonly layout: Layout;
}
export interface Product {
  readonly kind: "product";
  readonly repr: IrType;
  readonly constructor: string;
  readonly fields: readonly Field[];
}
export type Layout = Plain | Product | Equation | { readonly kind: "erased" };
export type Stored = Plain | Product;
export function stored(layout: Layout): layout is Stored {
  return layout.kind === "plain" || layout.kind === "product";
}
export const plain = (repr: IrType): Plain => ({ kind: "plain", repr });

function resolveAlias(value: Value): Value {
  let current = value;
  while ("term" in current) {
    const term = strip(current.term);
    if (term.$ !== "Var") return close(term, current.env);
    current = current.env.get(term.i) ?? unsupported(term.k, "unbound index");
  }
  return current;
}

export function slots(product: Product): Field[] {
  return product.fields.filter(f => stored(f.layout));
}

// A singleton product is transparent. Multiple surviving payloads use a
// concrete Copy model, shared by all refinements with the same representation.
export function productPattern(product: Product): IrPattern {
  if (product.repr.kind !== "Adt") unsupported(product.constructor, "expected a modeled product");
  const adt = product.repr.name;
  return { kind: "Ctor", adt, ctor: `Make${adt}`, binds: slots(product).map(f => f.name) };
}

export class Layouts {
  readonly records = new Map<string, IrAdt>();
  constructor(private readonly terms: Terms) {}

  // An erased n can be reconstructed from a visible xs only if the
  // telescope itself equates n with length(xs). Other uses, including
  // other vectors sharing n, still validate against that same value.
  recoverIndex(input: Live): void {
    const { layout, expr } = input;
    if (layout.kind !== "product" || layout.repr.kind !== "List") return;
    const field = at(slots(layout), 0);
    if (field.layout.kind !== "plain") return;
    for (const { layout: proof } of layout.fields) {
      if (proof.kind !== "equation" || proof.domain !== "Nat") continue;
      for (const [index, length] of [[proof.left, proof.right], [proof.right, proof.left]] as const) {
        const key = resolveAlias(index);
        if (!("erased" in key) || this.terms.recovered.has(key)) continue;
        const head = this.terms.head(length);
        if ("expr" in head || head.term.$ !== "Ref" || head.term.k !== "List.length") continue;
        const xs = resolveAlias(at(head.args, 2));
        if ("expr" in xs && xs.expr.kind === "Var" && xs.expr.name === field.name) {
          this.terms.recovered.set(key, { expr: { kind: "Prim", op: "List.length", args: [expr] }, layout: plain(nat) });
        }
      }
    }
  }

  private productType(fields: readonly Field[]): IrType {
    const values = fields.flatMap(f => stored(f.layout) ? [f.layout.repr] : []);
    if (values.length === 0) unsupported("product", "no computational field");
    if (values.length === 1) return at(values, 0);
    if (values.some(t => t.kind !== "Nat" && t.kind !== "Bool")) {
      unsupported("product", "multiple live fields must be scalar");
    }
    const name = `Dep${values.map(t => t.kind).join("")}`;
    if (!this.records.has(name)) {
      const ctor = `Make${name}`;
      this.records.set(name, {
        fullName: name, shortName: name, kind: "struct",
        ctors: [{
          fullName: ctor, shortName: ctor,
          fields: values.map((type, i) => ({ name: `v${i}`, rustName: `v${i}`, type })),
        }],
      });
    }
    return { kind: "Adt", name };
  }

  of(type: Value, depth = 0): Layout {
    if (depth > 48) unsupported("type", "recursive or deeply nested representation");
    const head = this.terms.head(type);
    if ("expr" in head || head.args.length) unsupported("type", "not a closed data representation");
    const { term, env } = head;
    const child = (t: LTerm) => this.of(close(t, env), depth + 1);
    switch (term.$) {
      case "Eql": {
        const domain = child(term.T);
        if (domain.kind !== "plain" || (domain.repr.kind !== "Bool" && domain.repr.kind !== "Nat")) {
          unsupported("equality", "expected Bool or Nat endpoints");
        }
        return { kind: "equation", left: close(term.a, env), right: close(term.b, env), domain: domain.repr.kind };
      }
      case "Ref":
      case "ADT": {
        const args = term.$ === "ADT" ? term.x.map(x => close(x, env)) : [];
        if (term.k === "Nat") return plain(nat);
        if (term.k === "Bool") return plain(bool);
        if (term.k === "List") {
          const element = this.of(at(args, 1), depth + 1);
          if (element.kind !== "plain" || !["Nat", "Bool"].includes(element.repr.kind)) {
            unsupported("List", "expected scalar elements without refinements");
          }
          return plain({ kind: "List", inner: element.repr });
        }
        return this.family(term.k, args, depth);
      }
      default: return unsupported(term.$, "unsupported dependent boundary type");
    }
  }

  // Instantiate the real constructor telescope, including Sigma's B(fst).
  // An equality has no payload, but its predicate survives erasure.
  private family(name: string, args: readonly Closure[], depth: number): Product {
    const { book, bend } = this.terms.bundle;
    const family = book.tlds[name];
    if (family?.$ !== "ADT" || family.n !== args.length || family.c.length !== 1) {
      unsupported(name, "expected a single-constructor family");
    }
    const ctor = at(family.c, 0);
    let t = bend.term_lower(ctor.T);
    const env = new Map<number, Value>();
    for (const arg of args) {
      if (t.$ !== "All") unsupported(name, "incomplete family telescope");
      env.set(t.i, arg);
      t = t.B;
    }
    const fields: Field[] = [];
    while (t.$ === "All") {
      const key = this.terms.fresh();
      const domain = close(t.A, new Map(env));
      const layout = this.binder(t.q.$ === "None", domain, depth + 1);
      env.set(t.i, stored(layout) ? { expr: variable(key), layout } : { erased: t.k });
      fields.push({ name: key, layout });
      t = t.B;
    }
    if (t.$ !== "ADT" || t.k !== name || fields.length !== ctor.n) {
      unsupported(name, "malformed constructor telescope");
    }
    return { kind: "product", constructor: ctor.k, fields, repr: this.productType(fields) };
  }

  binder(erased: boolean, type: Closure, depth = 0): Layout {
    if (erased) {
      const h = this.terms.head(type);
      if ("expr" in h || h.term.$ !== "Eql") return { kind: "erased" };
    }
    return this.of(type, depth);
  }
}
