import type { IrExpr, IrPattern, IrType } from "./ir.ts";
import { plain, productPattern, slots, stored } from "./dependent-layout.ts";
import { at, close, nat, strip, Terms, unsupported, variable } from "./dependent-terms.ts";
import type { Live, Spine, Value } from "./dependent-terms.ts";

type Branch = (handler: Value, args: readonly Value[]) => IrExpr;
type Arm = { pattern: IrPattern; body: IrExpr };

function pattern(terms: Terms, ctor: string, repr: IrType) {
  const fields: Live[] = [];
  const bind = (type: IrType) => {
    const name = terms.fresh();
    fields.push({ expr: variable(name), layout: plain(type) });
    return name;
  };
  const result = (pattern: IrPattern) => ({ pattern, fields });
  switch (ctor) {
    case "Nil": return result({ kind: "ListNil" });
    case "Con":
      if (repr.kind !== "List") unsupported(ctor, "expected list");
      return result({ kind: "ListCons", head: bind(repr.inner), tail: bind(repr) });
    case "Zero": return result({ kind: "NatZero" });
    case "Succ": return result({ kind: "NatSucc", bind: bind(nat) });
    case "True":
    case "False": return result({ kind: "Bool", value: ctor === "True" });
    default: return unsupported(ctor, "unsupported case split");
  }
}

// A Mat consumes one parameter and prepends its constructor fields to the
// remaining spine. Its handlers may themselves be Mat (nested patterns).
export function cases(terms: Terms, spine: Spine, branch: Branch): IrExpr {
  const { term, env, args } = spine;
  if (term.$ !== "Mat") unsupported(term.$, "expected a match");
  const scrutinee = terms.head(at(args, 0));
  const rest = args.slice(1);
  if ("term" in scrutinee) {
    const ctor = scrutinee.term;
    if (ctor.$ !== "Ctr") unsupported(term.k, "match on a computed closure");
    let node = strip(term);
    while (node.$ === "Mat") {
      if (node.k === ctor.k) {
        return branch(close(node.h, env), [...ctor.x.map(x => close(x, scrutinee.env)), ...rest]);
      }
      node = strip(node.m);
    }
    if (node.$ === "Lam") return branch(close(node, env), args);
    return unsupported(ctor.k, "missing constructor arm");
  }
  const { expr, layout } = scrutinee;
  if (!stored(layout)) unsupported(term.k, "match on erased storage");
  if (layout.kind === "product") {
    if (term.k !== layout.constructor) unsupported(term.k, "mismatched constructor");
    const transparent = slots(layout).length === 1;
    const fields = layout.fields.map(({ layout: field, name }) => stored(field)
      ? { expr: transparent ? expr : variable(name), layout: field }
      : { erased: name });
    const body = branch(close(term.h, env), [...fields, ...rest]);
    if (transparent) return body;
    return { kind: "Match", scrutinee: expr, arms: [{ pattern: productPattern(layout), body }] };
  }
  const arms: Arm[] = [];
  let node = strip(term);
  while (node.$ === "Mat") {
    const { fields, pattern: pat } = pattern(terms, node.k, layout.repr);
    arms.push({ pattern: pat, body: branch(close(node.h, env), [...fields, ...rest]) });
    node = strip(node.m);
  }
  if (node.$ === "Lam") {
    arms.push({ pattern: { kind: "Wildcard" }, body: branch(close(node, env), args) });
  } else if (node.$ !== "Efq" || arms.length !== 2) {
    unsupported(term.k, "incomplete match");
  }
  return { kind: "Match", scrutinee: expr, arms };
}
