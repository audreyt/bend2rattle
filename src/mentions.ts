import type { IrExpr } from "./ir.ts";

export function unsupportedExpression(expr: never): never {
  const node: unknown = expr;
  const kind = typeof node === "object" && node !== null && "kind" in node ? node.kind : node;
  throw new Error(`preconditions codec: unsupported IR expression ${String(kind)}`);
}

// The compiler loader uses the literal pool before the guard runtime exists.
// Keep this traversal independent of the generated module.
type Input = IrExpr | readonly IrExpr[] | Extract<IrExpr, { kind: "Match" }>["arms"];

/** Visit expressions, not patterns or type annotations with similar tags. */
export function mentions(node: Input, test: (e: IrExpr) => boolean): boolean {
  if (!("kind" in node)) return node.some((x) => mentions("kind" in x ? x : x.body, test));
  if (test(node)) return true;
  switch (node.kind) {
    case "Prim":
    case "Call":
    case "Ctor": return mentions(node.args, test);
    case "If": return mentions(node.cond, test) || mentions(node.thenBranch, test) || mentions(node.elseBranch, test);
    case "Let": return node.bindings.some((b) => mentions(b.value, test)) || mentions(node.body, test);
    case "Match": return mentions(node.scrutinee, test) || mentions(node.arms, test);
    case "SomeLit":
    case "Impossible": return mentions(node.value, test);
    case "ListLit": return mentions(node.items, test);
    case "ListCons": return mentions(node.head, test) || mentions(node.tail, test);
    case "Var":
    case "BoolLit":
    case "NatLit":
    case "U32Lit":
    case "F32Lit":
    case "StrLit":
    case "NoneLit":
    case "ListNil": return false;
    default: return unsupportedExpression(node);
  }
}
