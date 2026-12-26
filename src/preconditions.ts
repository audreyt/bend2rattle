import type { IrDef, IrExpr, IrModule, IrType } from "./ir.ts";
import type { StructuralTypes } from "./structural.ts";
import { encodeDefs, makeCodec, toBendList } from "./guards/codec.ts";
import G from "./guards/preconditions.mjs";
import { mentions, unsupportedExpression } from "./mentions.ts";
export { mentions };

// A later argument can grow without bound. Count this call plus every
// recursive call below it instead of packing the argument sizes into a Nat.
export function callCount(def: IrDef, group: ReadonlySet<string> = new Set([def.shortName])): IrDef {
  const shortName = `${def.shortName} calls`;
  // Bend counts one target. Give the entire recursive group that id, then
  // recover the particular callee from the source node of each counted call.
  const codec = makeCodec(new Map([...group].map((name) => [name, 1])));
  const body = G.call_count_body(codec.encodeExpr(def.body), 1);
  return {
    ...def, shortName, anttName: `${def.anttName}-calls`, returnType: { kind: "Nat" },
    body: codec.decodeSpine(body, "Nat", (_, name) => `${name} calls`), calls: new Set(),
  };
}

// Hoisting precedes array lowering. Use the same Bend analysis here, but
// derive the final guards from the rewritten module at emission time.
function analyze(defs: readonly IrDef[]) {
  const { codec, encoded } = encodeDefs(defs);
  const tree = G.compute_needed(encoded);
  const needed = new Set<string>();
  if (tree.$ === "NNode") {
    defs.forEach((def, i) => {
      if (G.nat_has(tree, i + 1)) needed.add(def.shortName);
    });
  }
  return { needed, needsGuard: (e: IrExpr) => G.expr_needs(codec.encodeExpr(e), tree) };
}

/** The definitions that compute a sum, product, impossible branch, or call another guarded one. */
export function guardedDefs(ir: Pick<IrModule, "defs">): Set<string> {
  return analyze(ir.defs).needed;
}

// Primitives whose AnTT model puts an operand inside a cond branch even though
// Rust evaluates it unconditionally. Binding a guarded operand first keeps the
// spec and its `_fits` guard aligned without weakening guard checking.
const HIDDEN_OPERAND: Readonly<Record<string, { readonly index: number; readonly type: IrType }>> = {
  "U32.div": { index: 0, type: { kind: "U32" } },
  "U32.mod": { index: 0, type: { kind: "U32" } },
  "U32.shln": { index: 0, type: { kind: "U32" } },
  "U32.shrn": { index: 0, type: { kind: "U32" } },
  "F32.atan2": { index: 1, type: { kind: "F32" } },
};

const isMatch = (e: IrExpr): boolean => e.kind === "Let" ? isMatch(e.body) : e.kind === "Match";

/** Bind guarded operands of conditional primitives before the primitive itself. */
export function hoistGuardedOperands(ir: IrModule, types: StructuralTypes): void {
  const { needed, needsGuard } = analyze(ir.defs);
  if (!needed.size) return;
  for (const def of ir.defs) {
    if (!needed.has(def.shortName)) continue;
    const locals = types.names.locals(def.params.map((p) => p.rustName));
    mentions(def.body, (e) => {
      if (e.kind === "Var") locals.claim(e.name);
      else if (e.kind === "Let") for (const b of e.bindings) locals.claim(b.name);
      else if (e.kind === "Match") {
        for (const a of e.arms) {
          if (a.pattern.kind === "Ctor") for (const b of a.pattern.binds) locals.claim(b);
          else if (a.pattern.kind === "ListCons") {
            locals.claim(a.pattern.head);
            locals.claim(a.pattern.tail);
          } else if ("bind" in a.pattern && a.pattern.bind) locals.claim(a.pattern.bind);
        }
      }
      return false;
    });
    const rewrite = (e: IrExpr): IrExpr => {
      switch (e.kind) {
        case "Prim": {
          const args = e.args.map(rewrite);
          const hidden = HIDDEN_OPERAND[e.op];
          const operand = hidden && args[hidden.index];
          if (!hidden || !operand || operand.kind === "Var" || !needsGuard(operand)) {
            return args.every((a, i) => a === e.args[i]) ? e : { ...e, args };
          }
          const bindings: Extract<IrExpr, { kind: "Let" }>["bindings"] = [];
          const next = [...args];
          // Preserve left-to-right evaluation when hoisting a later operand.
          if (hidden.index > 0) {
            for (let i = 0; i < hidden.index; i++) {
              const prev = next[i]!;
              if (prev.kind === "Var" || prev.kind === "NatLit" || prev.kind === "U32Lit" || prev.kind === "F32Lit" || prev.kind === "BoolLit") continue;
              const name = locals.claim("b2r_arg");
              bindings.push({ name, value: prev, ...(isMatch(prev) ? { type: hidden.type } : {}) });
              next[i] = { kind: "Var", name };
            }
          }
          const name = locals.claim("b2r_arg");
          bindings.push({ name, value: operand, ...(isMatch(operand) ? { type: hidden.type } : {}) });
          next[hidden.index] = { kind: "Var", name };
          return { kind: "Let", bindings, body: { ...e, args: next } };
        }
        case "Call":
        case "Ctor": {
          const args = e.args.map(rewrite);
          return args.every((a, i) => a === e.args[i]) ? e : { ...e, args };
        }
        case "SomeLit": {
          const value = rewrite(e.value);
          return value === e.value ? e : { ...e, value };
        }
        case "ListLit": {
          const items = e.items.map(rewrite);
          return items.every((a, i) => a === e.items[i]) ? e : { ...e, items };
        }
        case "ListCons": {
          const head = rewrite(e.head);
          const tail = rewrite(e.tail);
          return head === e.head && tail === e.tail ? e : { ...e, head, tail };
        }
        case "If": {
          const [cond, thenBranch, elseBranch] = [rewrite(e.cond), rewrite(e.thenBranch), rewrite(e.elseBranch)];
          return cond === e.cond && thenBranch === e.thenBranch && elseBranch === e.elseBranch ? e : { ...e, cond, thenBranch, elseBranch };
        }
        case "Let": {
          const bindings = e.bindings.map((b) => {
            const value = rewrite(b.value);
            return value === b.value ? b : { ...b, value };
          });
          const body = rewrite(e.body);
          return body === e.body && bindings.every((b, i) => b === e.bindings[i]) ? e : { ...e, bindings, body };
        }
        case "Match": {
          const scrutinee = rewrite(e.scrutinee);
          const arms = e.arms.map((a) => {
            const body = rewrite(a.body);
            return body === a.body ? a : { ...a, body };
          });
          return scrutinee === e.scrutinee && arms.every((a, i) => a === e.arms[i]) ? e : { ...e, scrutinee, arms };
        }
        case "Impossible": // Its value is a spec placeholder, not evaluated.
        case "Var":
        case "BoolLit":
        case "NatLit":
        case "U32Lit":
        case "F32Lit":
        case "StrLit":
        case "NoneLit":
        case "ListNil":
          return e;
        default: return unsupportedExpression(e);
      }
    };
    def.body = rewrite(def.body);
  }
}

/** The conditions, by the short name of the function that each belongs to. */
export function preconditions(ir: Pick<IrModule, "defs" | "limitDefs" | "predicates" | "adts" | "trees" | "support">): ReadonlyMap<string, IrDef> {
  const { codec, encoded } = encodeDefs(ir.defs);
  const taken = new Set([
    ...ir.defs.map((d) => d.anttName),
    ...(ir.limitDefs?.map((d) => d.anttName) ?? []),
    ...(ir.predicates?.map((p) => p.anttName) ?? []),
    ...ir.adts.flatMap((a) => [a.shortName, ...a.ctors.map((c) => c.shortName)]),
    ...(ir.trees?.sizes.values() ?? []),
    ...ir.adts.flatMap((a) => a.anyName ?? []),
    ...Object.values(ir.support ?? {}),
    ...ir.defs.flatMap((d) => d.params.map((p) => p.rustName)),
  ]);
  // Base has a Nat.read.fits. No name in Bend has a space.
  const nameOf = (id: number) => {
    const target = ir.defs[id - 1];
    if (!target) throw new Error(`preconditions codec: unknown guard callee id ${id}`);
    return `${target.shortName} fits`;
  };
  const conditions = new Map<string, IrDef>();
  for (let cur = G.derive_preconditions(encoded, toBendList([...taken])); cur.$ === "Con"; cur = cur.tail) {
    const g = cur.head;
    const def = ir.defs[g.fn - 1];
    if (!def) throw new Error(`preconditions codec: unknown def id ${g.fn}`);
    conditions.set(def.shortName, {
      ...def, shortName: nameOf(g.fn), anttName: g.antt_name, returnType: { kind: "Bool" },
      body: codec.decodeSpine(g.body, "Bool", nameOf), calls: new Set(),
    });
  }
  return conditions;
}
