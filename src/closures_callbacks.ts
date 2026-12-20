import type { IrDef, IrExpr } from "./ir.ts";
import { bind, define, variable, type Scalar, type Source } from "./closures_ir.ts";
import { Bend2RattleUnsupportedError as Unsupported } from "./unsupported.ts";

interface Callback {
  readonly entry: string;
  readonly request: Source;
  readonly input: Scalar;
  readonly output: Scalar;
  readonly requires: string;
  readonly ensures: string;
  readonly check: IrDef;
}

function predicate(defs: ReadonlyMap<string, Source>, name: string, types: readonly Scalar[]): string {
  const d = defs.get(name);
  if (!d || d.result.kind !== "Bool" || d.params.length !== types.length ||
      d.params.some((p, i) => p.type.kind !== types[i]?.kind)) {
    throw new Unsupported(name, `callback contract requires (${types.map(t => t.kind).join(", ")}) -> Bool`);
  }
  return name;
}

// Split precisely one affine tail invocation. The remaining checked term
// computes the request. Its original indices still refer to the original
// surrounding Lam nodes; the removed callback is never in their scope.
function callback(defs: ReadonlyMap<string, Source>, d: Source): Callback {
  const [fn, ...params] = d.params;
  const body = d.body;
  if (body.$ !== "Lam" || fn?.type.kind !== "Adt" || fn.type.input.kind === "Adt" ||
      fn.type.output.kind === "Adt" || d.result.kind !== fn.type.output.kind ||
      params.some(p => p.type.kind === "Adt") || !params.length) {
    throw new Unsupported(d.name, "expected one leading affine scalar callback and scalar request parameters");
  }
  const { input, output } = fn.type;
  const strip = (t: Source["body"], left: number): Source["body"] => {
    if (left && t.$ === "Lam") return { ...t, f: strip(t.f, left - 1) };
    if (!left && t.$ === "App" && t.f.$ === "Var" && t.f.i === body.i) return t.x;
    throw new Unsupported(d.name, "callback must be invoked once in tail position");
  };
  const id = d.name.slice("external_".length);
  const request = { name: `b2r_request_${id}`, params, result: input, body: strip(body.f, params.length) };
  const requires = predicate(defs, `requires_${id}`, [input]);
  const ensures = predicate(defs, `ensures_${id}`, [input, output]);

  // The kernel, not the host, decides whether an observed result is released.
  // Recheck the precondition so even direct calls cannot elicit Some outside
  // the advertised domain.
  const x = variable("p0");
  const y = variable("p1");
  const condition: IrExpr = { kind: "Prim", op: "Bool.and", args: [
    { kind: "Call", fn: requires, args: [x] }, { kind: "Call", fn: ensures, args: [x, y] },
  ] };
  const result = { kind: "Maybe", inner: output } as const;
  const check = define({
    name: `b2r_check_${id}`, params: [bind("p0", input), bind("p1", output)],
  }, result, {
    kind: "If", resultType: result, cond: condition,
    thenBranch: { kind: "SomeLit", value: y }, elseBranch: { kind: "NoneLit", inner: output },
  });
  return { entry: d.name, request, input, output, requires, ensures, check };
}

export function split(entries: readonly Source[]) {
  const defs = new Map(entries.filter(d => !d.name.startsWith("external_")).map(d => [d.name, d]));
  const callbacks = entries.filter(d => d.name.startsWith("external_")).map(d => callback(defs, d));
  for (const name of defs.keys()) {
    if (/^(requires|ensures)_/.test(name) && !callbacks.some(c => name === c.requires || name === c.ensures)) {
      throw new Unsupported(name, "orphan callback contract");
    }
  }
  return { defs: [...defs.values()], callbacks };
}

function machine(type: Scalar): string {
  return type.kind === "Bool" ? "bool" : "u64";
}

export function emitPointers(callbacks: readonly Callback[]): string {
  const functions = callbacks.map(c => {
    const args = c.request.params.map(p => {
      if (p.type.kind === "Adt") throw new Unsupported(c.entry, "non-scalar request");
      return `${p.name}: ${machine(p.type)}`;
    });
    const values = c.request.params.map(p => p.name).join(", ");
    const ret = machine(c.output);
    return `#[unconfined]
pub fn ${c.entry}(callback: fn(${machine(c.input)}) -> ${ret}, ${args.join(", ")}) -> Option<${ret}> {
    let request = kernel::${c.request.name}(${values});
    if !kernel::${c.requires}(request) {
        return None;
    }
    let observed = callback(request);
    kernel::${c.check.rustName}(request, observed)
}`;
  });
  return `#![dialect(Rust)]\n\nuse crate::kernel;\n\n${functions.join("\n\n")}\n`;
}
