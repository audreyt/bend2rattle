// What a kernel is made of: the definitions that a `!` call reaches, and for each
// whether a GPU can run it as a function. WGSL has no recursion, so a definition
// that needs a stack is cut into segments, and its calls must stand where a segment ends.
import type { IrDef, IrExpr, IrModule, IrType } from "./ir.ts";
import { components } from "./graph.ts";
import { Layout, refuse } from "./gpu_layout.ts";
import { checkPrimitive, rounds, usesElementary } from "./gpu_prims.ts";
import { baseOp, free, onlyLast, parts, prune, some, walk, type Let } from "./gpu_terms.ts";
import { runtimeName } from "./names.ts";

export interface Planned {
  readonly def: IrDef;
  readonly index: number;
  body: IrExpr;
  /** It becomes a WGSL function: nothing in it needs a stack. */
  flat: boolean;
  /** Its last step is a call of itself, which is a loop. */
  loops: boolean;
  /** It or a flat function it calls allocates an array. */
  allocs: boolean;
  /** It can suspend (needs a stack, loops, or calls something that can). */
  pauses: boolean;
  /** A self-tail-recursive function whose other callees never pause: one register-loop segment. */
  loopSeg: boolean;
}

export interface Plan {
  readonly ir: IrModule;
  readonly layout: Layout;
  readonly root: Planned;
  readonly defs: ReadonlyMap<string, Planned>;
  readonly approximate: boolean;
  readonly elementary: boolean;
  readonly natDiv: boolean;
  /** The operation of Base that a definition is, if the kernel does it by itself. */
  op(def: IrDef): string | undefined;
  /** Whether a call in it needs a stack, so that the lane has to leave the segment. */
  suspends(e: IrExpr): boolean;
}

const UNSIZED: Readonly<Record<string, string>> = {
  StrLit: "String", NoneLit: "Maybe", SomeLit: "Maybe", ListLit: "List", ListNil: "List", ListCons: "List",
};
const literal = (e: IrExpr) => e.kind === "Var" || e.kind === "BoolLit" || e.kind === "NatLit" || e.kind === "U32Lit" || e.kind === "F32Lit";

/** The second part of a pair is dropped where `e` matches on it. */
function dropsSecond(e: IrExpr, name?: string): e is Extract<IrExpr, { kind: "Match" }> {
  if (e.kind !== "Match" || e.arms.length !== 1) return false;
  const { pattern, body } = e.arms[0]!;
  const old = pattern.kind === "Ctor" && pattern.binds.length === 2 ? pattern.binds[1]! : undefined;
  if (old === undefined || free(body).has(old)) return false;
  return name === undefined || (e.scrutinee.kind === "Var" && e.scrutinee.name === name && !free(body).has(name));
}

/**
 * An atomic gives back the item from before it. With other lanes at work that is not
 * the item of Bend's order, so a kernel may only drop it.
 */
function checkAtomics(plan: Plan): void {
  const atomic = (e: IrExpr) => e.kind === "Call" && plan.op(plan.ir.defByName.get(e.fn)!)?.startsWith("atomic.");
  const visit = (e: IrExpr, dropped: boolean, escaping: Set<string>): void => {
    switch (e.kind) {
      case "Var":
        if (!dropped) escaping.add(e.name);
        return;
      case "Call": {
        if (atomic(e) && !dropped) refuse("it uses the old value of an atomic");
        const callee = plan.defs.get(e.fn);
        e.args.forEach((a, i) => visit(a, callee !== undefined && dropsSecond(callee.body, callee.def.params[i]?.rustName), escaping));
        return;
      }
      case "Match":
        visit(e.scrutinee, dropsSecond(e), escaping);
        for (const a of e.arms) visit(a.body, dropped, escaping);
        return;
      case "If":
        visit(e.cond, false, escaping);
        visit(e.thenBranch, dropped, escaping);
        visit(e.elseBranch, dropped, escaping);
        return;
      case "Let": {
        visit(e.body, dropped, escaping);
        for (const b of e.bindings.toReversed()) visit(b.value, !escaping.has(b.name), escaping);
        return;
      }
      default:
        for (const part of parts(e)) visit(part, false, escaping);
    }
  };
  for (const p of plan.defs.values()) visit(p.body, false, new Set());
}

function reach(ir: IrModule, layout: Layout, root: IrDef, op: Plan["op"]) {
  const defs = new Map<string, Planned>();
  let approximate = false;
  let elementary = false;
  let natDiv = false;
  const check = (e: IrExpr): void => {
    if (e.kind in UNSIZED) refuse(`it has a ${UNSIZED[e.kind]}, which has no fixed size`);
    if (e.kind === "Prim") {
      checkPrimitive(e.op);
      approximate ||= rounds(e.op);
      elementary ||= usesElementary(e.op);
      natDiv ||= e.op === "Nat.div" || e.op === "Nat.mod";
    } else if (e.kind === "Ctor") {
      if (layout.isArray(e.adt)) refuse("it builds an array from its halves");
      if (layout.isRecursive(e.adt)) {
        if (!layout.rec(e.adt).ctors.some((c) => c.shortName === e.ctor)) refuse(`it has the unknown constructor ${e.ctor}`);
      } else layout.ctor(e.adt, e.ctor);
    } else if (e.kind === "Match") {
      for (const { pattern } of e.arms) {
        if (pattern.kind === "Ctor" && layout.isArray(pattern.adt)) refuse("it takes an array apart into its halves");
        if (pattern.kind === "Ctor") {
          if (layout.isRecursive(pattern.adt)) {
            if (!layout.rec(pattern.adt).ctors.some((c) => c.shortName === pattern.ctor)) refuse(`it has the unknown constructor ${pattern.ctor}`);
          } else layout.ctor(pattern.adt, pattern.ctor);
        }
      }
    } else if (e.kind === "Call") {
      visit(ir.defByName.get(e.fn) ?? refuse(`it calls ${e.fn}, which this module does not define`));
    }
  };
  const visit = (def: IrDef): void => {
    if (defs.has(def.shortName)) return;
    for (const type of [...def.params.map((p) => p.type), def.returnType]) layout.width(type);
    const array = op(def);
    if (array === "atomic.fadd" || array === "atomic.exch" || array === "atomic.cas") {
      refuse(`it uses ${def.shortName}, whose answer depends on the order of the lanes`);
    }
    if (array) return;
    const planned: Planned = { def, index: defs.size, body: prune(def.body), flat: true, loops: false, allocs: false, pauses: false, loopSeg: false };
    defs.set(def.shortName, planned);
    walk(planned.body, check);
  };
  visit(root);
  return { defs, approximate: () => approximate, elementary: () => elementary, natDiv: () => natDiv };
}

/**
 * The steps that one piece of code may have with all the functions that it calls in it. A GPU
 * compiler puts a copy of a function at each call: sixteen calls of a function that calls eight
 * others three times over took SwiftShader more than a minute, and Chrome then ends its GPU process.
 */
const INLINE = 400;

/**
 * A definition is flat if it recurses only by a last call of itself, and all that it calls is flat.
 * One whose copies would make its callers too large is not flat either: a segment is there once.
 */
function sort(defs: ReadonlyMap<string, Planned>, op: Plan["op"], ir: IrModule, layout: Layout): void {
  const sites = (name: string) => {
    const found = new Map<string, number>();
    walk(defs.get(name)!.body, (e) => {
      if (e.kind === "Call" && !op(ir.defByName.get(e.fn)!)) found.set(e.fn, (found.get(e.fn) ?? 0) + 1);
    });
    return found;
  };
  const groups = components(defs.keys(), (name) => sites(name).keys());
  const apart = new Set<string>();
  const pass = (): boolean => {
    const cost = new Map<string, number>();
    for (const group of groups) {
      const [name] = group;
      const own = defs.get(name!)!;
      const inner = sites(name!);
      const loops = group.length === 1 && inner.has(name!);
      const flat = group.length === 1 && !apart.has(name!) && (!loops || onlyLast(own.body, name!))
        && [...inner.keys()].every((callee) => callee === name || defs.get(callee)!.flat);
      for (const member of group) {
        defs.get(member)!.flat = flat;
        let steps = 0;
        walk(defs.get(member)!.body, (e) => {
          if (e.kind === "Prim" || e.kind === "Call" || e.kind === "If" || e.kind === "Match") steps++;
        });
        const copies = [...sites(member)].filter(([callee]) => defs.get(callee)!.flat && !group.includes(callee))
          .map(([callee, count]) => [callee, count * cost.get(callee)!] as const).sort((a, b) => b[1] - a[1]);
        const total = copies.reduce((sum, [, c]) => sum + c, steps);
        const [worst] = copies;
        if (total > INLINE && worst && worst[1] >= INLINE / 4) {
          apart.add(worst[0]);
          return true;
        }
        cost.set(member, total);
      }
      own.loops = flat && loops;
    }
    return false;
  };
  while (pass());
  // A flat loop nested inside another flat loop (e.g. mit inside hchunk, row inside dp) stays flat
  // so its outer loop compiles as a single register-loop segment instead of stack-spilling on every step.
  const nestedLoop = new Set<string>();
  for (const group of groups.toReversed()) {
    for (const member of group) {
      const own = defs.get(member)!;
      if (!own.flat) continue;
      if (own.loops || nestedLoop.has(member)) {
        for (const callee of sites(member).keys()) {
          if (callee !== member && defs.get(callee)!.flat) nestedLoop.add(callee);
        }
      }
    }
  }
  for (const group of groups) {
    for (const member of group) {
      const own = defs.get(member)!;
      const inner = sites(member);
      const outerLoop = own.flat && own.loops && !nestedLoop.has(member);
      own.pauses = !own.flat || outerLoop || [...inner.keys()].some((callee) => callee !== member && defs.get(callee)!.pauses);
      own.loopSeg = outerLoop && tailOnly(own.body, (callee) => callee !== member && defs.get(callee)?.pauses === true);
    }
    if (!group.every((member) => defs.get(member)!.flat)) continue;
    let allocs = false;
    for (const member of group) {
      walk(defs.get(member)!.body, (e) => {
        if (e.kind !== "Call") return;
        const kind = op(ir.defByName.get(e.fn)!);
        const callee = defs.get(e.fn);
        if (kind === "new" || kind === "clone" || (kind === undefined && callee?.allocs && layout.hasArray(callee.def.returnType))) allocs = true;
      });
    }
    for (const member of group) defs.get(member)!.allocs = allocs;
  }
}

/**
 * In a definition of segments, name each part of an expression up to the last one that
 * suspends: a value in a temporary would be gone when the lane comes back.
 */
function named(body: IrExpr, suspends: (e: IrExpr) => boolean, fresh: () => string): IrExpr {
  const held = (list: readonly IrExpr[], make: (list: IrExpr[]) => IrExpr): IrExpr => {
    const done = list.map(norm);
    const last = done.findLastIndex(suspends);
    const bindings: Let["bindings"] = [];
    const args = done.map((part, i): IrExpr => {
      if (i > last || literal(part)) return part;
      const name = fresh();
      bindings.push({ name, value: part });
      return { kind: "Var", name };
    });
    return bindings.reduceRight<IrExpr>((rest, b) => ({ kind: "Let", bindings: [b], body: rest }), make(args));
  };
  const norm = (e: IrExpr): IrExpr => {
    switch (e.kind) {
      case "Let": return { ...e, bindings: e.bindings.map((b) => ({ ...b, value: norm(b.value) })), body: norm(e.body) };
      case "If": return e.strict
        ? held([e.cond, e.thenBranch, e.elseBranch], ([cond, thenBranch, elseBranch]) =>
          ({ ...e, cond: cond!, thenBranch: thenBranch!, elseBranch: elseBranch! }))
        : held([e.cond], ([cond]) => ({ ...e, cond: cond!, thenBranch: norm(e.thenBranch), elseBranch: norm(e.elseBranch) }));
      case "Match": return held([e.scrutinee], ([scrutinee]) => ({ ...e, scrutinee: scrutinee!, arms: e.arms.map((a) => ({ ...a, body: norm(a.body) })) }));
      case "Ctor": case "Prim": case "Call": return held(e.args, (args) => ({ ...e, args }));
      default: return e;
    }
  };
  return norm(body);
}

/** Read the definitions that `fn` needs, or throw `Refused` with the reason why it is no kernel. */
export function planKernel(ir: IrModule, fn: string): Plan {
  if (!ir.structural) refuse("only a module of --structural has kernels");
  const layout = new Layout(ir);
  const isArray = (t: IrType) => t.kind === "Adt" && layout.isArray(t.name);
  const op = (def: IrDef) => baseOp(def, isArray);
  const root = ir.defByName.get(fn) ?? refuse("this module does not define it");
  if (op(root)) refuse("it is one operation of Base, which is no kernel by itself");
  const { defs, approximate, elementary, natDiv } = reach(ir, layout, root, op);
  sort(defs, op, ir, layout);
  const memo = new WeakMap<IrExpr, boolean>();
  const suspends = (e: IrExpr): boolean => {
    let known = memo.get(e);
    if (known === undefined) {
      known = (e.kind === "Call" && defs.get(e.fn)?.pauses === true) || parts(e).some(suspends);
      memo.set(e, known);
    }
    return known;
  };
  const plan: Plan = { ir, layout, root: defs.get(root.shortName)!, defs, approximate: approximate(), elementary: elementary(), natDiv: natDiv(), op, suspends };
  checkAtomics(plan);
  let count = 0;
  for (const p of defs.values()) if (p.pauses && !p.loopSeg) p.body = named(p.body, suspends, () => runtimeName(`b2r_gpu${count++}`));
  return plan;
}

/** Whether every call to any function in `names` within `e` is in tail position. */
function tailOnly(e: IrExpr, isTarget: (fn: string) => boolean): boolean {
  const calls = (x: IrExpr) => some(x, (y) => y.kind === "Call" && isTarget(y.fn));
  switch (e.kind) {
    case "Let": return !e.bindings.some((b) => calls(b.value)) && tailOnly(e.body, isTarget);
    case "If": return e.strict ? !calls(e) : !calls(e.cond) && tailOnly(e.thenBranch, isTarget) && tailOnly(e.elseBranch, isTarget);
    case "Match": return !calls(e.scrutinee) && e.arms.every((a) => tailOnly(a.body, isTarget));
    case "Call": return !e.args.some(calls);
    default: return !calls(e);
  }
}
/** Whether a value of a parallel let is worth a task of its own: it calls something. */
export const works = (e: IrExpr): boolean => some(e, (x) => x.kind === "Call");
