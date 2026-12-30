// not Bend: read-only eligibility analysis of b2r's TypeScript IR for the JS/Wasm and Python host printers.
import type { IrAdt, IrDef, IrExpr, IrModule, IrType } from "./ir.ts";
import { mentions } from "./mentions.ts";
import { NATIVE_OPERATIONS } from "./structural.ts";

/** A call of one serial export. `args` are positions in the values that the host already holds. */
export interface ForkCall {
  readonly name: string;
  readonly args: number[];
}

/**
 * One public call `name(p0, ..., pn-1)` that a host may compute as independent calls and a join.
 * A branch's `args` index p. The join's `args` index p followed by the branch results, in branch order.
 *
 * The host has to check all of p against the signature of `name` first, even a value that only the
 * join reads. Report branch failures in source order. Do not resubmit after dispatch.
 */
export interface CpuFork {
  readonly name: string;
  readonly branches: ForkCall[];
  readonly join: ForkCall;
}

type Word = "Bool" | "U32";
interface Place { readonly at: number; readonly type: Word }

// Only these two cross a worker boundary unchanged in every target. A JS number loses a Nat above
// 2^53, Python refuses one from 2^48, and a float can lose the payload of a NaN.
const word = (type: IrType): Word | undefined => type.kind === "Bool" || type.kind === "U32" ? type.kind : undefined;

/** The items by key, without those whose key occurs twice. */
function unambiguous<T>(items: readonly T[], key: (item: T) => string): Map<string, T> {
  const found = new Map<string, T>();
  const twice = new Set<string>();
  for (const item of items) {
    if (found.has(key(item))) twice.add(key(item));
    found.set(key(item), item);
  }
  for (const name of twice) found.delete(name);
  return found;
}

/** The parameter types of a first-order function on words that has at least one parameter. */
function signature(def: IrDef): Word[] | undefined {
  if (def.typeParams?.length || def.literal !== undefined || !def.params.length || !word(def.returnType)) return;
  if (unambiguous(def.params, (p) => p.rustName).size !== def.params.length) return;
  const types = def.params.flatMap((p) => p.quant === "None" ? [] : word(p.type) ?? []);
  return types.length === def.params.length ? types : undefined;
}

/** Decides which definitions compute a value from their arguments and do nothing else. */
class Purity {
  private readonly adts: ReadonlyMap<string, IrAdt>;

  constructor(private readonly ir: IrModule, private readonly defs: ReadonlyMap<string, IrDef>) {
    this.adts = unambiguous(ir.adts, (a) => a.shortName);
  }

  /** Data that a kernel can build and take apart by itself. */
  private data(type: IrType, seen: Set<string> = new Set()): boolean {
    switch (type.kind) {
      case "Bool": case "Nat": case "U32": case "Char": return true;
      case "Adt": {
        if (type.typeArgs?.length) return false;
        if (seen.has(type.name)) return true;
        seen.add(type.name);
        const adt = this.adts.get(type.name);
        return adt !== undefined && this.ir.adtByName.get(type.name) === adt &&
          !adt.typeParams?.length && !adt.handle && !adt.given && !adt.empty && !adt.union &&
          // A program, an array that a backend may update in place, or a proof held as a value.
          adt.fullName !== "IO.OP" && adt.fullName !== "Array" && adt.ctors[0]?.fullName !== "EqProof.Shown" &&
          adt.ctors.every((c) => c.fields.every((f) => this.data(f.type, seen)));
      }
      // A float's bits can show which NaN an engine made. The others are not structural IR.
      default: return false;
    }
  }

  /** The functions that a definition calls, or undefined if any part of it is not known to be pure. */
  private callees(def: IrDef): Set<string> | undefined {
    if (def.typeParams?.length || !this.data(def.returnType) ||
        !def.params.every((p) => p.quant !== "None" && this.data(p.type))) return;
    // Lowering records its calls here too. Follow these as well, in case a pass left them different.
    const calls = new Set(def.calls);
    const named = (name: string) => this.data({ kind: "Adt", name });
    const impure = mentions(def.body, (e) => {
      switch (e.kind) {
        case "Var": case "BoolLit": case "NatLit": case "U32Lit": return false;
        case "Prim": {
          if (e.op === "Nat.div" || e.op === "Nat.mod") return e.args.length !== 2;
          const op = Object.hasOwn(NATIVE_OPERATIONS, e.op) ? NATIVE_OPERATIONS[e.op] : undefined;
          return !op || op.args.length !== e.args.length || ![...op.args, op.result].every((t) => this.data(t));
        }
        case "Ctor": return Boolean(e.typeArgs?.length) || !named(e.adt);
        case "If": return !this.data(e.resultType);
        case "Let": return e.bindings.some((b) => b.type !== undefined && !this.data(b.type));
        case "Match": return e.arms.some(({ pattern: p }) => {
          switch (p.kind) {
            case "Wildcard": case "Bool": case "NatZero": case "NatSucc": return false;
            case "Ctor": return !named(p.adt);
            default: return true;
          }
        });
        case "Call":
          calls.add(e.fn);
          return Boolean(e.typeArgs?.length) || e.args.length !== this.defs.get(e.fn)?.params.length;
        // Floats, branches that only a proof rules out, nodes of the other modes, and anything new.
        default: return true;
      }
    });
    return impure ? undefined : calls;
  }

  /** Everything that these functions can run, themselves included, or undefined if any of it is not pure. */
  reach(roots: readonly string[]): ReadonlySet<string> | undefined {
    const found = new Set(roots);
    // A set also visits what is added to it on the way, once each.
    for (const name of found) {
      const def = this.defs.get(name);
      const calls = def && this.callees(def);
      if (!calls) return;
      for (const callee of calls) found.add(callee);
    }
    return found;
  }
}

/**
 * The public calls whose whole body is `a b = f(..) g(..)` and then one call `h(..)`, in the order of
 * `names`. Each of f, g and h is in `names` too, so every step is a serial export that already exists.
 * Neither a worker nor the join runs another descriptor.
 *
 * `names` has to be the scalar batch allowlist, by `shortName`. The IR no longer has the proof and
 * erased parameters of the source, so only that list can say that p has the positions of the host's call.
 */
export function cpuForks(ir: IrModule, names: readonly string[]): CpuFork[] {
  // These modules bring a store, host requests or their own workers, whichever function is called.
  // The other modes do not have the arithmetic and evaluation order of the structural one.
  if (!ir.structural || ir.shared || ir.cellStore || ir.programs?.length || ir.continueAction !== undefined || ir.lostMarks?.length ||
      ir.defs.some((d) => mentions(d.body, (e) => e.kind === "Call" && e.bang === true))) return [];

  const targets = unambiguous(ir.defs, (d) => d.rustName);
  const defs = new Map([...unambiguous(ir.defs, (d) => d.shortName)].filter(([name, d]) =>
    ir.defByName.get(name) === d && targets.get(d.rustName) === d));
  const purity = new Purity(ir, defs);
  const exposed = unambiguous(names, (name) => name);

  /** The positions of a call's arguments, if it is an exposed call on nothing but these variables. */
  const direct = (e: IrExpr, scope: ReadonlyMap<string, Place>): (ForkCall & { readonly type: Word }) | undefined => {
    // A call from the host would lose a type argument or termination evidence.
    if (e.kind !== "Call" || !exposed.has(e.fn) || e.typeArgs?.length || e.patternArgs) return;
    const def = defs.get(e.fn);
    const params = def && signature(def);
    const type = def && word(def.returnType);
    if (!params || !type || params.length !== e.args.length) return;
    const args = e.args.flatMap((arg, i) => {
      const value = arg.kind === "Var" ? scope.get(arg.name) : undefined;
      return value && value.type === params[i] ? [value.at] : [];
    });
    return args.length === params.length ? { name: e.fn, args, type } : undefined;
  };

  return [...exposed.keys()].flatMap<CpuFork>((name) => {
    const def = defs.get(name);
    const params = def && signature(def);
    const body = def?.body;
    if (!params || def.recursive || body?.kind !== "Let" || !body.parallel || body.strict || body.bindings.length < 2) return [];

    const inputs: ReadonlyMap<string, Place> = new Map(def.params.map((p, at) => [p.rustName, { at, type: params[at]! }]));
    const scope = new Map(inputs);
    const branches: ForkCall[] = [];
    for (const { name: result, value, type } of body.bindings) {
      // `inputs` has no branch result, so one branch cannot wait for another.
      const branch = direct(value, inputs);
      if (!branch || scope.has(result) || (type && word(type) !== branch.type)) return [];
      scope.set(result, { at: params.length + branches.length, type: branch.type });
      branches.push({ name: branch.name, args: branch.args });
    }
    const join = direct(body.body, scope);
    if (!join || join.type !== word(def.returnType)) return [];

    const joined = new Set(join.args);
    const used = new Set([...joined, ...branches.flatMap((b) => b.args)]);
    if (!branches.every((_, i) => joined.has(params.length + i)) || !params.every((_, i) => used.has(i))) return [];

    // Going back to `name` would make a branch need the answer that it is a part of.
    const reached = purity.reach([...branches.map((b) => b.name), join.name]);
    if (!reached || reached.has(name) || [...def.calls].some((callee) => !reached.has(callee))) return [];
    return [{ name, branches, join: { name: join.name, args: join.args } }];
  });
}
