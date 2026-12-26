import type { IrDef, IrExpr } from "../ir.ts";
import type { BendDef, BendExpr, BendList } from "./preconditions.mjs";
import { mentions, unsupportedExpression } from "../mentions.ts";

export function toBendList<T>(xs: readonly T[]): BendList<T> {
  return xs.reduceRight<BendList<T>>((tail, head) => ({ $: "Con", head, tail }), { $: "Nil" });
}

function hasSequentialDep(bindings: readonly { name: string; value: IrExpr }[]): boolean {
  const prior = new Set<string>();
  for (const b of bindings) {
    if (prior.size > 0 && mentions(b.value, (x) => x.kind === "Var" && prior.has(x.name))) return true;
    prior.add(b.name);
  }
  return false;
}

export function makeCodec(fnToId: ReadonlyMap<string, number>) {
  // 1-based node table; id 0 is reserved for nodes synthesized by the Bend pass.
  const nodes: (IrExpr | undefined)[] = [undefined];
  const varIds = new Map<string, number>();

  const store = (e: IrExpr): number => {
    const id = nodes.length;
    nodes.push(e);
    return id;
  };

  const varId = (name: string): number => {
    let id = varIds.get(name);
    if (id === undefined) {
      id = varIds.size + 1;
      varIds.set(name, id);
    }
    return id;
  };

  const encodeSeq = (items: readonly IrExpr[]): BendExpr =>
    items.reduceRight<BendExpr>((tail, item) => ({ $: "SeqCons", head: encodeExpr(item), tail }), { $: "SeqNil" });

  const encodeBinds = (bindings: readonly { name: string; value: IrExpr }[]): BendExpr => {
    return bindings.reduceRight<BendExpr>((rest, b, i) => ({
      $: "BindCons", bind_id: i + 1, var_id: varId(b.name), val: encodeExpr(b.value), rest,
    }), { $: "BindNil" });
  };

  const encodeArms = (arms: readonly { body: IrExpr }[]): BendExpr => {
    return arms.reduceRight<BendExpr>((rest, arm, i) => ({
      $: "ArmCons", arm_id: i + 1, tag: i + 1, body: encodeExpr(arm.body), rest,
    }), { $: "ArmNil" });
  };

  const encodeExpr = (e: IrExpr): BendExpr => {
    const id = store(e);
    switch (e.kind) {
      case "Prim":
        if (e.op === "Nat.add" || e.op === "Nat.mul") {
          const [a, b] = e.args;
          if (!a || !b || e.args.length !== 2) throw new Error(`preconditions codec: expected two operands for ${e.op}`);
          return { $: e.op === "Nat.add" ? "Add" : "Mul", id, a: encodeExpr(a), b: encodeExpr(b) };
        }
        return { $: "OpApp", id, args: encodeSeq(e.args) };
      case "Ctor":
        return { $: "OpApp", id, args: encodeSeq(e.args) };
      case "Call":
        return { $: "Call", id, fn: fnToId.get(e.fn) ?? 0, args: encodeSeq(e.args) };
      case "Impossible":
        return { $: "Impossible", id };
      case "If":
        return { $: "If", id, cond: encodeExpr(e.cond), yes: encodeExpr(e.thenBranch), no: encodeExpr(e.elseBranch) };
      case "Let":
        if (e.bindings.length === 1 && e.bindings[0]) {
          const b = e.bindings[0];
          return { $: "Let", id, var_id: varId(b.name), val: encodeExpr(b.value), body: encodeExpr(e.body) };
        }
        if (!e.parallel && hasSequentialDep(e.bindings)) {
          return e.bindings.reduceRight<BendExpr>((body, b) => {
            const stepId = store({ ...e, bindings: [b] });
            return { $: "Let", id: stepId, var_id: varId(b.name), val: encodeExpr(b.value), body };
          }, encodeExpr(e.body));
        }
        return { $: "ParLet", id, binds: encodeBinds(e.bindings), body: encodeExpr(e.body) };
      case "Match":
        return { $: "Match", id, scrut: encodeExpr(e.scrutinee), arms: encodeArms(e.arms) };
      case "SomeLit":
        return { $: "OpApp", id, args: encodeSeq([e.value]) };
      case "ListLit":
        return { $: "OpApp", id, args: encodeSeq(e.items) };
      case "ListCons":
        return { $: "OpApp", id, args: encodeSeq([e.head, e.tail]) };
      case "Var":
      case "BoolLit":
      case "NatLit":
      case "U32Lit":
      case "F32Lit":
      case "StrLit":
      case "NoneLit":
      case "ListNil":
        return { $: "Leaf", id };
      default: return unsupportedExpression(e);
    }
  };

  function expectNode<K extends IrExpr["kind"]>(id: number, kind: K): Extract<IrExpr, { kind: K }>;
  function expectNode(id: number, kind: IrExpr["kind"]): IrExpr {
    const node = nodes[id];
    if (!node || node.kind !== kind) {
      throw new Error(`preconditions codec: expected ${kind} at id ${id}, got ${node?.kind ?? "missing"}`);
    }
    return node;
  }

  const decodeSource = (e: BendExpr): IrExpr => {
    if (e.$ === "Pow2") return { kind: "NatLit", value: 1n << BigInt(e.bits) };
    if ("id" in e && e.id > 0) {
      const node = nodes[e.id];
      if (node) return node;
    }
    throw new Error(`preconditions codec: unexpected source expression ${e.$}`);
  };

  const decodeArms = (
    origArms: Extract<IrExpr, { kind: "Match" }>["arms"],
    bendArms: BendExpr,
    decodeBody: (b: BendExpr) => IrExpr,
  ) => {
    const out: Extract<IrExpr, { kind: "Match" }>["arms"] = [];
    let cur = bendArms;
    for (const orig of origArms) {
      if (cur.$ !== "ArmCons") throw new Error(`preconditions codec: expected ArmCons, got ${cur.$}`);
      out.push({ ...orig, body: decodeBody(cur.body) });
      cur = cur.rest;
    }
    if (cur.$ !== "ArmNil") throw new Error(`preconditions codec: trailing match arm ${cur.$}`);
    return out;
  };

  const decodeSpine = (
    e: BendExpr,
    resultKind: "Bool" | "Nat",
    derivedFn: (fnId: number, sourceName: string) => string,
  ): IrExpr => {
    const go = (x: BendExpr): IrExpr => {
      switch (x.$) {
        case "BoolVal":
          return { kind: "BoolLit", value: x.val };
        case "NatVal":
          return { kind: "NatLit", value: BigInt(x.val) };
        case "And":
        case "Add": {
          // A flat argument list can produce one check per item. Preserve
          // Bend's right fold without spending one stack frame per check.
          const op = x.$ === "And" ? "Bool.and" : "Nat.add";
          const parts = [go(x.a)];
          let tail = x.b;
          while (tail.$ === x.$) {
            parts.push(go(tail.a));
            tail = tail.b;
          }
          return parts.reduceRight<IrExpr>((rest, part) => ({ kind: "Prim", op, args: [part, rest] }), go(tail));
        }
        case "Lt":
          return { kind: "Prim", op: "Nat.is_lt", args: [decodeSource(x.a), decodeSource(x.b)] };
        case "DerivedCall": {
          const call = expectNode(x.id, "Call");
          return { ...call, fn: derivedFn(x.fn, call.fn) };
        }
        case "If":
          return {
            ...expectNode(x.id, "If"),
            thenBranch: go(x.yes),
            elseBranch: go(x.no),
            resultType: { kind: resultKind },
          };
        case "Let":
        case "ParLet":
          return { ...expectNode(x.id, "Let"), body: go(x.body) };
        case "Match": {
          const orig = expectNode(x.id, "Match");
          return { ...orig, arms: decodeArms(orig.arms, x.arms, go) };
        }
        default:
          throw new Error(`preconditions codec: unexpected derived node ${x.$}`);
      }
    };
    return go(e);
  };

  return { encodeExpr, decodeSpine };
}

export function encodeDefs(defs: readonly IrDef[]) {
  const codec = makeCodec(new Map(defs.map((d, i) => [d.shortName, i + 1])));
  const encoded = toBendList(defs.map((def, i): BendDef => ({
    $: "Def", fn: i + 1, antt_name: def.anttName, body: codec.encodeExpr(def.body),
  })));
  return { codec, encoded };
}
