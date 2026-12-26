import type { IrAdt, IrDef, IrExpr, IrLaw, IrModule, IrType } from "./ir.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";

const U32_MAX = 0xffff_ffff;

export function rejectString(ctx: string, reason: string): never {
  throw new Bend2RattleUnsupportedError(ctx, `Lean String.eq readers (only UInt32 character domain limits): ${reason}`);
}

export function stringWord(expr: IrExpr | undefined): boolean {
  return expr?.kind === "U32Lit" && Number.isInteger(expr.value) && expr.value >= 0 && expr.value <= U32_MAX;
}

export function isText(type: IrType | undefined, text: IrAdt): boolean {
  return type?.kind === "Adt" && type.name === text.shortName && !type.typeArgs?.length;
}

export interface LeanStringReader {
  readonly text: IrAdt;
  readonly eq: IrDef;
  readonly charEq: IrDef;
  readonly bound?: IrDef;
}

const variable = (x: IrExpr | undefined, name: string | undefined): boolean =>
  x?.kind === "Var" && x.name === name && name !== "_";

// This is the one domain predicate entailed by the representation:
// bound(nil) = true; bound(cons h t) = (h ≤ 2^32-1 && bound(t)).
// Check the actual body and binding edges, never a helper's generated name.
function intrinsicBound(def: IrDef, text: IrAdt, nil: string, cons: string): boolean {
  const { params, body } = def;
  if (def.typeParams?.length || params.length !== 1 || !isText(params[0]?.type, text) ||
      def.returnType.kind !== "Bool" || body.kind !== "Match" || body.arms.length !== 2 ||
      !variable(body.scrutinee, params[0]?.rustName)) return false;
  const empty = body.arms.find(({ pattern: p }) => p.kind === "Ctor" && p.adt === text.shortName &&
    p.ctor === nil && p.binds.length === 0);
  const step = body.arms.find(({ pattern: p }) => p.kind === "Ctor" && p.adt === text.shortName &&
    p.ctor === cons && p.binds.length === 2);
  if (empty?.body.kind !== "BoolLit" || !empty.body.value || step?.pattern.kind !== "Ctor" ||
      step.body.kind !== "Prim" || step.body.op !== "Bool.and" || step.body.args.length !== 2) return false;
  const [head, tail] = step.pattern.binds;
  const [cap, recur] = step.body.args;
  return head !== tail && cap?.kind === "Prim" && cap.op === "U32.is_le" && cap.args.length === 2 &&
    variable(cap.args[0], head) && cap.args[1]?.kind === "U32Lit" && cap.args[1].value === U32_MAX &&
    recur?.kind === "Call" && recur.fn === def.shortName && !recur.typeArgs?.length &&
    recur.args.length === 1 && variable(recur.args[0], tail);
}

export function stringReader(ir: IrModule): LeanStringReader | undefined {
  const texts = ir.adts.filter((adt) => adt.fullName === "String");
  const text = texts[0];
  if (!text) return undefined;
  const nil = text.ctors.find((ctor) => ctor.fullName === "SNil");
  const cons = text.ctors.find((ctor) => ctor.fullName === "SCon");
  if (!ir.structural || texts.length !== 1 || text.ctors.length !== 2 || nil?.fields.length !== 0 ||
      cons?.fields.length !== 2 || cons.fields[0]?.type.kind !== "Char" || !isText(cons.fields[1]?.type, text)) {
    rejectString(text.shortName, "expected the structural Base.String layout SNil | SCon(Char, String)");
  }
  const eq = ir.defs.find((d) => d.fullName === "String.eq");
  const charEq = ir.defs.find((d) => d.fullName === "Char.is_eq");
  if (!eq || eq.params.length !== 2 || !eq.params.every((p) => isText(p.type, text)) || eq.returnType.kind !== "Bool" ||
      !charEq || charEq.params.length !== 2 || !charEq.params.every((p) => p.type.kind === "Char") || charEq.returnType.kind !== "Bool") {
    rejectString(text.shortName, "expected checked structural String.eq and Char.is_eq definitions; general strings and their domain limits are not supported");
  }
  const bounds = ir.limitDefs ?? [];
  const bound = bounds[0];
  if (bounds.length > 1 || (ir.limitDefByName?.size ?? 0) !== bounds.length ||
      (bound && (ir.limitDefByName?.get(bound.shortName) !== bound || ir.defByName.has(bound.shortName) ||
        !intrinsicBound(bound, text, nil.shortName, cons.shortName)))) {
    rejectString("Lean", "unrecognized domain limits; only the recursive UInt32 character bound of Base.String is intrinsic");
  }
  return { text, eq, charEq, bound };
}

export function checkStringLawLimits(law: IrLaw, reader: LeanStringReader): void {
  const pending = new Set(law.binders.filter((b) => isText(b.type, reader.text)).map((b) => b.name));
  for (const limit of law.limits ?? []) {
    const { lhs, rhs } = limit;
    if (!reader.bound || limit.kind !== "Eq" || limit.differs || limit.eqType.kind !== "Bool" ||
        rhs.kind !== "BoolLit" || !rhs.value || lhs.kind !== "Call" || lhs.fn !== reader.bound.shortName ||
        lhs.typeArgs?.length || lhs.args.length !== 1 || lhs.args[0]?.kind !== "Var" || !pending.delete(lhs.args[0].name)) {
      rejectString(`law ${law.shortName}`, "domain limits must be precisely the checked character bound on each String binder");
    }
  }
  if (pending.size) rejectString(`law ${law.shortName}`, "missing String binder domain limits");
}
