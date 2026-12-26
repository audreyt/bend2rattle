import { components } from "./graph.ts";
import type {
  IrAdt,
  IrAdtCtor,
  IrDef,
  IrExpr,
  IrLaw,
  IrModule,
  IrPattern,
  IrPrimitiveOp,
  IrProp,
  IrType,
} from "./ir.ts";
import { checkStringLawLimits, isText, rejectString, stringReader, stringWord, type LeanStringReader } from "./lean_emit_string.ts";
import { nativeLists, type LeanList } from "./lean_emit_types.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";

export interface ValidatedLeanIr {
  readonly lists: ReadonlyMap<string, LeanList>;
  readonly adtGroups: readonly (readonly IrAdt[])[];
  readonly recursiveAdts: ReadonlySet<string>;
  readonly defGroups: readonly (readonly IrDef[])[];
  readonly recursiveDefs: ReadonlySet<string>;
  readonly actualCalls: ReadonlyMap<string, ReadonlySet<string>>;
}

/**
 * Base datatypes that represent machine words, fixed-width/indexed families,
 * text/collections, effects, or compiler-internal wrappers outside the pure
 * Lean working surface.
 */
const REJECTED_BASE_ADTS: ReadonlySet<string> = new Set([
  "Word",
  "Word.Nil",
  "Word.Con",
  "Array",
  "Map",
  "U32",
  "F32",
  "Char",
  "IO.OP",
  "Image",
  "Tool",
  "Event",
  "App",
  "#Hidden",
  "equality proof",
]);

export const SUPPORTED_LEAN_PRIMS: Readonly<Partial<Record<IrPrimitiveOp, number>>> = {
  "Bool.not": 1,
  "Bool.and": 2,
  "Bool.or": 2,
  "Bool.pick": 3,
  "Nat.add": 2,
  "Nat.sub": 2,
  "Nat.mul": 2,
  "Nat.div": 2,
  "Nat.mod": 2,
  "Nat.min": 2,
  "Nat.max": 2,
  "Nat.is_eq": 2,
  "Nat.is_lt": 2,
  "Nat.is_le": 2,
  "Nat.is_gt": 2,
  "Nat.is_ge": 2,
};

function hasLostErasedField(ctor: IrAdtCtor): string | undefined {
  if (!("lost" in ctor)) return undefined;
  const lost: unknown = ctor.lost;
  return typeof lost === "string" && lost.length > 0 ? lost : undefined;
}

function validateType(type: IrType, ir: IrModule, ctx: string, adtDeps?: Set<string>): void {
  switch (type.kind) {
    case "Bool":
    case "Nat":
      return;
    case "Adt": {
      if (type.typeArgs && type.typeArgs.length > 0) {
        throw new Bend2RattleUnsupportedError(
          ctx,
          `parameterized ADT '${type.name}' is unsupported in Lean emission`,
        );
      }
      if (!ir.adtByName.has(type.name)) {
        throw new Bend2RattleUnsupportedError(
          ctx,
          `unregistered ADT '${type.name}' in Lean emission`,
        );
      }
      adtDeps?.add(type.name);
      return;
    }
    case "U32":
    case "Char":
    case "F32":
    case "Maybe":
    case "List":
    case "TypeVar":
      if (ir.adts.some((adt) => adt.fullName === "String")) {
        rejectString(ctx, `type '${type.kind}' is outside the pure reader fragment`);
      }
      throw new Bend2RattleUnsupportedError(
        ctx,
        `type '${type.kind}' is unsupported in Lean emission`,
      );
    case "String":
      rejectString(ctx, "non-structural String has no checked constructor layout");
  }
}

function patternDomain(pat: IrPattern): string | undefined {
  switch (pat.kind) {
    case "Wildcard":
      return undefined;
    case "Bool":
      return "Bool";
    case "NatZero":
    case "NatSucc":
      return "Nat";
    case "Ctor":
      return `Adt:${pat.adt}`;
    default:
      return undefined;
  }
}

function validateExpr(
  expr: IrExpr,
  ir: IrModule,
  scope: ReadonlySet<string>,
  ctx: string,
  callsOut: Set<string>,
  stringOp?: "String.eq" | "Char.is_eq",
): void {
  const visit = (child: IrExpr, bound = scope) => validateExpr(child, ir, bound, ctx, callsOut, stringOp);
  switch (expr.kind) {
    case "Var":
      if (!scope.has(expr.name)) {
        throw new Bend2RattleUnsupportedError(
          ctx,
          `unbound variable '${expr.name}' in Lean emission`,
        );
      }
      return;
    case "BoolLit":
      return;
    case "NatLit":
      if (expr.value < 0n) {
        throw new Bend2RattleUnsupportedError(
          ctx,
          `negative Nat literal '${expr.value.toString()}' is invalid`,
        );
      }
      return;
    case "Ctor": {
      if (expr.typeArgs && expr.typeArgs.length > 0) {
        throw new Bend2RattleUnsupportedError(
          ctx,
          `parameterized constructor '${expr.adt}.${expr.ctor}' is unsupported in Lean emission`,
        );
      }
      const adt = ir.adtByName.get(expr.adt);
      if (!adt) {
        throw new Bend2RattleUnsupportedError(
          ctx,
          `constructor references unregistered ADT '${expr.adt}'`,
        );
      }
      const ctor = adt.ctors.find((c) => c.shortName === expr.ctor);
      if (!ctor) {
        throw new Bend2RattleUnsupportedError(
          ctx,
          `unregistered constructor '${expr.ctor}' for ADT '${expr.adt}'`,
        );
      }
      if (expr.args.length !== ctor.fields.length) {
        throw new Bend2RattleUnsupportedError(
          ctx,
          `constructor '${expr.adt}.${expr.ctor}' expects ${ctor.fields.length} argument(s), got ${expr.args.length}`,
        );
      }
      if (adt.fullName === "String" && ctor.fullName === "SCon") {
        const [head, tail] = expr.args;
        if (!stringWord(head) || !tail || !(tail.kind === "Ctor" && tail.adt === adt.shortName ||
            tail.kind === "Call" && tail.args.length === 0 && isText(ir.defByName.get(tail.fn)?.returnType, adt))) {
          rejectString(ctx, "expected a literal UInt32 character and a constant string tail");
        }
        visit(tail);
      } else {
        for (const arg of expr.args) visit(arg);
      }
      return;
    }
    case "Call": {
      if (expr.typeArgs && expr.typeArgs.length > 0) {
        throw new Bend2RattleUnsupportedError(
          ctx,
          `polymorphic call to '${expr.fn}' is unsupported in Lean emission`,
        );
      }
      const callee = ir.defByName.get(expr.fn);
      if (!callee) {
        if (ir.limitDefByName?.has(expr.fn)) {
          rejectString(ctx, "nested or misplaced domain limits cannot be discharged as top-level String binder bounds");
        }
        throw new Bend2RattleUnsupportedError(
          ctx,
          `call to unregistered definition '${expr.fn}'`,
        );
      }
      if (expr.args.length !== callee.params.length) {
        throw new Bend2RattleUnsupportedError(
          ctx,
          `call to '${expr.fn}' expects ${callee.params.length} argument(s), got ${expr.args.length}`,
        );
      }
      if (callee.fullName === "Char.is_eq" && stringOp !== "String.eq") {
        rejectString(ctx, "Char.is_eq is internal to checked Base.String.eq");
      }
      callsOut.add(expr.fn);
      for (const arg of expr.args) visit(arg);
      return;
    }
    case "Prim": {
      const arity = stringOp === "Char.is_eq" && expr.op === "U32.is_eq" ? 2 : SUPPORTED_LEAN_PRIMS[expr.op];
      if (arity === undefined) {
        if (expr.op.startsWith("String.")) rejectString(ctx, `primitive '${expr.op}' is not a checked Base definition`);
        throw new Bend2RattleUnsupportedError(
          ctx,
          `primitive operation '${expr.op}' is unsupported in Lean emission`,
        );
      }
      if (expr.args.length !== arity) {
        throw new Bend2RattleUnsupportedError(
          ctx,
          `primitive '${expr.op}' expects ${arity} argument(s), got ${expr.args.length}`,
        );
      }
      for (const arg of expr.args) visit(arg);
      return;
    }
    case "If":
      validateType(expr.resultType, ir, ctx);
      visit(expr.cond);
      visit(expr.thenBranch);
      visit(expr.elseBranch);
      return;
    case "Let": {
      if (expr.parallel) {
        const nextScope = new Set(scope);
        for (const b of expr.bindings) {
          if (b.type) validateType(b.type, ir, ctx);
          visit(b.value);
          if (b.name !== "_") nextScope.add(b.name);
        }
        visit(expr.body, nextScope);
      } else {
        const curScope = new Set(scope);
        for (const b of expr.bindings) {
          if (b.type) validateType(b.type, ir, ctx);
          visit(b.value, curScope);
          if (b.name !== "_") curScope.add(b.name);
        }
        visit(expr.body, curScope);
      }
      return;
    }
    case "Match": {
      if (expr.arms.length === 0) {
        throw new Bend2RattleUnsupportedError(ctx, "match expression has no arms");
      }
      visit(expr.scrutinee);
      let expectedDomain: string | undefined;
      for (const arm of expr.arms) {
        const pat = arm.pattern;
        const armScope = new Set(scope);
        switch (pat.kind) {
          case "Wildcard":
            if (pat.bind && pat.bind !== "_") armScope.add(pat.bind);
            break;
          case "Bool":
          case "NatZero":
            break;
          case "NatSucc":
            if (pat.bind !== "_") armScope.add(pat.bind);
            break;
          case "Ctor": {
            const adt = ir.adtByName.get(pat.adt);
            if (!adt) {
              throw new Bend2RattleUnsupportedError(
                ctx,
                `match pattern references unregistered ADT '${pat.adt}'`,
              );
            }
            if (adt.fullName === "String" && stringOp !== "String.eq") {
              rejectString(ctx, "only checked Base.String.eq may inspect string constructors");
            }
            const ctor = adt.ctors.find((c) => c.shortName === pat.ctor);
            if (!ctor) {
              throw new Bend2RattleUnsupportedError(
                ctx,
                `match pattern references unregistered constructor '${pat.adt}.${pat.ctor}'`,
              );
            }
            if (pat.binds.length !== ctor.fields.length) {
              throw new Bend2RattleUnsupportedError(
                ctx,
                `match pattern '${pat.adt}.${pat.ctor}' expects ${ctor.fields.length} binding(s), got ${pat.binds.length}`,
              );
            }
            for (const bind of pat.binds) {
              if (bind !== "_") armScope.add(bind);
            }
            break;
          }
          case "None":
          case "Some":
          case "ListNil":
          case "ListCons":
            throw new Bend2RattleUnsupportedError(
              ctx,
              `match pattern '${pat.kind}' is unsupported in Lean emission`,
            );
        }
        const dom = patternDomain(pat);
        if (dom !== undefined) {
          if (expectedDomain === undefined) expectedDomain = dom;
          else if (expectedDomain !== dom) {
            throw new Bend2RattleUnsupportedError(
              ctx,
              `inconsistent match pattern domains ('${expectedDomain}' vs '${dom}')`,
            );
          }
        }
        visit(arm.body, armScope);
      }
      return;
    }
    case "U32Lit":
    case "F32Lit":
    case "StrLit":
    case "NoneLit":
    case "SomeLit":
    case "ListLit":
    case "ListNil":
    case "ListCons":
    case "Impossible":
      throw new Bend2RattleUnsupportedError(
        ctx,
        `expression '${expr.kind}' is unsupported in Lean emission`,
      );
  }
}

function validateProp(
  prop: IrProp,
  ir: IrModule,
  scope: ReadonlySet<string>,
  ctx: string,
  callsOut: Set<string>,
): void {
  switch (prop.kind) {
    case "Eq":
      validateType(prop.eqType, ir, ctx);
      validateExpr(prop.lhs, ir, scope, ctx, callsOut);
      validateExpr(prop.rhs, ir, scope, ctx, callsOut);
      return;
    case "And":
    case "Or":
      validateProp(prop.left, ir, scope, ctx, callsOut);
      validateProp(prop.right, ir, scope, ctx, callsOut);
      return;
    case "Implies":
      validateProp(prop.premise, ir, scope, ctx, callsOut);
      validateProp(prop.body, ir, scope, ctx, callsOut);
      return;
    case "True":
    case "False":
      return;
    case "ForAll":
    case "Exists": {
      validateType(prop.type, ir, ctx);
      const inner = new Set(scope);
      if (prop.name !== "_") inner.add(prop.name);
      validateProp(prop.body, ir, inner, ctx, callsOut);
      return;
    }
    case "PredCall":
    case "PredMatch":
      throw new Bend2RattleUnsupportedError(
        ctx,
        `proposition '${prop.kind}' is unsupported in Lean emission`,
      );
  }
}

function validateLaw(law: IrLaw, ir: IrModule, reader?: LeanStringReader): void {
  const ctx = `law ${law.shortName}`;
  if (law.typeParams && law.typeParams.length > 0) {
    throw new Bend2RattleUnsupportedError(
      ctx,
      "polymorphic laws are unsupported in Lean emission",
    );
  }
  if (reader) {
    checkStringLawLimits(law, reader);
  } else if (law.limits && law.limits.length > 0) {
    throw new Bend2RattleUnsupportedError(
      ctx,
      "law requires domain limits (U32, Char, Word, or indexed families), which are unsupported in Lean emission",
    );
  }
  const scope = new Set<string>();
  for (const binder of law.binders) {
    if (scope.has(binder.name)) {
      throw new Bend2RattleUnsupportedError(
        ctx,
        `duplicate law binder '${binder.name}'`,
      );
    }
    validateType(binder.type, ir, `${ctx} binder ${binder.name}`);
    scope.add(binder.name);
  }
  const callsOut = new Set<string>();
  for (let i = 0; i < law.hypotheses.length; i++) {
    validateProp(law.hypotheses[i]!, ir, scope, `${ctx} hypothesis ${i}`, callsOut);
  }
  validateProp(law.conclusion, ir, scope, `${ctx} conclusion`, callsOut);
}

export function validateLeanIr(ir: IrModule): ValidatedLeanIr {
  if (ir.programs && ir.programs.length > 0) {
    throw new Bend2RattleUnsupportedError(
      "Lean",
      "IO programs and host effects are unsupported in Lean emission",
    );
  }
  if (ir.cellStore || ir.shared) {
    throw new Bend2RattleUnsupportedError(
      "Lean",
      "mutable cell stores and shared arrays are unsupported in Lean emission",
    );
  }
  const reader = stringReader(ir);
  if (!reader && (ir.limitDefs?.length || ir.limitDefByName?.size)) {
    throw new Bend2RattleUnsupportedError(
      "Lean",
      "domain-limit helpers (U32, Char, Word, or indexed families) are unsupported in Lean emission",
    );
  }
  if (ir.predicates && ir.predicates.length > 0) {
    throw new Bend2RattleUnsupportedError(
      "Lean",
      "spec-only Type 0 predicates are unsupported in Lean emission",
    );
  }
  if (ir.stringLiterals.size) rejectString("Lean", "non-structural string literals lack checked constructor fields");
  if (
    ir.usesListLastStr ||
    ir.usesListContainsStr ||
    ir.listGetElems.size > 0 ||
    ir.ownedMode
  ) {
    throw new Bend2RattleUnsupportedError(
      "Lean",
      "non-structural collection operations are unsupported in Lean emission",
    );
  }

  const seenAdts = new Set<string>();
  for (const adt of ir.adts) {
    if (seenAdts.has(adt.shortName)) {
      throw new Bend2RattleUnsupportedError(
        adt.shortName,
        "duplicate ADT shortName in IR module",
      );
    }
    seenAdts.add(adt.shortName);
    if (ir.adtByName.get(adt.shortName) !== adt) {
      throw new Bend2RattleUnsupportedError(
        adt.shortName,
        "ADT is not consistently registered in adtByName",
      );
    }
    if (adt.typeParams && adt.typeParams.length > 0) {
      throw new Bend2RattleUnsupportedError(
        adt.shortName,
        "polymorphic ADTs are unsupported in Lean emission",
      );
    }
    if (adt.handle || adt.given) {
      throw new Bend2RattleUnsupportedError(
        adt.shortName,
        "opaque host or function/IO handle ADTs are unsupported in Lean emission",
      );
    }
    if (adt.union) {
      throw new Bend2RattleUnsupportedError(
        adt.shortName,
        "value-dependent union ADTs are unsupported in Lean emission",
      );
    }
    if (adt.empty) {
      throw new Bend2RattleUnsupportedError(
        adt.shortName,
        "empty ADTs with fabricated constructors are unsupported in Lean emission",
      );
    }
    if (adt.any !== undefined || adt.anyName !== undefined) {
      throw new Bend2RattleUnsupportedError(
        adt.shortName,
        "uninhabited recursive ADTs are unsupported in Lean emission",
      );
    }
    if (adt.ctors.length === 0) {
      throw new Bend2RattleUnsupportedError(
        adt.shortName,
        "zero-constructor ADTs are unsupported in Lean emission",
      );
    }
    if (REJECTED_BASE_ADTS.has(adt.fullName)) {
      throw new Bend2RattleUnsupportedError(
        adt.shortName,
        `complex or collection type '${adt.fullName}' is unsupported in Lean emission`,
      );
    }
  }
  if (ir.adtByName.size !== seenAdts.size) {
    throw new Bend2RattleUnsupportedError(
      "Lean",
      "adtByName contains entries not listed in ir.adts",
    );
  }

  const adtDeps = new Map<string, Set<string>>();
  for (const adt of ir.adts) {
    const deps = new Set<string>();
    const seenCtors = new Set<string>();
    for (const ctor of adt.ctors) {
      if (seenCtors.has(ctor.shortName)) {
        throw new Bend2RattleUnsupportedError(
          `${adt.shortName}.${ctor.shortName}`,
          "duplicate constructor name within ADT",
        );
      }
      seenCtors.add(ctor.shortName);
      const lost = hasLostErasedField(ctor);
      if (lost !== undefined) {
        throw new Bend2RattleUnsupportedError(
          `${adt.shortName}.${ctor.shortName}`,
          `constructor drops erased data field '${lost}', which cannot be accurately represented in Lean`,
        );
      }
      for (const field of ctor.fields) {
        if (reader && adt === reader.text && field.type.kind === "Char") continue;
        if (reader && adt !== reader.text && isText(field.type, reader.text)) {
          rejectString(`${adt.shortName}.${field.name}`, "String fields in other ADTs and their domain limits are not supported");
        }
        validateType(field.type, ir, `${adt.shortName}.${ctor.shortName}.${field.name}`, deps);
      }
    }
    adtDeps.set(adt.shortName, deps);
  }

  const adtSccs = components(
    ir.adts.map((a) => a.shortName),
    (name) => adtDeps.get(name) ?? [],
  );
  const recursiveAdts = new Set<string>();
  const adtGroups = adtSccs.map((group) => {
    const members = group.map((name) => ir.adtByName.get(name)!);
    if (group.length > 1 || (group.length === 1 && adtDeps.get(group[0]!)?.has(group[0]!))) {
      for (const name of group) recursiveAdts.add(name);
    }
    return members;
  });

  const seenDefs = new Set<string>();
  for (const def of ir.defs) {
    if (seenDefs.has(def.shortName)) {
      throw new Bend2RattleUnsupportedError(
        def.shortName,
        "duplicate definition shortName in IR module",
      );
    }
    seenDefs.add(def.shortName);
    if (ir.defByName.get(def.shortName) !== def) {
      throw new Bend2RattleUnsupportedError(
        def.shortName,
        "definition is not consistently registered in defByName",
      );
    }
    if (def.typeParams && def.typeParams.length > 0) {
      throw new Bend2RattleUnsupportedError(
        def.shortName,
        "polymorphic definitions are unsupported in Lean emission",
      );
    }
  }
  if (ir.defByName.size !== seenDefs.size) {
    throw new Bend2RattleUnsupportedError(
      "Lean",
      "defByName contains entries not listed in ir.defs",
    );
  }

  const actualCalls = new Map<string, Set<string>>();
  for (const def of ir.defs) {
    const stringOp = def === reader?.eq ? "String.eq" : def === reader?.charEq ? "Char.is_eq" : undefined;
    if (reader && def.fullName.startsWith("String.") && def !== reader.eq) {
      rejectString(def.shortName, `Base operation '${def.fullName}' is outside exact equality`);
    }
    if (reader && isText(def.returnType, reader.text) && (def.params.length || def.body.kind !== "Ctor")) {
      rejectString(def.shortName, "string results other than closed constructor literals are not supported");
    }
    const paramScope = new Set<string>();
    for (const param of def.params) {
      if (paramScope.has(param.rustName)) {
        throw new Bend2RattleUnsupportedError(
          def.shortName,
          `duplicate parameter identifier '${param.rustName}'`,
        );
      }
      if (stringOp !== "Char.is_eq") validateType(param.type, ir, `${def.shortName}(${param.name})`);
      paramScope.add(param.rustName);
    }
    validateType(def.returnType, ir, `${def.shortName} return`);
    const calls = new Set<string>();
    validateExpr(def.body, ir, paramScope, def.shortName, calls, stringOp);
    actualCalls.set(def.shortName, calls);
  }

  const defSccs = components(
    ir.defs.map((d) => d.shortName),
    (name) => actualCalls.get(name) ?? [],
  );
  const recursiveDefs = new Set<string>();
  const defGroups = defSccs.map((group) => {
    const members = group.map((name) => ir.defByName.get(name)!);
    const isRec =
      group.length > 1 || (group.length === 1 && actualCalls.get(group[0]!)?.has(group[0]!));
    if (isRec) {
      for (const m of members) {
        if (m.params.length === 0) {
          throw new Bend2RattleUnsupportedError(
            m.shortName,
            "zero-argument recursive definition is unsupported in Lean emission",
          );
        }
        recursiveDefs.add(m.shortName);
      }
    }
    return members;
  });

  for (const law of ir.laws) {
    validateLaw(law, ir, reader);
  }

  return {
    lists: nativeLists(adtGroups, ir.structural === true),
    adtGroups,
    recursiveAdts,
    defGroups,
    recursiveDefs,
    actualCalls,
  };
}
