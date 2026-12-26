import type {
  IrAdt,
  IrDef,
  IrExpr,
  IrLaw,
  IrModule,
  IrPattern,
  IrProp,
} from "./ir.ts";
import { buildLeanNames, type LeanLocalScope, type LeanNameTable } from "./lean_emit_names.ts";
import { emitLawProof } from "./lean_emit_proof.ts";
import { emitCtor, emitType } from "./lean_emit_types.ts";
import { validateLeanIr, type ValidatedLeanIr } from "./lean_emit_validate.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";

function emitAdtDecl(adt: IrAdt, names: LeanNameTable): string[] {
  const adtLean = names.adtNames.get(adt.shortName)!;
  const ctorMap = names.ctorNames.get(adt.shortName)!;
  const lines = [`inductive ${adtLean} where`];
  for (const ctor of adt.ctors) {
    const ctorLean = ctorMap.get(ctor.shortName)!;
    const parts = [...ctor.fields.map((f) => emitType(f.type, names)), adtLean];
    lines.push(`  | ${ctorLean} : ${parts.join(" → ")}`);
  }
  return lines;
}

function emitExpr(
  expr: IrExpr,
  ir: IrModule,
  names: LeanNameTable,
  localScope: LeanLocalScope,
  env: ReadonlyMap<string, string>,
): string {
  switch (expr.kind) {
    case "Var": {
      const bound = env.get(expr.name);
      if (bound === undefined) {
        throw new Bend2RattleUnsupportedError(
          expr.name,
          `unbound variable '${expr.name}' in Lean emission`,
        );
      }
      return bound;
    }
    case "BoolLit":
      return expr.value ? "true" : "false";
    case "NatLit":
      return `(${expr.value.toString()} : Nat)`;
    case "U32Lit":
      return `(${expr.value} : UInt32)`;
    case "Ctor": {
      const ctor = emitCtor(expr.adt, expr.ctor, names);
      if (expr.args.length === 0) return ctor;
      const args = expr.args.map((a) => emitExpr(a, ir, names, localScope, env));
      return `(${ctor} ${args.join(" ")})`;
    }
    case "Call": {
      const defLean = names.defNames.get(expr.fn);
      if (!defLean) {
        throw new Bend2RattleUnsupportedError(
          expr.fn,
          `unregistered definition '${expr.fn}' in Lean emission`,
        );
      }
      if (expr.args.length === 0) return defLean;
      const args = expr.args.map((a) => emitExpr(a, ir, names, localScope, env));
      return `(${defLean} ${args.join(" ")})`;
    }
    case "Prim": {
      const a = expr.args.map((x) => emitExpr(x, ir, names, localScope, env));
      switch (expr.op) {
        case "Bool.not":
          return `(!${a[0]!})`;
        case "Bool.and":
          return `(${a[0]!} && ${a[1]!})`;
        case "Bool.or":
          return `(${a[0]!} || ${a[1]!})`;
        case "Bool.pick":
          return `(if ${a[0]!} then ${a[1]!} else ${a[2]!})`;
        case "Nat.add":
          return `(${a[0]!} + ${a[1]!})`;
        case "Nat.sub":
          return `(${a[0]!} - ${a[1]!})`;
        case "Nat.mul":
          return `(${a[0]!} * ${a[1]!})`;
        case "Nat.div":
          return `(${a[0]!} / ${a[1]!})`;
        case "Nat.mod":
          return `(${a[0]!} % ${a[1]!})`;
        case "Nat.min":
          return `(min (${a[0]!} : Nat) ${a[1]!})`;
        case "Nat.max":
          return `(max (${a[0]!} : Nat) ${a[1]!})`;
        case "Nat.is_eq":
          return `((${a[0]!} : Nat) == ${a[1]!})`;
        case "U32.is_eq":
          // Compare the exact word values without UInt32's classical BEq instance.
          return `(Nat.beq (UInt32.toNat ${a[0]!}) (UInt32.toNat ${a[1]!}))`;
        case "Nat.is_lt":
          return `(Nat.blt ${a[0]!} ${a[1]!})`;
        case "Nat.is_le":
          return `(Nat.ble ${a[0]!} ${a[1]!})`;
        case "Nat.is_gt":
          return `(Nat.blt ${a[1]!} ${a[0]!})`;
        case "Nat.is_ge":
          return `(Nat.ble ${a[1]!} ${a[0]!})`;
        default:
          throw new Bend2RattleUnsupportedError(
            expr.op,
            `primitive operation '${expr.op}' is unsupported in Lean emission`,
          );
      }
    }
    case "If": {
      const cond = emitExpr(expr.cond, ir, names, localScope, env);
      const thenBranch = emitExpr(expr.thenBranch, ir, names, localScope, env);
      const elseBranch = emitExpr(expr.elseBranch, ir, names, localScope, env);
      return `(if ${cond} then ${thenBranch} else ${elseBranch})`;
    }
    case "Let": {
      const nextEnv = new Map(env);
      const parts: string[] = [];
      for (const binding of expr.bindings) {
        const val = emitExpr(binding.value, ir, names, localScope, expr.parallel ? env : nextEnv);
        const typeAnn = binding.type ? ` : ${emitType(binding.type, names)}` : "";
        const bindLean = binding.name === "_" ? "_" : localScope.claimVar(binding.name);
        if (binding.name !== "_") nextEnv.set(binding.name, bindLean);
        parts.push(`let ${bindLean}${typeAnn} := ${val}`);
      }
      const body = emitExpr(expr.body, ir, names, localScope, nextEnv);
      return `(${parts.join("; ")}; ${body})`;
    }
    case "Match": {
      const scrut = emitExpr(expr.scrutinee, ir, names, localScope, env);
      const arms = expr.arms.map((arm) => emitMatchArm(arm.pattern, arm.body, ir, names, localScope, env));
      return `(match ${scrut} with ${arms.join(" ")})`;
    }
    default:
      throw new Bend2RattleUnsupportedError(
        expr.kind,
        `expression '${expr.kind}' is unsupported in Lean emission`,
      );
  }
}

function exprUsesFreeVar(expr: IrExpr, target: string): boolean {
  switch (expr.kind) {
    case "Var":
      return expr.name === target;
    case "Ctor":
    case "Call":
    case "Prim":
      return expr.args.some((a) => exprUsesFreeVar(a, target));
    case "If":
      return (
        exprUsesFreeVar(expr.cond, target) ||
        exprUsesFreeVar(expr.thenBranch, target) ||
        exprUsesFreeVar(expr.elseBranch, target)
      );
    case "Let": {
      let shadowed = false;
      for (const b of expr.bindings) {
        if ((expr.parallel || !shadowed) && exprUsesFreeVar(b.value, target)) return true;
        if (b.name === target) shadowed = true;
      }
      return !shadowed && exprUsesFreeVar(expr.body, target);
    }
    case "Match":
      if (exprUsesFreeVar(expr.scrutinee, target)) return true;
      return expr.arms.some((arm) => {
        const pat = arm.pattern;
        if (pat.kind === "Wildcard" && pat.bind === target) return false;
        if (pat.kind === "NatSucc" && pat.bind === target) return false;
        if (pat.kind === "Ctor" && pat.binds.includes(target)) return false;
        return exprUsesFreeVar(arm.body, target);
      });
    default:
      return false;
  }
}

function emitMatchArm(
  pattern: IrPattern,
  body: IrExpr,
  ir: IrModule,
  names: LeanNameTable,
  localScope: LeanLocalScope,
  env: ReadonlyMap<string, string>,
): string {
  const armEnv = new Map(env);
  let patStr: string;
  switch (pattern.kind) {
    case "Wildcard":
      if (pattern.bind && pattern.bind !== "_" && exprUsesFreeVar(body, pattern.bind)) {
        const bindLean = localScope.claimVar(pattern.bind);
        armEnv.set(pattern.bind, bindLean);
        patStr = bindLean;
      } else {
        patStr = "_";
      }
      break;
    case "Bool":
      patStr = pattern.value ? "true" : "false";
      break;
    case "NatZero":
      patStr = "0";
      break;
    case "NatSucc":
      if (pattern.bind === "_" || !exprUsesFreeVar(body, pattern.bind)) {
        patStr = "Nat.succ _";
      } else {
        const bindLean = localScope.claimVar(pattern.bind);
        armEnv.set(pattern.bind, bindLean);
        patStr = `Nat.succ ${bindLean}`;
      }
      break;
    case "Ctor": {
      const adtLean = names.adtNames.get(pattern.adt);
      const ctorLean = names.ctorNames.get(pattern.adt)?.get(pattern.ctor);
      if (!adtLean || !ctorLean) {
        throw new Bend2RattleUnsupportedError(
          `${pattern.adt}.${pattern.ctor}`,
          `unregistered constructor '${pattern.adt}.${pattern.ctor}' in Lean match`,
        );
      }
      if (pattern.binds.length === 0) {
        patStr = `${adtLean}.${ctorLean}`;
      } else {
        const binds = pattern.binds.map((b) => {
          if (b === "_" || !exprUsesFreeVar(body, b)) return "_";
          const bindLean = localScope.claimVar(b);
          armEnv.set(b, bindLean);
          return bindLean;
        });
        patStr = `${adtLean}.${ctorLean} ${binds.join(" ")}`;
      }
      break;
    }
    default:
      throw new Bend2RattleUnsupportedError(
        pattern.kind,
        `match pattern '${pattern.kind}' is unsupported in Lean emission`,
      );
  }
  const bodyStr = emitExpr(body, ir, names, localScope, armEnv);
  return `| ${patStr} => ${bodyStr}`;
}

function emitDefDecl(def: IrDef, ir: IrModule, names: LeanNameTable): string[] {
  const defLean = names.defNames.get(def.shortName)!;
  const localScope = names.localScope();
  const env = new Map<string, string>();
  const paramDecls: string[] = [];
  for (const param of def.params) {
    const rawDisplay = param.name !== "_" ? param.name : param.rustName;
    const paramLean = localScope.claimVar(rawDisplay);
    env.set(param.rustName, paramLean);
    paramDecls.push(`(${paramLean} : ${emitType(param.type, names)})`);
  }
  const retType = emitType(def.returnType, names);
  const body = emitExpr(def.body, ir, names, localScope, env);
  const sig = paramDecls.length > 0 ? `${defLean} ${paramDecls.join(" ")}` : defLean;
  return [`def ${sig} : ${retType} :=`, `  ${body}`];
}

function emitProp(
  prop: IrProp,
  ir: IrModule,
  names: LeanNameTable,
  localScope: LeanLocalScope,
  env: ReadonlyMap<string, string>,
): string {
  switch (prop.kind) {
    case "Eq": {
      const ty = emitType(prop.eqType, names);
      const lhs = emitExpr(prop.lhs, ir, names, localScope, env);
      const rhs = emitExpr(prop.rhs, ir, names, localScope, env);
      const op = prop.differs ? "≠" : "=";
      return `((${lhs} : ${ty}) ${op} ${rhs})`;
    }
    case "And": {
      const l = emitProp(prop.left, ir, names, localScope, env);
      const r = emitProp(prop.right, ir, names, localScope, env);
      return `(${l} ∧ ${r})`;
    }
    case "Or": {
      const l = emitProp(prop.left, ir, names, localScope, env);
      const r = emitProp(prop.right, ir, names, localScope, env);
      return `(${l} ∨ ${r})`;
    }
    case "Implies": {
      const p = emitProp(prop.premise, ir, names, localScope, env);
      const b = emitProp(prop.body, ir, names, localScope, env);
      return `(${p} → ${b})`;
    }
    case "True":
      return "True";
    case "False":
      return "False";
    case "ForAll": {
      const ty = emitType(prop.type, names);
      const inner = new Map(env);
      const bindLean = localScope.claimVar(prop.name);
      if (prop.name !== "_") inner.set(prop.name, bindLean);
      const body = emitProp(prop.body, ir, names, localScope, inner);
      return `(∀ (${bindLean} : ${ty}), ${body})`;
    }
    case "Exists": {
      const ty = emitType(prop.type, names);
      const inner = new Map(env);
      const bindLean = localScope.claimVar(prop.name);
      if (prop.name !== "_") inner.set(prop.name, bindLean);
      const body = emitProp(prop.body, ir, names, localScope, inner);
      return `(∃ (${bindLean} : ${ty}), ${body})`;
    }
    default:
      throw new Bend2RattleUnsupportedError(
        prop.kind,
        `proposition '${prop.kind}' is unsupported in Lean emission`,
      );
  }
}

function emitLawDecl(
  law: IrLaw,
  lawLean: string,
  ir: IrModule,
  validated: ValidatedLeanIr,
  names: LeanNameTable,
): string[] {
  const localScope = names.localScope();
  const env = new Map<string, string>();
  const binderDecls: string[] = [];

  for (const binder of law.binders) {
    const bLean = localScope.claimVar(binder.name);
    env.set(binder.name, bLean);
    binderDecls.push(`(${bLean} : ${emitType(binder.type, names)})`);
  }

  const hypLean: string[] = [];
  const hypDecls: string[] = [];
  for (let i = 0; i < law.hypotheses.length; i++) {
    const hName = localScope.claimHyp(i);
    hypLean.push(hName);
    const hProp = emitProp(law.hypotheses[i]!, ir, names, localScope, env);
    hypDecls.push(`(${hName} : ${hProp})`);
  }

  const concl = emitProp(law.conclusion, ir, names, localScope, env);
  const allParams = [...binderDecls, ...hypDecls];
  const header =
    allParams.length > 0
      ? `theorem ${lawLean} ${allParams.join(" ")} :`
      : `theorem ${lawLean} :`;

  let proofLines = emitLawProof({
    law,
    ir,
    validated,
    names,
    localScope,
    binderLean: env,
    hypLean,
  });

  // A closed reader can reduce; a symbolic one can reduce after rewriting its
  // tests with the supplied equations. Neither step needs propositional extensionality.
  const readsText = (def: IrDef) =>
    def.params.some(({ type }) => type.kind === "Adt" && ir.adtByName.get(type.name)?.fullName === "String");
  const lhs = law.conclusion.kind === "Eq" ? law.conclusion.lhs : undefined;
  const root = lhs?.kind === "Call" ? ir.defByName.get(lhs.fn) : undefined;
  if (root && readsText(root)) {
    const equations = hypLean.filter((_, i) => law.hypotheses[i]?.kind === "Eq" && !law.hypotheses[i].differs);
    const rewrite = equations.length ? [`| (unfold ${names.defNames.get(root.shortName)}; rw [${equations.join(", ")}] <;> rfl)`] : [];
    proofLines = ["first", "| rfl", ...rewrite, "|", ...proofLines.map((line) => `  ${line}`)];
  } else if (law.conclusion.kind === "Eq") {
    // Split the reader first. Splitting the classifier's match first
    // gives impossible tag equalities instead of the remaining choices.
    for (const side of [law.conclusion.lhs, law.conclusion.rhs]) {
      if (side.kind !== "Call" || side.args.length !== 1 ||
          ir.defByName.get(side.fn)?.body.kind !== "Match") continue;
      const inner = side.args[0];
      const reader = inner?.kind === "Call" ? ir.defByName.get(inner.fn) : undefined;
      if (reader?.body.kind !== "If" || reader.returnType.kind !== "Adt" || !readsText(reader)) continue;
      const read = names.defNames.get(reader.shortName)!;
      const classify = names.defNames.get(side.fn)!;
      proofLines = [
        "first", "| rfl", "|",
        `  simp_all only [${read}]`,
        "  repeat (any_goals split)",
        `  all_goals simp_all [${classify}]`,
        "|", ...proofLines.map((line) => `  ${line}`),
      ];
      break;
    }
  }

  return [header, `    ${concl} := by`, ...proofLines.map((l) => `  ${l}`)];
}

function emitBlockGroup(blocks: readonly (readonly string[])[]): string[] {
  if (blocks.length === 1) return [...blocks[0]!, ""];
  const out = ["mutual"];
  for (let i = 0; i < blocks.length; i++) {
    if (i > 0) out.push("");
    out.push(...blocks[i]!);
  }
  out.push("end", "");
  return out;
}

/**
 * Emit a self-contained Lean 4.37.1 module (`B2R.lean`) from a validated IR module.
 * Uses only `import Std`, `namespace B2R`, pure total declarations, direct trusted
 * proofs for every law, and `#print axioms B2R.<theorem>` audit lines.
 */
export function emitLean(ir: IrModule): string {
  const validated = validateLeanIr(ir);
  const names = buildLeanNames(ir, validated.lists);

  const lines: string[] = ["import Std", "", "namespace B2R", ""];

  for (const group of validated.adtGroups) {
    if (group.some((adt) => validated.lists.has(adt.shortName))) continue;
    lines.push(...emitBlockGroup(group.map((adt) => emitAdtDecl(adt, names))));
  }

  for (const group of validated.defGroups) {
    lines.push(...emitBlockGroup(group.map((def) => emitDefDecl(def, ir, names))));
  }

  for (let i = 0; i < ir.laws.length; i++) {
    const law = ir.laws[i]!;
    const lawLean = names.lawNames[i]!;
    lines.push(...emitLawDecl(law, lawLean, ir, validated, names), "");
  }

  // Trim any extra blank line right before `end B2R` if the namespace is empty.
  if (lines.at(-1) === "" && lines.at(-2) === "namespace B2R") {
    lines.pop();
  }
  lines.push("end B2R");

  if (names.lawNames.length > 0) {
    lines.push("");
    for (const lawLean of names.lawNames) {
      lines.push(`#print axioms B2R.${lawLean}`);
    }
  }

  return `${lines.join("\n")}\n`;
}
