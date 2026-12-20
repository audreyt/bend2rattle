import { Bend2RattleUnsupportedError } from "./ir.ts";
import type { IrExpr, IrModule, IrPattern, IrType } from "./ir.ts";
import { exprEquals, planLaws } from "./laws.ts";
import type { DirectLawAttachment } from "./laws.ts";

const arity = {
  Prelude: 0, SPrelude: 0,
  Own: 1, Borrow: 1, LogicNot: 1, RefValue: 1, RefText: 1, Variant: 1, Ghost: 1,
  SNot: 1, SLits: 1, SpecName: 1, Current: 1, EqualTo: 2, Ensures: 2,
  AppendText: 2, LogicAnd: 2, LogicOr: 2, Qualified: 2, Args: 2, Invoke: 2,
  Arm: 2, Cases: 2, Inspect: 2, Param: 2, Space: 2, Contract: 2,
  EnumDecl: 2, ModelDecl: 2, Section: 2, SLit: 2, SType: 2, SVariant: 2,
  SArrow: 2, SApply: 2, SAnd: 2, SOr: 2, SAppend: 2, SArm: 2, SArms: 2,
  SMatch: 2, SEq: 2, Pick: 3, Signature: 3, Definition: 3, SDecl: 3, SCond: 3,
} as const;
type Op = keyof typeof arity;
type Pair = { [K in Op]: (typeof arity)[K] extends 2 ? K : never }[Op];

function unsupported(detail: string): never {
  throw new Bend2RattleUnsupportedError("FIR", detail);
}

export function dispatch(forms: readonly string[]): string {
  const names = Object.keys(arity);
  if (forms.length !== names.length || names.some((name) => !forms.includes(name))) {
    unsupported("Form constructors differ from the wire protocol");
  }
  return Object.entries(arity).map(([name, n]) =>
    `        "${name}" => (Form::${name} {}, ${n}),`
  ).join("\n");
}

function atom(token: string): string {
  if (!/^(?:[A-Za-z_][A-Za-z_0-9]*|&str|List ℕ|\[\]|[0-9]{1,3}|"(?:[^"\\\r\n\t]|\\.)*")$/.test(token)) {
    unsupported(`invalid leaf ${JSON.stringify(token)}`);
  }
  return `atom\t${token}\n`;
}

function step(op: Op, args: readonly string[], pad = 0): string {
  if (args.length !== arity[op]) unsupported(`arity of ${op}`);
  return `${args.join("")}${op}\t${" ".repeat(pad)}\n`;
}

function fold(op: Pair, parts: readonly string[]): string {
  if (!parts.length) unsupported(`empty ${op}`);
  return parts.reduce((x, y) => step(op, [x, y]));
}

function type(t: IrType, spec: boolean, result = false): string {
  switch (t.kind) {
    case "String": return atom(spec ? "List ℕ" : result ? "String" : "&str");
    case "Bool": return atom(spec ? "Bool" : "bool");
    case "Adt": return atom(t.name);
    default: return unsupported(`type ${t.kind}`);
  }
}

function pattern(p: IrPattern, spec: boolean): string {
  if (p.kind !== "Ctor" || p.binds.length) unsupported(`pattern ${p.kind}`);
  return spec ? atom(p.ctor) : step("Qualified", [atom(p.adt), atom(p.ctor)]);
}

// Reconstruct references from the typed attachment, not printed AnTT.
// The general law planner still chooses the function and any premises.
function contract(plan: DirectLawAttachment, ir: IrModule): string {
  const { law, targetCallExpr, targetDef } = plan;
  if (law.conclusion.kind !== "Eq" || plan.extraQuantifiers.length || law.hypotheses.length) {
    return unsupported(`non-equational law ${law.shortName}`);
  }
  function reference(name: string): string {
    return step("SpecName", [atom(name)]);
  }
  function model(name: string): string {
    const param = targetDef.params.find(p => p.rustName === name) ?? unsupported(name);
    return param.type.kind === "String" ? step("Current", [atom(name)]) : atom(name);
  }
  function value(e: IrExpr): string {
    if (exprEquals(e, targetCallExpr)) return atom("result");
    switch (e.kind) {
      case "Var": {
        const at = targetCallExpr.args.findIndex(arg => arg.kind === "Var" && arg.name === e.name);
        return model(targetDef.params[at]?.rustName ?? unsupported(e.name));
      }
      case "StrLit":
        return e.value ? reference(ir.stringLiterals.get(e.value) ?? unsupported("literal")) : atom("[]");
      case "Ctor":
        if (e.args.length) unsupported("payload in contract");
        return reference(e.ctor);
      case "Call": {
        const fn = ir.defByName.get(e.fn) ?? unsupported(e.fn);
        const args = e.args.map(x => step("RefValue", [value(x)]));
        return step("SApply", [reference(fn.anttName), fold("Space", args)]);
      }
      case "Prim":
        if (e.op !== "String.append") unsupported(e.op);
        return step("SAppend", e.args.map(value));
      default: return unsupported(`contract expression ${e.kind}`);
    }
  }
  const statements = plan.argEqualityPremises.map(p => step("EqualTo", [model(p.paramExpr), value(p.expectedExpr)]));
  statements.push(step("EqualTo", [value(law.conclusion.lhs), value(law.conclusion.rhs)]));
  return step("Ensures", [atom(law.shortName), fold("SArrow", statements)]);
}

// Evaluation order is the postorder of the checked tree. The tape carries
// identifiers and literal tokens, never pre-rendered expressions or clauses.
export function lowerFir(ir: IrModule, spec: boolean): string {
  const plan = planLaws(ir);
  if (plan.witnesses.length || !ir.ownedMode || !ir.adts.length || !ir.defs.length) {
    unsupported("expected direct contracts, enums and owned strings");
  }
  const sections = [step(spec ? "SPrelude" : "Prelude", [])];
  if (spec) {
    const lits = [];
    for (const [value, name] of ir.stringLiterals) {
      if (value) lits.push(step("SLit", [atom(name), fold("Args", [...Buffer.from(value)].map(n => atom(String(n))))]));
    }
    if (lits.length) sections.push(step("SLits", [fold("Cases", lits)]));
  }
  for (const adt of ir.adts) {
    const name = atom(adt.shortName);
    if (adt.ctors.some(c => c.fields.length)) unsupported("payload enum");
    const ctors = adt.ctors.map(c => atom(c.shortName));
    if (spec) {
      sections.push(step("SType", [name, fold("Cases", ctors.map(c => step("SVariant", [c, name])))]));
    } else {
      sections.push(step("EnumDecl", [name, fold("Cases", ctors.map(c => step("Variant", [c])))]));
      sections.push(step("ModelDecl", [name, fold("Cases", ctors.map(c => step("Ghost", [c])))]));
    }
  }

  function expr(e: IrExpr, indent: number, own = false): string {
    switch (e.kind) {
      case "Var":
      case "StrLit": {
        if (spec && e.kind === "StrLit") {
          return atom(e.value ? ir.stringLiterals.get(e.value) ?? unsupported("unknown literal") : "[]");
        }
        const leaf = atom(e.kind === "Var" ? e.name : JSON.stringify(e.value));
        return own && !spec ? step("Own", [leaf]) : leaf;
      }
      case "BoolLit": return atom(String(e.value));
      case "Ctor":
        if (e.args.length) unsupported("constructor payload");
        return spec ? atom(e.ctor) : step("Qualified", [atom(e.adt), atom(e.ctor)]);
      case "If": return step(spec ? "SCond" : "Pick", [
        expr(e.cond, indent), expr(e.thenBranch, indent + 4, own), expr(e.elseBranch, indent + 4, own),
      ], indent);
      case "Prim": {
        const cat = e.op === "String.append";
        const args = e.args.map(x => expr(x, cat ? indent + 4 : indent, cat));
        switch (e.op) {
          case "String.append": return step(spec ? "SAppend" : "AppendText", args, indent);
          case "Bool.and": return step(spec ? "SAnd" : "LogicAnd", args);
          case "Bool.or": return step(spec ? "SOr" : "LogicOr", args);
          case "Bool.not": return step(spec ? "SNot" : "LogicNot", args);
          default: return unsupported(e.op);
        }
      }
      case "Call": {
        const fn = ir.defByName.get(e.fn) ?? unsupported(e.fn);
        const args = e.args.map((arg, i) => {
          const value = expr(arg, indent);
          if (spec) return step("RefValue", [value]);
          if (fn.params[i]?.type.kind !== "String" || arg.kind === "Var" || arg.kind === "StrLit") return value;
          if (arg.kind !== "Call" && arg.kind !== "Prim") unsupported("mixed borrow");
          return step("Borrow", [value]);
        });
        return step(spec ? "SApply" : "Invoke", [
          atom(spec ? fn.anttName : fn.rustName), fold(spec ? "Space" : "Args", args),
        ]);
      }
      case "Match": {
        const arms = e.arms.map(arm => step(spec ? "SArm" : "Arm", [
          pattern(arm.pattern, spec), expr(arm.body, indent + 8, own),
        ], indent));
        return step(spec ? "SMatch" : "Inspect", [
          expr(e.scrutinee, indent), fold(spec ? "SArms" : "Cases", arms),
        ], indent);
      }
      default: return unsupported(e.kind);
    }
  }

  for (const d of ir.defs) {
    if (d.recursive) unsupported("recursive function");
    const body = expr(d.body, 4, d.returnType.kind === "String");
    const result = type(d.returnType, spec, true);
    const name = atom(d.anttName);
    if (spec) {
      const sig = fold("SArrow", [...d.params.map(p => type(p.type, true)), result]);
      const vars = fold("Space", d.params.map(p => atom(p.rustName)));
      sections.push(step("SDecl", [name, sig, step("SEq", [vars, body])]));
    } else {
      const params = fold("Args", d.params.map(p => step("Param", [atom(p.rustName), type(p.type, false)])));
      const refs = fold("Space", d.params.map(p => step(p.type.kind === "String" ? "RefText" : "RefValue", [atom(p.rustName)])));
      const attached = plan.directByDef.get(d.shortName) ?? [];
      const clauses = [step("Contract", [name, refs]), ...attached.map(p => contract(p, ir))];
      sections.push(step("Definition", [
        step("Signature", [atom(d.rustName), params, result]), fold("Cases", clauses), body,
      ]));
    }
  }
  return fold("Section", sections) + "end\n";
}
