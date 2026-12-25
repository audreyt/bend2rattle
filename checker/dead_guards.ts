// Verify each dead-let guard obligation directly against the Bend program,
// letting Bend's own checker prove `{spec_operand == bend_operand}` (and each
// enclosing branch condition) by `{==}`.
import { type Definition, type Expr } from "./antt.ts";
import { subst, type Term } from "./book.ts";
import { type Catalog, type Function } from "./catalog.ts";
import { app, bind, boundNames, ctor, obligation, possible, type Scope } from "./clauses.ts";
import { infer } from "./primitives.ts";
import { Reader } from "./reader.ts";
import { reject } from "./source.ts";
import { NaNPayload } from "./tables.ts";
import { live } from "./types.ts";

export type GuardRow = { patterns: Expr[]; guard: Expr; body: Expr };
export type BranchStep =
  | { kind: "cond"; scrut: Expr; want: boolean }
  | { kind: "elim"; scrut: Expr; pattern: Expr; type: string };
export type DeadObligation =
  | { kind: "op"; guardHead: string; op: "+" | "*"; args: Expr[]; branches: BranchStep[] }
  | { kind: "call"; guardHead: string; callee: string; args: Expr[]; branches: BranchStep[] };

type PatVal =
  | { kind: "var"; text: string }
  | { kind: "ctor"; key: string; args: PatVal[]; text: string };
type CondEq = { specExpr: Expr; bend: string; type: string };
type BendDeadCand = { key: string; args: string[]; conds: CondEq[] };
type BendNode = Record<string, unknown>;

function buildPatVal(c: Catalog, p: Expr, t: string, scope: Scope): PatVal {
  const bound = boundNames(scope);
  if (!c.byCtor.has(p.head)) {
    const entry = scope.get(p.head);
    const text = entry ? (entry.wrapped ? ctor(entry.wrapped, [entry.text]) : entry.text) : new Reader(c, 0).read(p, t, scope);
    return { kind: "var", text };
  }
  const arm = c.choice(t, p.head, bound);
  if (arm) {
    if (arm.direct) return buildPatVal(c, p, arm.normalized, scope);
    return buildPatVal(c, p.args[0]!, arm.normalized, scope);
  }
  const v = c.variant(c.normalize(t, bound), p.head);
  const fields = new Map<string, string>();
  const childVals: PatVal[] = [];
  const childTexts: string[] = [];
  let i = 0;
  for (const field of v.fields) {
    const ft = subst(field.type, fields);
    if (field.erased || field.proof) {
      const hiddenText = [...scope.values()].find((x) => x.type === ft)?.text ?? "{==}";
      childVals.push({ kind: "var", text: hiddenText });
      childTexts.push(hiddenText);
      fields.set(field.name, hiddenText);
    } else {
      const pv = buildPatVal(c, p.args[i++]!, ft, scope);
      childVals.push(pv);
      childTexts.push(pv.text);
      fields.set(field.name, pv.text);
    }
  }
  const localKey = v.key.split(/[.:]/).at(-1)!;
  return { kind: "ctor", key: localKey, args: childVals, text: ctor(v.key, childTexts) };
}

function unwrapAnn(node: unknown): BendNode {
  let cur = node as BendNode;
  while (cur && typeof cur === "object" && (cur.$ === "Ann" || cur.$ === "Sub")) {
    cur = (cur.$ === "Ann" ? cur.x : cur.f) as BendNode;
  }
  return cur;
}

function extractBendDeadCandidates(
  c: Catalog,
  fn: Function,
  row: GuardRow,
  goalScope: Scope,
  branches: BranchStep[],
  obScope: Scope,
): BendDeadCand[] {
  const source = c.source;
  const decl = source.book.tlds[fn.key];
  if (decl?.$ !== "Def" || !decl.v) return [];

  const sigCache = new Map<string, { erased: boolean[]; liveMask: boolean[] }>();
  const sigInfo = (k: string) => {
    let info = sigCache.get(k);
    if (!info) {
      const d = source.book.tlds[k];
      if (d?.$ === "Def") {
        const ps = source.signature(d.T).params;
        info = {
          erased: ps.map((p) => p.erased || p.proof),
          liveMask: ps.map((p) => live(p) && !/^(Data$|Type$|Kind\()/.test(p.type) && p.type !== "Quant"),
        };
      } else {
        info = { erased: [], liveMask: [] };
      }
      sigCache.set(k, info);
    }
    return info;
  };

  const ctrErased = new Map<string, boolean[]>();
  for (const d of Object.values(source.book.tlds)) {
    if (d.$ !== "ADT") continue;
    for (const ctorDecl of d.c) {
      ctrErased.set(ctorDecl.k, source.signature(ctorDecl.T).params.slice(d.n).map((p) => p.erased || p.proof));
    }
  }

  function renderBend(node: unknown, env: ReadonlyMap<number, string>, astEnv: ReadonlyMap<number, BendNode>): string {
    if (!node || typeof node !== "object") return "";
    const n = unwrapAnn(node);
    switch (n.$) {
      case "Var":
        return env.get(n.i as number) ?? String(n.k);
      case "Ref":
      case "Lit":
        return source.show(n as Term);
      case "Ctr": {
        const k = String(n.k);
        const xs = (n.x as unknown[]).map((x) => renderBend(x, env, astEnv));
        return ctor(source.name(k), xs);
      }
      case "App": {
        const xs: unknown[] = [];
        let h: BendNode = n;
        while (h.$ === "App") { xs.unshift(h.x); h = unwrapAnn(h.f); }
        if (h.$ === "Var" && astEnv.has(h.i as number)) {
          let cur: BendNode = astEnv.get(h.i as number)!;
          const nextEnv = new Map(env);
          let k = 0;
          while (k < xs.length && cur.$ === "Lam") {
            nextEnv.set(cur.i as number, renderBend(xs[k], env, astEnv));
            cur = unwrapAnn(cur.f);
            k++;
          }
          const rendered = renderBend(cur, nextEnv, astEnv);
          return k < xs.length ? app(rendered, xs.slice(k).map((x) => renderBend(x, env, astEnv))) : rendered;
        }
        if (h.$ === "Lam" && xs.length) {
          let cur: BendNode = h;
          const nextEnv = new Map(env);
          let k = 0;
          while (k < xs.length && cur.$ === "Lam") {
            nextEnv.set(cur.i as number, renderBend(xs[k], env, astEnv));
            cur = unwrapAnn(cur.f);
            k++;
          }
          const rendered = renderBend(cur, nextEnv, astEnv);
          return k < xs.length ? app(rendered, xs.slice(k).map((x) => renderBend(x, env, astEnv))) : rendered;
        }
        const headText = renderBend(h, env, astEnv);
        const argTexts = xs.map((x) => renderBend(x, env, astEnv));
        return app(headText, argTexts);
      }
      case "Let": {
        const ids = n.i as number[];
        const vals = n.v as unknown[];
        const nextEnv = new Map(env);
        const nextAst = new Map(astEnv);
        for (let j = 0; j < ids.length; j++) {
          const v = unwrapAnn(vals[j]);
          if (v.$ === "Lam") nextAst.set(ids[j]!, v);
          else nextEnv.set(ids[j]!, renderBend(v, nextEnv, nextAst));
        }
        return renderBend(n.f, nextEnv, nextAst);
      }
      default:
        return source.show(n as Term);
    }
  }

  // Build symbolic PatVal inputs matching fn.params.
  const bindings = new Map(fn.fixed);
  const patInputs: PatVal[] = [];
  let patIdx = 0;
  for (const p of fn.params) {
    const pt = subst(p.type, bindings);
    const fixedVal = fn.fixed.get(p.name);
    if (fixedVal !== undefined) {
      patInputs.push({ kind: "var", text: fixedVal });
      bindings.set(p.name, fixedVal);
    } else if (live(p)) {
      const pv = buildPatVal(c, row.patterns[patIdx++]!, pt, goalScope);
      patInputs.push(pv);
      bindings.set(p.name, pv.text);
    } else {
      const text = goalScope.get(p.name)?.text ?? p.name;
      patInputs.push({ kind: "var", text });
      bindings.set(p.name, text);
    }
  }

  const emittedKeys = new Set([...c.functions.values()].map((f) => f.key));
  const out: BendDeadCand[] = [];

  function applyParams(
    node: unknown,
    inputs: PatVal[],
    env: Map<number, string>,
    astEnv: Map<number, BendNode>,
    patEnv: Map<number, PatVal>,
    bSteps: BranchStep[],
    conds: CondEq[],
    depth: number,
  ): void {
    const n = unwrapAnn(node);
    if (!n || typeof n !== "object") return;
    if (inputs.length > 0) {
      if (n.$ === "Lam") {
        const pv = inputs[0]!;
        const nextEnv = new Map(env);
        const nextPat = new Map(patEnv);
        nextEnv.set(n.i as number, pv.text);
        nextPat.set(n.i as number, pv);
        applyParams(n.f, inputs.slice(1), nextEnv, astEnv, nextPat, bSteps, conds, depth);
        return;
      }
      if (n.$ === "Mat") {
        const pv = inputs[0]!;
        const matKey = String(n.k).split(/[.:]/).at(-1)!;
        if (pv.kind === "ctor") {
          if (pv.key === matKey) {
            applyParams(n.h, [...pv.args, ...inputs.slice(1)], env, astEnv, patEnv, bSteps, conds, depth);
          } else {
            applyParams(n.m, inputs, env, astEnv, patEnv, bSteps, conds, depth);
          }
          return;
        }
        const step = bSteps[0];
        if (step?.kind === "cond") {
          const nextConds = [...conds, { specExpr: step.scrut, bend: pv.text, type: "Bool" }];
          const ctorPv: PatVal = { kind: "ctor", key: step.want ? "True" : "False", args: [], text: step.want ? "True{}" : "False{}" };
          applyParams(n, [ctorPv, ...inputs.slice(1)], env, astEnv, patEnv, bSteps.slice(1), nextConds, depth);
          return;
        }
        if (step?.kind === "elim") {
          const domain = infer(c, step.scrut, obScope) ?? c.byTarget.get(step.type);
          if (domain) {
            const nextConds = [...conds, { specExpr: step.scrut, bend: pv.text, type: domain }];
            const ctorPv = buildPatVal(c, step.pattern, domain, obScope);
            applyParams(n, [ctorPv, ...inputs.slice(1)], env, astEnv, patEnv, bSteps.slice(1), nextConds, depth);
            return;
          }
        }
        return;
      }
    }
    walkBody(n, env, astEnv, patEnv, bSteps, conds, depth);
  }

  function walkBody(
    node: unknown,
    env: Map<number, string>,
    astEnv: Map<number, BendNode>,
    patEnv: Map<number, PatVal>,
    bSteps: BranchStep[],
    conds: CondEq[],
    depth: number,
  ): void {
    const n = unwrapAnn(node);
    if (!n || typeof n !== "object") return;

    if (n.$ === "Let") {
      const ids = n.i as number[];
      const vals = n.v as unknown[];
      const qs = n.q as { $?: string }[] | undefined;
      const nextEnv = new Map(env);
      const nextAst = new Map(astEnv);
      const nextPat = new Map(patEnv);
      for (let j = 0; j < ids.length; j++) {
        const v = unwrapAnn(vals[j]);
        if (qs?.[j]?.$ !== "None") walkBody(v, nextEnv, nextAst, nextPat, bSteps, conds, depth);
        if (v.$ === "Lam") nextAst.set(ids[j]!, v);
        else nextEnv.set(ids[j]!, renderBend(v, nextEnv, nextAst));
      }
      walkBody(n.f, nextEnv, nextAst, nextPat, bSteps, conds, depth);
      return;
    }

    if (n.$ === "Ctr") {
      const k = String(n.k);
      const xs = n.x as unknown[];
      const erased = ctrErased.get(k);
      for (let j = 0; j < xs.length; j++) {
        if (!erased?.[j]) walkBody(xs[j], env, astEnv, patEnv, bSteps, conds, depth);
      }
      if ((k === "Succ" || k === "Nat.Succ") && xs.length === 1) {
        out.push({ key: "Nat.add", args: [renderBend(xs[0], env, astEnv), "1n"], conds: [...conds] });
      }
      return;
    }

    if (n.$ === "App") {
      const xs: unknown[] = [];
      let h: BendNode = n;
      while (h.$ === "App") { xs.unshift(h.x); h = unwrapAnn(h.f); }

      // Computed Bool.pick(T, cond, thenBranch, elseBranch)
      if (h.$ === "Ref" && h.k === "Bool.pick" && xs.length === 4) {
        walkBody(xs[1], env, astEnv, patEnv, bSteps, conds, depth);
        const step = bSteps[0];
        if (step?.kind === "cond") {
          const bendCond = renderBend(xs[1], env, astEnv);
          const nextConds = [...conds, { specExpr: step.scrut, bend: bendCond, type: "Bool" }];
          walkBody(step.want ? xs[2] : xs[3], env, astEnv, patEnv, bSteps.slice(1), nextConds, depth);
        }
        return;
      }

      // Applied Mat: either on a known PatVal variable or a computed BranchStep scrutinee.
      if (h.$ === "Mat" && xs.length >= 1) {
        const scrut = unwrapAnn(xs[0]);
        if (scrut.$ === "Var" && patEnv.has(scrut.i as number)) {
          const pv = patEnv.get(scrut.i as number)!;
          if (pv.kind === "ctor") {
            const restPvs = xs.slice(1).map((x): PatVal => ({ kind: "var", text: renderBend(x, env, astEnv) }));
            applyParams(h, [pv, ...restPvs], env, astEnv, patEnv, bSteps, conds, depth);
            return;
          }
        }
        walkBody(scrut, env, astEnv, patEnv, bSteps, conds, depth);
        const step = bSteps[0];
        if (step?.kind === "cond") {
          const bendCond = renderBend(scrut, env, astEnv);
          const nextConds = [...conds, { specExpr: step.scrut, bend: bendCond, type: "Bool" }];
          const pv: PatVal = { kind: "ctor", key: step.want ? "True" : "False", args: [], text: step.want ? "True{}" : "False{}" };
          const restPvs = xs.slice(1).map((x): PatVal => ({ kind: "var", text: renderBend(x, env, astEnv) }));
          applyParams(h, [pv, ...restPvs], env, astEnv, patEnv, bSteps.slice(1), nextConds, depth);
          return;
        }
        if (step?.kind === "elim") {
          const domain = infer(c, step.scrut, obScope) ?? c.byTarget.get(step.type);
          if (domain) {
            const bendScrut = renderBend(scrut, env, astEnv);
            const nextConds = [...conds, { specExpr: step.scrut, bend: bendScrut, type: domain }];
            const pv = buildPatVal(c, step.pattern, domain, obScope);
            const restPvs = xs.slice(1).map((x): PatVal => ({ kind: "var", text: renderBend(x, env, astEnv) }));
            applyParams(h, [pv, ...restPvs], env, astEnv, patEnv, bSteps.slice(1), nextConds, depth);
            return;
          }
        }
        return;
      }

      // Applied let-bound lambda (e.g. dead_in_dead) or direct beta-redex.
      if ((h.$ === "Var" && astEnv.has(h.i as number)) || h.$ === "Lam") {
        const lam = h.$ === "Lam" ? h : astEnv.get(h.i as number)!;
        const pvs = xs.map((x): PatVal => ({ kind: "var", text: renderBend(x, env, astEnv) }));
        let cur: BendNode = lam;
        for (let k = 0; k < xs.length && cur.$ === "Lam"; k++) {
          if ((cur.q as { $?: string } | undefined)?.$ !== "None") {
            walkBody(xs[k], env, astEnv, patEnv, bSteps, conds, depth);
          }
          cur = unwrapAnn(cur.f);
        }
        applyParams(lam, pvs, env, astEnv, patEnv, bSteps, conds, depth);
        return;
      }

      // Call to a Bend Ref.
      if (h.$ === "Ref" && typeof h.k === "string") {
        const k = h.k;
        const { erased, liveMask } = sigInfo(k);
        for (let j = 0; j < xs.length; j++) {
          if (!erased[j]) walkBody(xs[j], env, astEnv, patEnv, bSteps, conds, depth);
        }
        if (k === "Nat.add" && xs.length === 2) {
          out.push({ key: "Nat.add", args: [renderBend(xs[0], env, astEnv), renderBend(xs[1], env, astEnv)], conds: [...conds] });
          return;
        }
        if (k === "Nat.mul" && xs.length === 2) {
          out.push({ key: "Nat.mul", args: [renderBend(xs[0], env, astEnv), renderBend(xs[1], env, astEnv)], conds: [...conds] });
          return;
        }
        if (k === "Nat.double" && xs.length === 1) {
          const a = renderBend(xs[0], env, astEnv);
          out.push({ key: "Nat.mul", args: [a, "2n"], conds: [...conds] });
          out.push({ key: "Nat.add", args: [a, a], conds: [...conds] });
          return;
        }
        if (k === "Nat.Succ" && xs.length === 1) {
          out.push({ key: "Nat.add", args: [renderBend(xs[0], env, astEnv), "1n"], conds: [...conds] });
          return;
        }
        if (emittedKeys.has(k)) {
          const liveArgs = xs.filter((_, j) => liveMask[j] ?? true).map((x) => renderBend(x, env, astEnv));
          out.push({ key: k, args: liveArgs, conds: [...conds] });
          return;
        }
        // Symbolically inline unemitted Bend helpers (e.g. generic wrappers) up to bounded depth.
        if (!emittedKeys.has(k) && !["Nat.add", "Nat.mul", "Nat.double", "Bool.pick"].includes(k) && depth < 4) {
          const hd = source.book.tlds[k];
          if (hd?.$ === "Def" && hd.v) {
            const pvs = xs.map((x): PatVal => ({ kind: "var", text: renderBend(x, env, astEnv) }));
            applyParams(source.bend.term_lower(hd.v), pvs, new Map(), new Map(), new Map(), bSteps, conds, depth + 1);
          }
        }
        return;
      }

      walkBody(h, env, astEnv, patEnv, bSteps, conds, depth);
      for (const x of xs) walkBody(x, env, astEnv, patEnv, bSteps, conds, depth);
      return;
    }
  }

  applyParams(source.bend.term_lower(decl.v), patInputs, new Map(), new Map(), new Map(), branches, [], 0);
  return out;
}

function makeDeadLaw(name: string, scope: Scope, left: string, right: string, type: string): string {
  const vars = [...scope.values()].filter((v) => !v.inline);
  const voidArg = vars.find((v) => v.empty);
  const proof = voidArg ? `  match ${voidArg.text}:` : "  {==}";
  return [
    `law ${name}:`,
    ...vars.map((v) => `  for ${v.erased ? "-" : ""}${v.text}: ${v.type}`),
    `  {${left} == ${right} : ${type}}`,
    `def ${app(name, vars.map((v) => v.text))}:`,
    proof,
    "",
  ].join("\n");
}

function readChoices(c: Catalog, e: Expr, type: string, scope: Scope): string[] {
  const seen = new Set<string>();
  const out: string[] = [];
  let limit = 1;
  for (let attempt = 0; attempt < limit; attempt++) {
    const reader = new Reader(c, attempt);
    const text = reader.read(e, type, scope);
    if (!seen.has(text)) { seen.add(text); out.push(text); }
    limit = Math.min(1 << Math.min(reader.choices, 5), 32);
  }
  return out;
}

function proveEq(c: Catalog, name: string, scope: Scope, specExpr: Expr, bendText: string, type: string): string | undefined {
  let readings: string[];
  try {
    readings = readChoices(c, specExpr, type, scope);
  } catch (e) {
    if (e instanceof NaNPayload) throw e;
    return undefined;
  }
  for (const left of readings) {
    const law = makeDeadLaw(name, scope, left, bendText, type);
    if (!c.source.tryLaw(law)) return law;
  }
  return undefined;
}

export function verifyDeadObligations(
  c: Catalog,
  guardName: string,
  def: Definition,
  row: GuardRow,
  deadObs: DeadObligation[],
  lines: string[] | undefined,
  counter: { n: number },
): void {
  if (!deadObs.length) return;
  const fn = c.functions.get(def.name);
  if (!fn) reject(`it asks for more than the function needs: ${deadObs[0]!.guardHead}`);
  const goal = possible(() => obligation(c, fn, { patterns: row.patterns, body: row.body }));
  if (!goal || [...goal.scope.values()].some((v) => v.empty)) return;

  for (const ob of deadObs) {
    const obScope: Scope = new Map(goal.scope);
    for (const step of ob.branches) {
      if (step.kind !== "elim") continue;
      const domain = infer(c, step.scrut, obScope) ?? c.byTarget.get(step.type);
      if (domain) bind(c, step.pattern, domain, obScope, false);
    }

    let wantKey: string;
    const argTypes: string[] = [];
    if (ob.kind === "op") {
      wantKey = ob.op === "+" ? "Nat.add" : "Nat.mul";
      if (ob.args.length !== 2) reject(`it asks for more than the function needs: ${ob.guardHead}`);
      argTypes.push("Nat", "Nat");
    } else {
      const callee = c.functions.get(ob.callee);
      if (!callee) reject(`it asks for more than the function needs: ${ob.guardHead}`);
      wantKey = callee.key;
      const bindings = new Map(callee.fixed);
      const reader = new Reader(c, 0);
      let argIdx = 0;
      try {
        for (const p of callee.params) {
          const pt = subst(p.type, bindings);
          const fixedVal = callee.fixed.get(p.name);
          if (fixedVal !== undefined) {
            bindings.set(p.name, fixedVal);
          } else if (live(p)) {
            if (argIdx >= ob.args.length) reject(`it asks for more than the function needs: ${ob.guardHead}`);
            const sa = reader.read(ob.args[argIdx++]!, pt, obScope);
            argTypes.push(pt);
            bindings.set(p.name, sa);
          }
        }
      } catch (e) {
        if (e instanceof NaNPayload) throw e;
        reject(`it asks for more than the function needs: ${ob.guardHead}`);
      }
      if (argIdx !== ob.args.length) reject(`it asks for more than the function needs: ${ob.guardHead}`);
    }

    const candidates = extractBendDeadCandidates(c, fn, row, goal.scope, ob.branches, obScope)
      .filter((cand) => cand.key === wantKey && cand.args.length === ob.args.length);

    let provedText: string | undefined;
    for (const cand of candidates) {
      const laws: string[] = [];
      let ok = true;
      let idx = 0;
      for (const ce of cand.conds) {
        const law = proveEq(c, `dead_${guardName}_${counter.n + 1}_c${idx++}`, obScope, ce.specExpr, ce.bend, ce.type);
        if (!law) { ok = false; break; }
        laws.push(law);
      }
      for (let j = 0; ok && j < ob.args.length; j++) {
        const law = proveEq(c, `dead_${guardName}_${counter.n + 1}_a${j}`, obScope, ob.args[j]!, cand.args[j]!, argTypes[j]!);
        if (!law) { ok = false; break; }
        laws.push(law);
      }
      if (ok) {
        counter.n++;
        provedText = laws.join("\n");
        break;
      }
    }
    if (!provedText) reject(`it asks for more than the function needs: ${ob.guardHead}`);
    lines?.push(provedText);
  }
}
