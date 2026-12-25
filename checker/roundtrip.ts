#!/usr/bin/env bun
import { mkdirSync, renameSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { parseArgs } from "node:util";
import { cover, expr, parseSpecs, type Clause } from "./antt.ts";
import { compiler, Source, type Engine } from "./book.ts";
import { Catalog, message, type Function, type Problem } from "./catalog.ts";
import { file } from "./pins.ts";
import { arms, bind, cases, obligation, possible, select } from "./clauses.ts";
import { crateName, lawStatements, links } from "./contracts.ts";
import { checkEffectsCore, type EffectsCoreResult } from "./core/effects_core.ts";
import { checkLawsCore } from "./core/laws.ts";
import { checkSpecCore } from "./core/spec.ts";
import { checkGuards } from "./guards.ts";
import { readLaw } from "./laws.ts";
import { Reader } from "./reader.ts";
import { NaNPayload, table } from "./tables.ts";
import { infer } from "./primitives.ts";
import { reject } from "./source.ts";
import { deepen } from "./stack.ts";

export type CheckedBy = "core" | "reader";
export type Report = {
  functions: number;
  equations: number;
  confirmed: number;
  laws?: number;
  unread: Problem[];
  outside: Problem[];
  expanded?: Problem[];
  checkedBy?: Record<string, CheckedBy>;
  lawsCheckedBy?: Record<string, CheckedBy>;
  fallback?: Problem[];
};
export function summary(r: Report) {
  const fns = Object.values(r.checkedBy ?? {});
  const core = fns.filter((k) => k === "core").length;
  const reader = fns.filter((k) => k === "reader").length;
  const lws = Object.values(r.lawsCheckedBy ?? {});
  const coreLaws = lws.filter((k) => k === "core").length;
  const readerLaws = lws.filter((k) => k === "reader").length;
  const fnPart = fns.length ? ` core=${core} reader=${reader}` : "";
  const lawPart = r.laws === undefined ? "" : ` laws=${r.laws}${lws.length ? ` core_laws=${coreLaws} reader_laws=${readerLaws}` : ""}`;
  return `ROUNDTRIP functions=${r.functions} equations=${r.equations} confirmed=${r.confirmed}${fnPart}${lawPart} outside=${r.outside.length} unread=${r.unread.length}`;
}
export function formatAttribution(r: Report): string[] {
  const out: string[] = [];
  const reasons = new Map((r.fallback ?? []).map((p) => [p.name, p.reason]));
  const general = [...new Set((r.fallback ?? []).filter((p) => !p.name.startsWith("law ")).map((p) => p.reason))].join("; ");
  for (const [name, by] of Object.entries(r.checkedBy ?? {})) {
    const why = by === "reader" ? (reasons.get(name) ?? (general || undefined)) : undefined;
    out.push(`CHECKED ${name}: ${by}${why ? ` (${why})` : ""}`);
  }
  const lws = Object.entries(r.lawsCheckedBy ?? {});
  if (lws.length) {
    const core = lws.filter(([, b]) => b === "core").length;
    const reader = lws.length - core;
    out.push(`CHECKED laws: core=${core} reader=${reader}`);
    for (const [name, by] of lws) {
      if (by === "reader") {
        const why = reasons.get(`law ${name}`);
        out.push(`CHECKED law ${name}: reader${why ? ` (${why})` : ""}`);
      }
    }
  }
  return out;
}

// An inlined function has no independent contract. Follow every use back to
// a proved caller, without mistaking a recursive cycle for a caller.
function account(c: Catalog, report: Report, checked: Set<string>) {
  const translated = new Set([...c.functions.values()].map((fn) => fn.key));
  for (const [key, generic] of c.omitted) {
    const name = c.source.name(key);
    const seen = new Set([key]);
    const roots = new Set<string>();
    for (const k of seen) {
      for (const caller of c.callers.get(k) ?? []) {
        if (c.omitted.has(caller)) seen.add(caller);
        // A function of LAWS.bend is there only if a law uses it.
        else if (caller.startsWith("K:") || translated.has(caller)) roots.add(caller);
      }
    }
    const callers = [...roots];
    if ((!generic && !callers.length) || callers.some((k) => !checked.has(k))) {
      report.unread.push({ name, reason: "no matching definition or complete caller proof" });
    } else {
      const reason = callers.length ? `uses covered by ${callers.map((k) => c.source.name(k)).join(", ")}` : "unused generic";
      (report.expanded ??= []).push({ name, reason });
    }
  }
}

type Proof = { text: string; used: Set<string>; count: number };
function prove(c: Catalog, goal: ReturnType<typeof obligation>, row: Clause, name: string): Proof {
  try {
    return direct(c, goal, row, name);
  } catch (error) {
    const proof = table(c, goal, row.body, name);
    if (!proof) throw error;
    return proof;
  }
}

function direct(c: Catalog, goal: ReturnType<typeof obligation>, row: Clause, name: string, depth = 0): Proof {
  if (depth > 48) reject("continuation expansion limit");
  if (/\.then(?: |$)/.test(c.generated.get(row.body.head) ?? "")) {
    const def = c.specs.defs.get(row.body.head) ?? reject("missing continuation");
    const body = select(c, def, row.body.args);
    if (body.head === "elim") {
      const proof = direct(c, goal, { ...row, body }, name, depth + 1);
      proof.used.add(def.name);
      return proof;
    }
  }
  // A call with a neutral argument may not unfold in Bend. Prove
  // f(xs) = helper(..., scrutinee), then check helper on every constructor.
  if (row.body.head === "elim") {
    const x = row.body.args[0]!;
    const { type } = arms(c.specs, row.body);
    const domain = infer(c, x, goal.scope) ?? c.byTarget.get(type);
    if (domain) for (const context of c.source.stuck(goal.law(name, "0n"))) {
      const reader = new Reader(c, 0);
      const link = goal.law(name, context(reader.read(x, domain, goal.scope)));
      if (!c.source.tryLaw(link)) {
        const v = expr("back_case");
        const parts = cases(c, { patterns: [v], body: expr("elim", v, ...row.body.args.slice(1)) });
        const proofs = [link];
        let count = 1;
        for (const [i, part] of parts.entries()) {
          const scope = new Map(goal.scope);
          const a = possible(() => bind(c, part.patterns[0]!, domain, scope));
          if (a === undefined) continue;
          const left = context(a);
          const branch = direct(c, { ...goal, scope, law: (n, rhs, lhs = left, env = scope) => goal.law(n, rhs, lhs, env) },
            part, `${name}_case${i}`, depth + 1);
          proofs.push(branch.text);
          count += branch.count;
          for (const h of branch.used) reader.used.add(h);
        }
        return { text: proofs.join("\n"), used: reader.used, count };
      }
    }
  }
  let why = "no reading";
  let count = 1;
  let request: Reader["request"];
  let failure: unknown;
  for (let n = 0; n < count; n++) {
    const reader = new Reader(c, n === 32 ? -1 : n);
    let rhs: string;
    try {
      rhs = reader.read(row.body, goal.type, goal.scope);
    } catch (e) {
      if (e instanceof NaNPayload) throw e;
      if (!n) failure = e;
      continue;
    } finally {
      count = Math.max(count, Math.min(33, 2 ** reader.choices));
    }
    const text = goal.law(name, rhs);
    const error = c.source.tryLaw(text);
    if (!error) return { text, used: reader.used, count: 1 };
    if (!n && reader.request?.text === rhs) request = reader.request;
    if (!n) why = error;
  }
  if (failure) throw failure;
  // Separate the request from its continuation. The link proves the
  // operation and arguments; the next law quantifies over every reply.
  if (request) {
    const { call, result, fresh, answer, next, used } = request;
    if (!result) {
      const scope = new Map(goal.scope);
      scope.set(fresh, { text: `(${call})`, type: answer, inline: true });
      const proof = direct(c, { ...goal, scope }, { patterns: [], body: next }, `${name}_value`, depth + 1);
      for (const h of used) proof.used.add(h);
      return proof;
    }
    const left = c.source.continuation(goal.law(name, "0n"), fresh);
    if (left) {
      const link = goal.law(name, `${call}(${result}, ${fresh} => ${left})`);
      if (!c.source.tryLaw(link)) {
        const scope = new Map(goal.scope);
        scope.set(fresh, { text: fresh, type: answer });
        const proof = direct(c, { ...goal, scope, law: (n, rhs, lhs = left, env = scope) => goal.law(n, rhs, lhs, env) },
          { patterns: [], body: next }, `${name}_reply`, depth + 1);
        for (const h of proof.used) used.add(h);
        return { text: `${link}\n${proof.text}`, used, count: proof.count + 1 };
      }
    }
  }
  return reject(`Bend rejected ${name}: ${why}`);
}

export async function roundtrip(engine: Engine, kernel: string, out: string, { laws, proved, progress }: { laws?: string; proved?: boolean; progress?: (phase: string) => void } = {}): Promise<Report> {
  const report: Report = { functions: 0, equations: 0, confirmed: 0, unread: [], outside: [] };
  const back = join(out, "roundtrip/Back.bend");
  const read = (path: string) => file(join(out, path)).toString("utf8");
  const lines: string[] = [];
  mkdirSync(dirname(back), { recursive: true });
  try {
    const manifest = read("bend2rattle.manifest.json");
    crateName(manifest, read);
    const rows = links(manifest, read("src/kernel.rt"));
    const text = read("specs/Lib.antt");
    if (text.length > 5_000_000) reject("specification exceeds reader limit");
    const spec = parseSpecs(text, new Set(rows.rows.map((r) => r.antt_name)));
    rows.check(spec.data);
    const source = new Source(engine, kernel, laws);
    await source.load(back);
    const c = new Catalog(source, spec, rows);
    const used = new Set<string>();
    const checked = new Set<string>();
    const incomplete = new Set<string>();
    const outsideKeys = new Map<string, string>();
    lines.push(...source.imports, "");
    report.unread.push(...c.errors);
    if (c.outside.length) {
      report.outside.push(...c.outside);
      writeFileSync(back, [...lines, ...c.outside.map((p) => `# Outside: ${p.name}: ${p.reason}`)].join("\n") + "\n");
      return report;
    }
    if (c.functions.size) report.checkedBy = {};
    let coreConfirmedAll = false;
    let coreProofFile: string | undefined;
    if (!report.unread.length && /^from |^use /m.test(text)) {
      progress?.("spec core");
      let coreSpec: EffectsCoreResult = await checkSpecCore(engine, kernel, out, {
        lawsPath: laws,
        workDir: dirname(back),
        preloaded: { read, manifest, rows, specText: text, spec, source, catalog: new Catalog(source, spec, rows) },
      });
      if (!coreSpec.errors.length && !coreSpec.outside.length && coreSpec.fallback.length) {
        progress?.("effects core");
        const effSpec = await checkEffectsCore(engine, kernel, out, {
          lawsPath: laws,
          workDir: dirname(back),
          wholeFileAlreadyChecked: coreSpec.wholeFileChecked,
          preloaded: { read, manifest, rows, specText: text, spec, source, catalog: new Catalog(source, spec, rows) },
        });
        if (effSpec.errors.length || effSpec.outside.length || (effSpec.wholeFileChecked && !effSpec.fallback.length && effSpec.checked.length)) {
          coreSpec = effSpec;
        } else if (effSpec.fallback.length && !effSpec.fallback.every((p) => /U32 wrap|Word|F32 float/.test(p.reason))) {
          coreSpec = effSpec;
        }
      }
      if (coreSpec.errors.length) {
        report.functions = c.functions.size;
        report.unread.push(...coreSpec.errors);
      } else if (coreSpec.outside.length) {
        report.functions = c.functions.size;
        report.outside.push(...coreSpec.outside);
        for (const p of coreSpec.outside) {
          const fn = c.functions.get(p.name);
          if (fn) outsideKeys.set(fn.key, c.source.name(fn.key));
        }
      } else if (coreSpec.wholeFileChecked && !coreSpec.fallback.length && coreSpec.checked.length) {
        const coreSet = new Set(coreSpec.checked);
        const allMappedInCore = [...c.functions.keys()].every((name) => coreSet.has(name));
        if (allMappedInCore) {
          coreConfirmedAll = true;
          coreProofFile = coreSpec.proofFile;
          report.functions = c.functions.size;
          const eqs = coreSpec.equations ?? c.functions.size;
          report.equations = eqs;
          report.confirmed = eqs;
          for (const [name, fn] of c.functions) {
            checked.add(fn.key);
            report.checkedBy![name] = "core";
          }
          for (const h of coreSpec.checked) used.add(h);
          for (const u of coreSpec.used ?? []) used.add(u);
        } else {
          for (const name of c.functions.keys()) {
            if (!coreSet.has(name)) (report.fallback ??= []).push({ name, reason: "not covered by spec core" });
          }
        }
      } else if (coreSpec.fallback.length) {
        (report.fallback ??= []).push(...coreSpec.fallback);
      }
    }
    if (!coreConfirmedAll && !report.unread.length && !report.outside.length) {
      for (const [name, fn] of c.functions) {
        progress?.(name);
        report.functions++;
        const before = report.confirmed;
        const failures = report.unread.length;
        const outsideBefore = report.outside.length;
        let n = 0;
        for (const clause of fn.def.clauses) {
          let parts: Clause[];
          try { parts = cases(c, clause); }
          catch (e) { report.equations++; report.unread.push({ name, reason: message(e) }); continue; }
          for (const row of parts) {
            const law = `back_${name}_${++n}`;
            report.equations++;
            try {
              const goal = possible(() => obligation(c, fn, row));
              if (!goal) { report.equations--; continue; }
              const proof = prove(c, goal, row, law);
              for (const helper of proof.used) used.add(helper);
              for (const pattern of row.patterns) if (pattern.head === "$word" && pattern.args[1]) used.add(pattern.args[1].head);
              lines.push(proof.text);
              report.equations += proof.count - 1;
              report.confirmed += proof.count;
            } catch (e) {
              if (e instanceof NaNPayload) {
                report.equations--;
                report.outside.push({ name: law, reason: e.message });
                outsideKeys.set(fn.key, c.source.name(fn.key));
                for (const model of c.models.keys()) used.add(model);
                continue;
              }
              report.unread.push({ name: law, reason: source.explain(e) });
            }
          }
        }
        if (report.confirmed === before && report.unread.length === failures && report.outside.length === outsideBefore) {
          report.unread.push({ name, reason: "no reachable equation proved" });
        }
        if (report.confirmed > before && report.unread.length === failures && report.outside.length === outsideBefore) {
          checked.add(fn.key);
          report.checkedBy![name] = "reader";
        } else {
          incomplete.add(fn.key);
        }
      }
    }
    const outsideDeps = new Map(outsideKeys);
    for (const [key, root] of outsideDeps) {
      for (const caller of c.callers.get(key) ?? []) {
        if (!outsideDeps.has(caller)) outsideDeps.set(caller, root);
      }
    }
    const lawOutsideDep = (name: string): string | undefined => {
      if (!outsideDeps.size) return;
      const decl = source.book.tlds[`L:${name}`];
      if (decl?.$ !== "Def") return;
      const seen = (node: unknown): string | undefined => {
        if (!node || typeof node !== "object") return;
        if ("$" in node && node.$ === "Ref" && "k" in node && typeof node.k === "string") {
          return outsideDeps.get(node.k);
        }
        for (const v of Object.values(node)) {
          const hit = seen(v);
          if (hit) return hit;
        }
      };
      return seen(JSON.parse(source.bend.term_key(source.bend.term_lower(decl.T))));
    };
    const statements = lawStatements(manifest, spec, read);
    const bendLaws = Object.entries(source.book.tlds)
      .filter(([key, d]) => key.startsWith("L:") && d.$ === "Def" && d.l)
      .map(([key]) => key.slice(2));
    const bendLawSet = new Set(bendLaws);
    if (statements.size || bendLaws.length) report.laws = 0;
    if (statements.size && !laws) report.unread.push({ name: "laws", reason: "needs --laws LAWS.bend" });
    else if (statements.size && laws) {
      report.lawsCheckedBy = {};
      progress?.("laws core");
      const coreLaws = await checkLawsCore(engine, kernel, laws, out, {
        proved,
        workDir: dirname(back),
        preloaded: { read, manifestText: manifest, rows, specText: text, spec, statements, source, catalog: c },
      });
      for (const helper of coreLaws.used ?? []) used.add(helper);
      for (const name of coreLaws.checked) {
        const dep = lawOutsideDep(name);
        if (dep) {
          report.outside.push({ name: `law ${name}`, reason: `depends on ${dep}, which is outside what read-back confirms` });
          continue;
        }
        report.laws!++;
        report.lawsCheckedBy[name] = "core";
      }
      for (const p of coreLaws.outside) report.outside.push({ name: `law ${p.name}`, reason: p.reason });
      for (const p of coreLaws.errors) {
        const label = p.name === "crate" || p.name === "LawsCore" ? p.name : `law ${p.name}`;
        report.unread.push({ name: label, reason: p.reason });
      }
      for (const fb of coreLaws.fallback) {
        const statement = statements.get(fb.name);
        if (!statement) {
          report.unread.push({ name: `law ${fb.name}`, reason: "Rattle does not state this law" });
          continue;
        }
        progress?.(`law ${fb.name} (reader)`);
        (report.fallback ??= []).push({ name: `law ${fb.name}`, reason: fb.reason });
        try {
          const law = readLaw(c, fb.name, statement);
          lines.push(law.text);
          for (const helper of law.used) used.add(helper);
          const dep = lawOutsideDep(fb.name);
          if (law.less && !proved) report.outside.push({ name: `law ${fb.name}`, reason: law.less });
          else if (dep) report.outside.push({ name: `law ${fb.name}`, reason: `depends on ${dep}, which is outside what read-back confirms` });
          else {
            report.laws!++;
            report.lawsCheckedBy[fb.name] = "reader";
          }
        } catch (e) {
          if (e instanceof NaNPayload) {
            report.outside.push({ name: `law ${fb.name}`, reason: e.message });
            for (const model of c.models.keys()) used.add(model);
            continue;
          }
          report.unread.push({ name: `law ${fb.name}`, reason: source.explain(e) });
        }
      }
    }
    // Every law that Bend sees in LAWS.bend and every law in the Rattle crate must be
    // accounted for by Bend's own book, never by a regex over source text.
    const outsideLaws = new Set(report.outside.filter((p) => p.name.startsWith("law ")).map((p) => p.name.slice(4)));
    const unreadLaws = new Set(report.unread.filter((p) => p.name.startsWith("law ")).map((p) => p.name.slice(4)));
    for (const name of bendLaws) {
      if (!statements.has(name)) {
        if (!unreadLaws.has(name)) {
          report.unread.push({ name: `law ${name}`, reason: "Rattle does not prove it" });
          unreadLaws.add(name);
        }
      } else if (!report.lawsCheckedBy?.[name] && !outsideLaws.has(name) && !unreadLaws.has(name)) {
        report.unread.push({ name: `law ${name}`, reason: "Bend sees this law, but read-back did not check it" });
        unreadLaws.add(name);
      }
    }
    for (const name of statements.keys()) {
      if (!bendLawSet.has(name)) {
        if (laws && !unreadLaws.has(name)) {
          report.unread.push({ name: `law ${name}`, reason: "LAWS.bend does not have it" });
          unreadLaws.add(name);
        }
      } else if (!report.lawsCheckedBy?.[name] && !outsideLaws.has(name) && !unreadLaws.has(name)) {
        report.unread.push({ name: `law ${name}`, reason: "Rattle states this law, but read-back did not check it" });
        unreadLaws.add(name);
      }
    }
    if ((bendLaws.length || statements.size) && !report.unread.length &&
        ((report.laws ?? 0) + outsideLaws.size !== bendLaws.length || bendLaws.length !== statements.size)) {
      report.unread.push({
        name: "laws",
        reason: `law count mismatch: Bend saw ${bendLaws.length}, Rattle stated ${statements.size}, read-back accounted for ${(report.laws ?? 0) + outsideLaws.size}`,
      });
    }
    for (const key of incomplete) checked.delete(key);
    account(c, report, checked);
    if (!coreConfirmedAll) report.unread.push(...checkGuards(c, rows.guarded.values(), report.outside, lines));
    // Unfolding one continuation is not evidence for its siblings.
    for (const [name, origin] of c.generated) {
      if (!/^(resume|apply|start)\./.test(origin) || !used.has(name)) continue;
      const type = spec.defs.get(name)!.types[0]!;
      for (const tag of spec.data.get(type)?.keys() ?? []) {
        if (used.has(`${name}:${tag}`)) continue;
        // start runs local programs only. A handle belongs to the host.
        const guard = spec.guards.get(`${name}_fits`);
        if (origin.startsWith("start.") && tag === `${type}Handle` && rows.guarded.has(name) &&
            guard && guard.types.join() === `${type},Bool`) {
          cover(spec.data, [type], guard.clauses.map((r) => r.patterns), guard.name);
          const fits = select(c, guard, [expr(tag, expr("#id"))]);
          if (fits.head === "false" && !fits.args.length) {
            lines.push(`# ${name}: ${tag} excluded by ${guard.name}`);
            continue;
          }
        }
        report.unread.push({ name, reason: `unread case ${tag}` });
      }
    }
    for (const name of spec.defs.keys()) {
      if (!used.has(name) && !c.functions.has(name) && !c.errors.some((p) => p.name === name)) {
        report.unread.push({ name, reason: "unread auxiliary definition" });
      }
    }
    if (!report.equations && !report.unread.length && !report.outside.length) reject("no runtime equations");
    if (coreConfirmedAll && coreProofFile && lines.length <= source.imports.length + 1) {
      renameSync(coreProofFile, back);
    } else {
      for (const p of report.outside) lines.push(`# Outside: ${p.name}: ${p.reason}`);
      for (const p of report.expanded ?? []) lines.push(`# ${p.name}: ${p.reason}`);
      for (const p of report.unread) lines.push(`# Unread: ${p.name.replace(/\s/g, " ")}`);
      writeFileSync(back, lines.join("\n") + "\n");
      if (report.confirmed && !coreConfirmedAll) {
        progress?.("whole proof file");
        await source.checkFile(back);
      }
    }
  } catch (e) {
    report.confirmed = 0;
    delete report.expanded;
    report.unread.push({ name: "crate", reason: message(e) });
    writeFileSync(back, "# Unconfirmed: " + message(e).replace(/\s+/g, " ").slice(0, 500) + "\n");
  }
  return report;
}

if (import.meta.main) {
  deepen(import.meta.path);
  const path = { type: "string" } as const;
  const { kernel, laws, out } = parseArgs({ options: { kernel: path, laws: path, out: path } }).values;
  if (!kernel || !out) reject("usage: bun checker/roundtrip.ts --kernel K.bend [--laws LAWS.bend] --out CRATE");
  const progress = process.env.B2R_TRACE_CHECK ? (phase: string) => console.error(`CHECKING ${phase}`) : undefined;
  const report = await roundtrip(await compiler(), kernel, out, { laws, progress });
  for (const { name, reason } of report.outside) console.error(`OUTSIDE ${name}: ${reason}`);
  for (const { name, reason } of report.expanded ?? []) console.error(`EXPANDED ${name}: ${reason}`);
  for (const { name, reason } of report.unread) console.error(`UNREAD ${name}: ${reason.replace(/\s+/g, " ").slice(0, 360)}`);
  for (const line of formatAttribution(report)) console.log(line);
  console.log(summary(report));
  if (report.unread.length || report.equations !== report.confirmed) process.exitCode = 1;
}
