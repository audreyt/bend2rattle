// not Bend: b2r's untrusted hint generator. Bend checks each resume against run
// and the whole decoded program against the original function.
import type { Expr } from "../antt.ts";
import type { Catalog } from "../catalog.ts";
import { bind, cases, type Scope } from "../clauses.ts";
import { Reader } from "../reader.ts";
import { root } from "../types.ts";
import type { CrateModel } from "./effects_core.ts";

/**
 * A subprogram returns a fallible text reply. Its caller has several distinct
 * continuations for that same reply type. Keep IO.pass folded both at the
 * current match and under earlier requests: at a neutral answer Bend cannot
 * identify a case tree returning IO.OP with IO.pass returning a function.
 */
export function repeatedTryHints(catalog: Catalog, model: CrateModel, step: string): typeof Reader {
  const result = model.steps.get(step);
  const users = catalog.callers.get("IO.try");
  if (!result?.isIO || !users) return Reader;
  const callers = model.fns.filter((f) => f.resultAnTT === step && users.has(f.catFn.key));
  if (!callers.length) return Reader;

  // Match a call edge, not a pair of unrelated IO signatures in the crate.
  const replies = new Set<string>();
  for (const f of model.fns) {
    const sub = model.steps.get(f.resultAnTT);
    if (!sub?.isIO || sub === result) continue;
    const from = catalog.callers.get(f.catFn.key);
    if (callers.some((g) => from?.has(g.catFn.key))) replies.add(sub.resAnTT);
  }
  const halt = result.actions.find((a) => a.kind === "halt");
  const reply = [...model.afters.values()].find((a) =>
    a.stepAnTT === step && a.destructuresAns && a.constructors.length > 1 &&
    root(a.ansBend) === "Result" && replies.has(a.ansAnTT));
  if (!reply || !halt) return Reader;
  const variants = model.typeByAnTT.get(reply.ansAnTT)?.variants ?? [];
  const done = variants.find((v) => v.bend === "Done" && v.liveFieldBends[0] === "String");
  const fail = variants.find((v) => v.bend === "Fail");
  const errorType = fail?.liveFieldAnTTs[0];
  if (!done || !fail || !errorType) return Reader;
  const tuple = model.typeByAnTT.get(errorType)?.variants.find((v) =>
    v.bend === "Tuple" && v.liveFieldBends[0] === "U32" && v.liveFieldBends[1] === "String");
  if (!tuple) return Reader;
  const domain = reply.ansBend;
  const output = result.resBend;
  const haltTag = halt.ctorAnTT;
  const doneTag = done.antt;
  const failTag = fail.antt;
  const tupleTag = tuple.antt;

  return class extends Reader {
    override read(term: Expr, type: string, scope: Scope): string {
      const x = term.args[0];
      if (term.head !== "elim" || type !== `IO.OP<${output}>` || !x || x.args.length || scope.get(x.head)?.type !== domain) {
        return super.read(term, type, scope);
      }

      // Only fold a direct propagation of the original code and message.
      // The Fail proof still runs the actual branch for arbitrary fields.
      const rows = cases(this.c, { patterns: [x], body: term });
      const success = rows.find((r) => r.patterns[0]?.head === doneTag);
      const error = rows.find((r) => r.patterns[0]?.head === failTag);
      const value = success?.patterns[0]?.args[0];
      const pair = error?.patterns[0]?.args[0];
      if (rows.length !== 2 || !success || !value || value.args.length || scope.has(value.head) ||
          pair?.head !== tupleTag || pair.args.length !== 2 ||
          error?.body.head !== haltTag || error.body.args.length !== 2 ||
          !error.body.args.every((arg, i) => !arg.args.length && arg.head === pair.args[i]?.head)) {
        return super.read(term, type, scope);
      }

      const answer = super.read(x, domain, scope);
      const inner = new Map(scope);
      const name = bind(this.c, value, "String", inner);
      const body = super.read(success.body, type, inner);
      return `IO.pass(String, ${answer})(${output}, ${name} => ${body})`;
    }
  };
}
