// not Bend: b2r's untrusted planner selects the continuation and emits Bend obligations over spec().
import { expr, type Expr } from "../antt.ts";
import type { Catalog } from "../catalog.ts";
import { reduce, select, type Scope } from "../clauses.ts";
import type { Reader } from "../reader.ts";
import type { CrateModel } from "./effects_core.ts";
import { natJoinParts } from "./io_join.ts";
import { peelPa, quote, type DefAst } from "./spec_common.ts";

// LiteralPool emits at most 24 characters per definition, tail first.
// Never discount the depth of a computation, even inside a Text definition.
function textChunk(d: DefAst, pool: ReadonlySet<string>): boolean {
  const [eq] = d.eqs;
  if (!pool.has(d.name) || d.eqs.length !== 1 || !eq) return false;
  let t = peelPa(eq.r);
  for (let n = 0; n < 24 && t.k === "Ap"; n++) {
    const cons = peelPa(t.f);
    if (cons.k !== "Ap" || peelPa(cons.x).k !== "Nu") return false;
    const head = peelPa(cons.f);
    if (head.k !== "Nm" || head.s !== "SCon") return false;
    t = peelPa(t.x);
  }
  return t.k === "Nm" && (t.s === "SNil" || pool.has(t.s));
}

export function spawnJoinPlan(c: Catalog, model: CrateModel, deep: DefAst[]) {
  if (model.closures.size !== 1) return;
  const [program] = model.closures.values();
  const [local] = program?.localCtors ?? [];
  if (!program?.isIO || !program.dispatchDefName || !program.fitsDefName || !program.hasHandle ||
      !local || program.localCtors.length !== 1) return;
  const parts = natJoinParts(model);
  if (!parts) return;
  const { channel, step, recv, close, receive, unit, reply, state, opacity } = parts;
  if (local.fieldAnTTs.filter(t => t === channel.antt).length !== 1) return;
  // Installing the answer to new must not displace a saved channel.
  for (const af of model.afters.values()) {
    const slots = af.ansAnTT === channel.antt ? 0 : 1;
    if (af.constructors.some(k => k.fieldAnTTs.filter(t => t === channel.antt).length > slots)) return;
  }
  const pool = new Set(model.lits.filter(l => l.resAnTT === "Text").map(l => l.antt));
  if (!deep.every(d => textChunk(d, pool))) return;

  const spawn = parts.only("IO.spawn");
  const emit = step.actions.find(a => a.kind === "emit");
  if (!spawn || spawn.fieldAnTTs[0] !== program.antt || spawn.stepAnTT !== step.stepAnTT || !emit ||
      [...model.afters.values()].some(a => a !== receive && a.destructuresAns)) return;

  const some = reply.variants.find(v => v.bend === "Some");
  const resume = c.specs.defs.get(receive.resumeDefName);
  if (!resume || !reply.encName || !some || some.liveFieldBends.join() !== "Nat") return;
  const next = expr(state.tag, expr("#channel"));
  const split = select(c, resume, [next, expr("#reply")]);
  if (split.head !== "elim" || split.args[0]?.head !== "#reply" || split.args[0].args.length) return;

  // The inline Unit resume has no decoder pattern from which to infer the
  // width. Follow the actual Some branch, not the order of the Unit tags.
  const success = select(c, resume, [next, expr(some.antt, expr("#value"))]);
  if (success.head !== close.ctorAnTT || success.args.length !== 2 || !success.args[1]) return;
  const saved = reduce(c, success.args[1]);
  const callback = unit.constructors.find(k => k.tag === saved.head);
  if (!callback || callback.fieldAnTTs.length !== 1 || callback.fieldAnTTs[0] !== "ℕ") return;
  const unitType = model.typeByAnTT.get(unit.ansAnTT);
  if (!unitType) return;
  const run = (name: string, args: string) => `run(def_eqs(spec(), ${quote(name)}), ${quote(name)}, [${args}])`;
  const captured = run(receive.resumeDefName,
    `Ok{${reply.code}{}, ${reply.encName}(Some{x})}, Ok{T_${receive.afterAnTT}{}, M_${state.tag}{ch}}`);
  const returned = run(unit.resumeDefName,
    `Ok{${unitType.code}{}, u}, Ok{T_${unit.afterAnTT}{}, M_${callback.tag}{x}}`);
  const proofs = `law join_close_capture:
  for +ch: ${channel.elType}
  for +x: Nat
  {${captured} == Ok{T_${step.stepAnTT}{}, M_${close.ctorAnTT}{ch, M_${callback.tag}{x}}} : Val}
def join_close_capture(ch, x):
  {==}

law join_close_return:
  for x: rg_type(rg_at(rg_fields(${quote(callback.tag)}), 0n), Empty)
  for u: ${unitType.elType}
  {${returned} == Ok{T_${step.stepAnTT}{}, M_${emit.ctorAnTT}{x}} : Val}
def join_close_return(x, u):
  {==}
`;

  // Reader has already followed the full target, including both replies.
  // Fold only the terminal join in its hint. Keep the actual action and
  // require the same channel in the action, request and saved state.
  const fold = (body: Expr, request: Reader["request"], scope: Scope) => {
    if (!request || request.result !== "Nat" || body.head !== spawn.ctorAnTT ||
        body.args[0]?.head !== local.tag || request.next.head !== recv.ctorAnTT) return;
    const [ch, k] = request.next.args;
    const storedChannel = body.args[0].args[local.fieldAnTTs.indexOf(channel.antt)];
    if (!ch || ch.args.length || k?.head !== state.tag || k.args.length !== 1 ||
        k.args[0]?.head !== ch.head || k.args[0].args.length ||
        storedChannel?.head !== ch.head || storedChannel.args.length) return;
    const input = scope.get(ch.head);
    if (input?.type !== channel.bend) return;
    return `${request.call}(Nat, ${request.fresh} => IO.join(Nat, ${input.text})(Nat, v => Emit{v}))`;
  };
  return { receive, channel: channel.antt, fold, closeTag: callback.tag, proofs, opacity };
}
