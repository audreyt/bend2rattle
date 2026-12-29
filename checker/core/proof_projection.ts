// not Bend: b2r's own table generator. The emitted Bend laws check the
// suggested entries against the equations interpreted by meaning.bend.
import { subst, type Source } from "../book.ts";
import type { CrateModel } from "./effects_core.ts";
import { peelPa, quote, type Tree, unwindLhs } from "./spec_common.ts";

type Fn = CrateModel["fns"][number];
type Mirror = CrateModel["types"][number];
type Variant = Mirror["variants"][number];

function unary(f: Fn): boolean {
  const [p] = f.params;
  return f.argCodes.length === 1 && f.params.length === 1 && !f.frame && !f.fixed.size &&
    !!p && !p.proof && !p.erased;
}

// Read a single constructor-building equation once for both the name table
// and guard calls. Only the latter require a projection bridge.
function mirrorBody(model: CrateModel, f: Fn) {
  const eqs = model.defsByName.get(f.antt)?.eqs;
  if (eqs?.length !== 1 || !eqs[0]) return;
  const pats = unwindLhs(eqs[0].l);
  if (pats.length !== f.argCodes.length) return;
  const vars = new Map<string, string>();
  for (const [i, pat] of pats.entries()) {
    const p = peelPa(pat);
    if (p.k !== "Nm" || model.ctorByAnTT.has(p.s)) return;
    vars.set(p.s, `a${i}`);
  }
  function render(tree: Tree): string | undefined {
    let head = peelPa(tree);
    if (head.k === "Nu") return `${head.s}n`;
    if (head.k === "Nm" && vars.has(head.s)) return vars.get(head.s);
    const args: Tree[] = [];
    while (head.k === "Ap") {
      args.unshift(head.x);
      head = peelPa(head.f);
    }
    if (head.k !== "Nm") return;
    const ctor = model.ctorByAnTT.get(head.s);
    if (!ctor || ctor.args.length !== args.length) return;
    const fields = args.map(render);
    if (fields.includes(undefined)) return;
    return `${ctor.elCtor}{${fields.join(", ")}}`;
  }
  return render(eqs[0].r);
}

// A nested call goes through name, whereas a meaning theorem starts at
// run. Tie the two together *before* decoding, including the capture in
// the producer's result. The dispatcher specializes its universal theorem
// at the same closed witness used by the call table.
function link(fn: string, input: Mirror, proof: string): string {
  const args = `[Ok{${input.code}{}, x}]`;
  return `law projection_call_${fn}:
  for +x: ${input.elType}
  {run(d_${fn}(), ${quote(fn)}, ${args}) == name(${quote(fn)}, ${args}) : Val}
def projection_call_${fn}(x):
  ${proof}
`;
}

// fit consumes the last argument first; eval builds name's list in call
// order. Keep the two arguments independent at both dispatch boundaries.
function appliedLink(fn: string, input: Mirror): string {
  const first = `Ok{${input.code}{}, x}`;
  return `law projection_call_${fn}:
  for +x: ${input.elType}
  for +a: Nat
  for +b: Nat
  {run(d_${fn}(), ${quote(fn)}, [Ok{Num{}, b}, Ok{Num{}, a}, ${first}]) == name(${quote(fn)}, [${first}, Ok{Num{}, a}, Ok{Num{}, b}]) : Val}
def projection_call_${fn}(x, a, b):
  mean_${fn}(x, a, b)
`;
}

// Decode local function records in one direction only. There is no
// encoder for arbitrary affine functions.
export function proofProjections(model: CrateModel, source: Source, called: ReadonlySet<string>) {
  const records = new Map<string, Variant>();
  const boxes = new Map<string, Variant>();
  const closures = new Set<string>();
  const links = new Map<string, string>();
  const decoders: [string, string][] = [];
  function addDecoder(ti: Mirror, v: Variant, field: string) {
    decoders.push([field, `def dec_${ti.antt}(w: ${ti.elType}) -> ${ti.bend}:\n  match w:\n    case M_${v.antt}{f}: ${v.bend}{dec_${field}(f)}\n`]);
  }

  // Both projections are built from a Nat and consumed as a Nat.
  const num = model.typeByCode.get("Num");
  for (const ti of model.types) {
    if (ti.kind !== "std" || !ti.mirrored || ti.hasHandleCtor || ti.variants.length !== 1) continue;
    const [v] = ti.variants;
    const field = v?.liveFieldAnTTs[0];
    if (!num || !v || !field || v.allFields.length !== 1 || v.liveFieldAnTTs.length !== 1) continue;
    const cl = model.closures.get(field);
    const input = model.typeByAnTT.get(field);
    if (!input || !cl?.dispatchDefName || cl.isIO || cl.hasHandle || cl.stepAnTT || !cl.localCtors.length ||
        cl.localCtors.some(c => c.fieldAnTTs.some(t => t !== "ℕ")) ||
        cl.bend !== v.liveFieldBends[0] || cl.retBend !== "Nat" || cl.retAnTT !== "ℕ") continue;

    const makers = model.fns.filter(f => f.resultAnTT === ti.antt && called.has(f.antt));
    const users = model.fns.filter(f => f.argCodes.includes(ti.code));
    if (!makers.length || makers.some(f => !unary(f) || f.liveParamTypes[0] !== "Nat" || f.argCodes[0] !== "Num")) continue;

    // A single local tag stores the producer's argument unchanged. Select
    // the template by shape, then prove the raw payload before decoding it.
    // Do not mark the closure proof-only: both arguments must reach apply.
    const [tag] = cl.localCtors;
    if (tag && cl.localCtors.length === 1 && tag.fieldAnTTs.join() === "ℕ" &&
        cl.argAnTTs.join() === "ℕ,ℕ" && cl.argBends.join() === "Nat,Nat" &&
        !ti.encName && !model.usesBig && users.length && users.every(f =>
          !f.frame && !f.fixed.size && f.params.length === 3 && f.params.every(p => !p.proof && !p.erased) &&
          f.argCodes.join() === `${ti.code},Num,Num` && f.liveParamTypes.slice(1).join() === "Nat,Nat" &&
          f.resultBend === "Nat" && f.resultCode === "Num")) {
      const stored = (x: string) => `M_${v.antt}{M_${tag.tag}{${x}}}`;
      if (makers.some(f => mirrorBody(model, f) !== stored("a0"))) continue;
      records.set(ti.antt, v);
      addDecoder(ti, v, field);
      for (const { antt: fn } of makers) {
        links.set(fn, `law projection_capture_${fn}:
  for +x: Nat
  {run(d_${fn}(), ${quote(fn)}, [Ok{Num{}, x}]) == Ok{${ti.code}{}, ${stored("x")}} : Val}
def projection_capture_${fn}(x):
  {==}
${link(fn, num, `projection_capture_${fn}(x)`)}`);
      }
      for (const f of users) links.set(f.antt, appliedLink(f.antt, ti));
      links.set(cl.dispatchDefName, appliedLink(cl.dispatchDefName, input));
      continue;
    }

    if (cl.argAnTTs.length || cl.argBends.length !== 1 || !cl.argBends[0]?.startsWith("{")) continue;
    if (!users.length || users.some(f => !unary(f) || f.resultBend !== "Nat" || f.resultCode !== "Num")) continue;
    if (source.tryLaw(`law projection_refl:\n  ${cl.argBends[0]}\ndef projection_refl():\n  {==}\n`)) continue;

    records.set(ti.antt, v);
    closures.add(cl.antt);
    addDecoder(ti, v, field);
    for (const f of makers) links.set(f.antt, link(f.antt, num, "{==}"));
    for (const f of users) links.set(f.antt, link(f.antt, ti, `mean_${f.antt}(x)`));
    const dispatch = cl.dispatchDefName;
    links.set(dispatch, link(dispatch, input, `mean_${dispatch}(x, {==})`));
  }

  // Unlike a proof projection, a closed box can occupy any live argument.
  // Wait for the dispatcher decoder; a result alias alone needs no box input.
  function addFunctionBoxes(pure: ReadonlySet<string>) {
    const inputs = new Set(model.fns.flatMap(f => f.argCodes));
    for (const f of model.fns) {
      if (f.argCodes.length || !called.has(f.antt) || !inputs.has(f.resultCode) || boxes.has(f.resultAnTT)) continue;
      const ti = model.typeByAnTT.get(f.resultAnTT);
      if (ti?.kind !== "std" || !ti.mirrored || ti.encName || ti.hasHandleCtor || ti.variants.length !== 1) continue;
      const [v] = ti.variants;
      const field = v?.liveFieldAnTTs[0];
      if (!v || !field || v.allFields.length !== 1 || v.liveFieldAnTTs.length !== 1 || !pure.has(field)) continue;
      boxes.set(ti.antt, v);
      addDecoder(ti, v, field);
    }
  }

  const closedLinks: string[] = [];
  function mirrorCall(f: Fn, result: Mirror, pure: ReadonlySet<string>) {
    const body = mirrorBody(model, f);
    if (!body) return;
    const fields = result.variants.length === 1 ? result.variants[0]?.liveFieldAnTTs : undefined;
    const closed = !f.argCodes.length && fields?.length === 1 && fields[0] && pure.has(fields[0]);
    if (closed) {
      const key = quote(f.antt);
      const law = boxes.has(result.antt) ? `table_${f.antt}` : `mirror_call_${f.antt}`;
      closedLinks.push(`law ${law}:
  {name(${key}, []) == run(d_${f.antt}(), ${key}, []) : Val}
def ${law}():
  {==}
`);
    }
    const template = closed || records.has(f.resultAnTT)
      ? subst(body, new Map(f.argCodes.map((_, i) => [`a${i}`, `$${i}`])))
      : undefined;
    return { body, template };
  }
  return { records, boxes, closures, links, addFunctionBoxes, decoders, mirrorCall, closedLinks };
}
