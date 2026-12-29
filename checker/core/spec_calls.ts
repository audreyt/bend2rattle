// not Bend: b2r's spec proof emitter selects obligations; Bend compares both equation lists from spec().
import { peelPa, quote, unwindLhs, type DefAst, type Tree } from "./spec_common.ts";

export function countProof(name: string): string {
  const f = quote(name);
  const calls = quote(`${name}-calls`);
  return `law count_${name}:
  {find_def_go(file_defs(spec()), ${calls}) ==
    Some{DefDecl{KAbbrev{}, ${calls}, ["ℕ", "ℕ", "ℕ"], pred_counts(${f}, def_eqs(spec(), ${f}))}} : Maybe<&2, DefDecl>}
def count_${name}():
  {==}
`;
}

function named(t: Tree, name: string): boolean {
  const term = peelPa(t);
  return term.k === "Nm" && term.s === name;
}

export function mixedNat(d: DefAst): boolean {
  const rows = d.eqs.map(({ l }) => unwindLhs(l).map(peelPa));
  return rows.some(([m]) => m?.k === "Ap" && named(m.f, "suc") && named(m.x, "zero")) &&
    rows.some(([, n]) => n && (n.k === "Ap" || named(n, "zero") || named(n, "suc")));
}

// Stay on the old fallback for other mixed matches, dead lets and nested calls.
function pattern(t: Tree, depth = 0): string {
  const p = peelPa(t);
  if (p.k === "Nm") return p.s === "zero" ? "zero" : "var";
  return depth < 2 && p.k === "Ap" && named(p.f, "suc") ? `suc(${pattern(p.x, depth + 1)})` : "?";
}

export function predecessor(d: DefAst): boolean {
  const rows = d.eqs.map(({ l }) => unwindLhs(l).map(t => pattern(t)).join(" "));
  if (rows[0] !== "zero var") return false;
  const prefix = rows.length === 3 && rows[1] === "suc(var) zero" && rows[2] === "suc(var) suc(var)";
  const rebuilt = rows.length === 4 && rows[1] === "suc(zero) zero" &&
    rows[2] === "suc(zero) suc(var)" && rows[3] === "suc(suc(var)) var";
  if (!prefix && !rebuilt) return false;
  return d.eqs.every(({ r }, i) => {
    const body = peelPa(r);
    if (i === 0) return body.k === "Nm";
    if ((body.k === "Le") !== (prefix && i === 2)) return false;
    const call = peelPa(body.k === "Le" ? body.t : body);
    if (call.k !== "Ap" || call.f.k !== "Ap" || !named(call.f.f, d.name)) return false;
    if (body.k === "Le" && (pattern(call.f.x) !== "suc(var)" || pattern(call.x) !== "var")) return false;
    return [call.f.x, call.x].every(t => peelPa(t).k === "Nu" ||
      ["zero", "var", "suc(zero)", "suc(var)"].includes(pattern(t)));
  });
}
