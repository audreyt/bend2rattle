// not Bend: b2r's typed constructor table generator for the Bend interpreter.
import { quote } from "./spec_common.ts";

interface Constructor {
  readonly bname: string;
  readonly spelling?: string;
  readonly args: readonly string[];
  readonly ret: string;
  readonly kind: "plain" | "scon" | "proof_record";
}

export function listPat(codes: readonly string[]): string {
  return codes.reduceRight((rest, code, i) => `Con{Val{${code}{}, a${i}}, ${rest}}`, "Nil{}");
}

export const fieldsS = (n: number) => Array.from({ length: n }, (_, i) => `a${i}`).join(", ");
export const typeList = (codes: readonly string[]) => `[${codes.map((code) => `${code}{}`).join(", ")}]`;

// A constructor spelling alone does not identify an instance. Read it at
// the expected result type, then check the actual argument tags and arity.
// In particular, two empty lists in the same expression need not agree.
export function bendConstructors(constructors: Iterable<Constructor>, kernelPrefix: string): string {
  const fields: string[] = [];
  const values: string[] = [];
  for (const c of constructors) {
    if (c.kind === "proof_record") continue;
    const name = c.spelling ?? c.bname.replace(/^L\./, "").replace(/^K\./, kernelPrefix);
    const pat = `${c.ret}{} ${quote(name)}`;
    if (c.args.length) fields.push(`    case ${pat}: ${typeList(c.args)}`);
    values.push(`    case ${pat} ${listPat(c.args)}: Val{${c.ret}{}, ${c.bname}{${fieldsS(c.args.length)}}}`);
  }
  // Keep the lookup outside the bend_<law> namespace (e.g. law fields).
  return `def ctor_field_types(ty: Ty, s: String) -> List<&2, Ty>:
  match ty s:
${fields.join("\n")}
    case _ _: Nil{}

def bend_ctr(-ops: Ops, ty: Ty, s: String, xs: List<&2, Val<Ty, El(ops)>>) -> Val<Ty, El(ops)>:
  match ty s xs:
${values.join("\n")}
    case _ _ _: bad(ops)
`;
}
