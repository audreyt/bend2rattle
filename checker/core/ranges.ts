// Tells ranges.bend which numbers and words the crate table decodes. Bend runs
// the check, and compares the kind of each number with the original module.
import { emitTrieHelper, quote } from "./spec_common.ts";

export interface Range { name: string; args: string[]; fields?: string[]; ret: string }

export const FREE = "Free{}";
export const LOW = "Low{}";
export const WHOLE = "Whole{}";
export const wide = (base: string, n = 0) => `Wide{Wd{${quote(base)}, ${n}n}}`;
export const ofType = (bend: string) => ({ Nat: WHOLE, U32: LOW, Char: "Code{}" })[bend] ?? FREE;

export interface Binder { name: string; type: string; erased: boolean; proof: boolean }
/** A def with the types of the table. Bend takes it only if the original has the same ones. */
export function typed(name: string, side: "rg_needs" | "rg_fields", binders: readonly Binder[], result: string, body: string): string {
  let live = 0;
  const of = (b: Binder) => (b.erased || b.proof ? b.type : `rg_type(rg_at(${side}(${quote(name)}), ${live++}n), ${b.type})`);
  const params = binders.map((b) => `${b.erased ? "-" : ""}${b.name}: ${of(b)}`).join(", ");
  return `def typed_${name}(${params}) -> ${side === "rg_needs" ? `rg_type(rg_gives(${quote(name)}), ${result})` : result}:\n  ${body}\n`;
}

/** A width of the source, over the inputs that `inputs` names. An unknown width fits nowhere. */
export function widthOf(source: string, inputs: ReadonlyMap<string, string>): string {
  const read = (text: string): [string, number] => {
    let t = text.trim();
    while (/^\([^()]*\)$/.test(t)) t = t.slice(1, -1).trim();
    const known = inputs.get(t);
    if (known !== undefined) return [known, 0];
    if (/^\d+n$/.test(t)) return ["", Number(t.slice(0, -1))];
    const sum = /^(\d+n)\+(.+)$/.exec(t) ?? /^Nat\.add\((.+), (\d+n)\)$/.exec(t);
    if (!sum) return ["?", 0];
    const [a, b] = [read(sum[1]!), read(sum[2]!)];
    return a[0] && b[0] ? ["?", 0] : [a[0] || b[0], a[1] + b[1]];
  };
  return wide(...read(source));
}

const builtin: Range[] = [
  { name: "true", args: [], ret: FREE }, { name: "false", args: [], ret: FREE }, { name: "zero", args: [], ret: LOW },
  { name: "suc", args: [WHOLE], fields: [WHOLE], ret: WHOLE },
];

export function rangeProofs(source: string, ranges: readonly Range[], checked?: Iterable<string>, scope = "spec()"): string[] {
  const out: string[] = [];
  const [types, rest] = source.split("# --- Widths");
  const [rules, f32] = rest!.split("# --- F32 ---");
  out.push(types!, "def lazy_rgs(b: Bool, t: Unit -> Maybe<&2, Rgs>, f: Unit -> Maybe<&2, Rgs>) -> Maybe<&2, Rgs>:\n  match b:\n    case True{}: t(Unit{})\n    case False{}: f(Unit{})\n");
  emitTrieHelper(out, "rg_of", "Maybe<&2, Rgs>", "lazy_rgs", "", "", "None{}", [...builtin, ...ranges].map((r): [string, string] =>
    [r.name, `Some{Rgs{[${r.args.join(", ")}], [${(r.fields ?? []).join(", ")}], ${r.ret}}}`]));
  out.push(`# --- Widths${rules}`);
  if (checked) {
    out.push(`# --- F32 ---${f32}`);
    // Termination helpers are inline in spec(), not named d_* definitions.
    const rows = [...checked].map((name) => {
      const eqs = name.endsWith("-calls") ? `def_eqs(spec(), ${quote(name)})` : `d_${name}()`;
      return `Rd{${quote(name)}, ${eqs}}`;
    });
    out.push(`def file_ranges_ok() -> {ranges_f32_ok(${scope}, [${rows.join(", ")}]) == True{} : Bool}:\n  {==}\n`);
  } else {
    out.push(`def file_ranges_ok() -> {ranges_ok(${scope}) == True{} : Bool}:\n  {==}\n`);
  }
  return out;
}
