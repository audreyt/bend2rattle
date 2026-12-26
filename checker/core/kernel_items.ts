// Reads src/kernel.rt and src/laws.rt into the items of contracts.bend and laws_core.bend. Bend
// prints them back and compares the text.
import { FallbackReason, quote } from "./spec_common.ts";

const list = (xs: string[]) => `[${xs.join(", ")}]`;
const strs = (xs: string[]) => list(xs.map(quote));
const row = (name: string, params: string[], types: string[], tag: string) => `Member{${quote(name)}, ${strs(params)}, ${strs(types)}, ${quote(tag)}}`;
/** The parts of a list of types. A comma inside a type does not count. */
function split(s: string): string[] {
  const out: string[] = [];
  let depth = 0;
  let now = "";
  for (const c of s) {
    if ("<([".includes(c)) depth++;
    if (">)]".includes(c)) depth--;
    if (c === "," && !depth) { out.push(now.trim()); now = ""; } else now += c;
  }
  if (now.trim()) out.push(now.trim());
  return out;
}

/** A law whose name is at line `at`, after its notes and `#[total]`. */
function readLaw(ls: string[], at: number, attrs: string[]): { item: string; next: number } | undefined {
  const name = /^pub fn (\w+)\(\)$/.exec(ls[at]!)?.[1];
  if (!name || attrs.at(-1) !== "#[total]") return;
  const end = ls.indexOf("{}", at);
  if (end < 0) return;
  const claim = /^ {4}ensures (?:(\w+) )?\{([^{}]*)\}$/.exec(ls.slice(at + 1, end).join("\n"));
  if (!claim || (end + 1 < ls.length && ls[end + 1] !== "")) return;
  return { item: `KLaw{${strs(attrs.slice(0, -1))}, ${quote(name)}, ${claim[1] ? `Some{${quote(claim[1])}}` : "None{}"}, ${strs(claim[2]!.split("\n"))}}`, next: end + 2 };
}

interface Part { items: string[]; lines: string[] }
/** The items in parts of about 8,000 characters, because Bend compares each part at once. */
function read(text: string): Part[] {
  const ls = text.replace(/\n$/, "").split("\n");
  const parts: Part[] = [];
  let out: string[] = [];
  let from = 0;
  const cut = (at: number) => { if (out.length) parts.push({ items: out, lines: ls.slice(from, at) }); out = []; from = at; };
  let i = 0;
  const bad = (why: string): never => { throw new FallbackReason(`src/kernel.rt has ${why} at line ${i + 1}`); };
  const until = () => { const b: string[] = []; while (ls[i] !== "}") b.push(ls[i++] ?? bad("an item without an end")); i++; if (i < ls.length && ls[i++] !== "") bad("no empty line"); return b; };
  while (i < ls.length) {
    if (ls.slice(from, i).join("\n").length > 8_000) cut(i);
    const l = ls[i]!;
    if (l === "" || /^use core::/.test(l)) { out.push(`KLine{${quote(l)}}`); i++; continue; }
    const ghost = /^ghost \{ use (\S+) as (\w+) \};$/.exec(l);
    if (ghost) { out.push(`KGhost{${quote(ghost[1]!)}, ${quote(ghost[2]!)}}`); i++; continue; }
    const clone = /^impl Clone for (\w+) \{$/.exec(l);
    if (clone) { i++; out.push(`KClone{${quote(clone[1]!)}, ${strs(until())}}`); continue; }
    const start = i;
    while (/^(\/\/ |#\[)/.test(ls[i]!)) i++;
    const attrs = ls.slice(start, i);
    const type = /^pub (enum|struct) (\w+) \{$/.exec(ls[i]!);
    if (type) {
      i++;
      const members = until();
      const name = type[2]!;
      if (ls[i++] !== `impl Model for ${name} {` || ls[i++] !== `    ghost Value = { specs.${name} };`) bad("a type without a model");
      const models = until();
      const any = models.at(-1) === `    ghost any = { specs.b2r_any_${name} };`;
      if (any) models.pop();
      const never = members.some((m) => m.endsWith(": Infallible,"));
      const read = models.map((m) => /^    ghost (\w+) = \{ (?:λ ([\w ]+)\. )?specs\.(\w+)((?: \w+)*) \};$/.exec(m) ?? bad(`a model that the core does not know`));
      const types = type[1] === "enum" ? members.map((m) => split(/\((.*)\),$/.exec(m)?.[1] ?? "")) : [members.map((m) => /: (.*),$/.exec(m)![1]!)];
      const rows = read.map((m, k) => row(m[1]!, m[2]?.split(" ") ?? [], types[k] ?? bad("a model of another type"), m[3]!));
      out.push(`KType{${strs(attrs)}, ${type[1] === "enum" ? "Enum" : never ? "Never" : "Struct"}{}, ${quote(name)}, ${list(rows)}, ${any ? "True" : "False"}{}}`);
      continue;
    }
    const law = readLaw(ls, i, attrs);
    if (law) { out.push(law.item); i = law.next; continue; }
    const fn = /^(pub )?fn (\w+)\((.*)\) -> (.*)$/.exec(ls[i]!);
    if (!fn || attrs.pop() !== "#[total]") bad("an item that the core does not know");
    i++;
    const guard = /^    requires fits \{ specs\.(\w+).* ≡ true \}$/.exec(ls[i]!);
    if (guard) i++;
    const target = /^    ensures def_eq \{ result ≡ specs\.(\w+).* \}$/.exec(ls[i++]!) ?? bad("a contract that the core does not know");
    if (ls[i++] !== "{") bad("a function without a body");
    const params = split(fn![3]!).map((p) => { const at = p.indexOf(": "); return row(p.slice(0, at), [], [p.slice(at + 2)], ""); });
    out.push(`KFn{${fn![1] ? "True" : "False"}{}, ${strs(attrs)}, ${quote(fn![2]!)}, ${list(params)}, ${quote(fn![4]!)}, ${guard ? `Some{${quote(guard[1]!)}}` : "None{}"}, ${quote(target[1]!)}, ${strs(until())}}`);
  }
  cut(ls.length);
  parts.at(-1)?.lines.push("");
  return parts;
}

/** The parts of src/laws.rt, for laws_core.bend. */
function readLaws(text: string): Part[] {
  const ls = text.replace(/\n$/, "").split("\n");
  const parts: Part[] = [];
  let [out, from, i]: [string[], number, number] = [[], 0, 0];
  while (i < ls.length) {
    const start = i;
    while (/^(?:\/\/|#\[)/.test(ls[i] ?? "")) i++;
    const law = i < ls.length ? readLaw(ls, i, ls.slice(start, i)) : undefined;
    const use = /^ghost \{ use (\S+) as (\w+) \};$/.exec(ls[start]!);
    const specs = ls[start] === "ghost {" ? /^ {4}from Rattle\.(\w+)\.specs use$/.exec(ls[start + 1] ?? "") : null;
    if (law) { out.push(`Has{${law.item}}`); i = law.next; }
    else if (use) { out.push(`Uses{ImpUse{${quote(use[1]!)}, ${quote(use[2]!)}}}`); i = start + 1; }
    else if (specs) {
      const end = ls.indexOf("};", start);
      if (end < 0) throw new FallbackReason(`unterminated specs import in src/laws.rt at line ${start + 1}`);
      out.push(`Specs{${quote(specs[1]!)}, ${list(ls.slice(start + 2, end).map((l) => strs(l.trim().replace(/,$/, "").split(", "))))}}`);
      i = end + 2;
    } else if (ls[start] === "" || i > start) {
      i = Math.max(i, start + 1);
      out.push(...ls.slice(start, i).map((l) => `Note{${quote(l)}}`));
    } else throw new FallbackReason(`src/laws.rt has a line that the core does not know at line ${start + 1}`);
    if (ls.slice(from, i).join("\n").length > 8_000 || i >= ls.length) { parts.push({ items: out, lines: ls.slice(from, i) }); [out, from] = [[], i]; }
  }
  parts.at(-1)?.lines.push("");
  return parts;
}

function fileProofs(name: string, type: string, show: string, parts: Part[]): string[] {
  return [
    ...parts.flatMap(({ items, lines }, i) => [
      `def ${name}_${i}() -> List<&2, ${type}>:\n  [\n    ${items.join(",\n    ")}\n  ]\n`,
      `def ${name}_text_${i}() -> {${show}(${name}_${i}()) == ${strs(lines)} : List<&2, String>}:\n  {==}\n`,
    ]),
    `def ${name}() -> List<&2, ${type}>:\n  ${parts.reduceRight((rest, _, i) => (rest ? `List.append(&2, ${type}, ${name}_${i}(), ${rest})` : `${name}_${i}()`), "") || "[]"}\n`,
  ];
}

/** `laws` are those that the core or the reader compares with LAWS.bend. */
export const lawsProofs = (text: string, crate: string, laws: ReadonlySet<string>): string[] => [
  ...fileProofs("laws_rt", "Part", "show_parts", readLaws(text)),
  `def laws_rt_closed() -> {parts_ok(laws_rt(), ${quote(crate)}) == True{} : Bool}:\n  {==}\n`,
  `def laws_rt_names() -> {rust_names(laws_in(laws_rt())) == ${strs([...text.matchAll(/^pub fn (\w+)\(\)$/gm)].map((m) => m[1]!).filter((f) => laws.has(f)))} : List<&2, String>}:\n  {==}\n`,
];
/** For the laws alone: no item of src/kernel.rt hides another one. */
export const kernelLawsProofs = (text: string): string[] => [
  ...fileProofs("kernel", "KItem", "show_kernel", read(text)),
  "def kernel_closed() -> {items_closed(kernel()) == True{} : Bool}:\n  {==}\n",
];

/** `functions` are those that the proof file has a theorem for. */
export const kernelProofs = (source: string, text: string, functions: ReadonlySet<string>): string[] => [
  source,
  ...fileProofs("kernel", "KItem", "show_kernel", read(text)),
  "def kernel_fits() -> {kernel_ok(kernel(), spec()) == True{} : Bool}:\n  {==}\n",
  `def kernel_functions() -> {functions(kernel()) == ${strs([...text.matchAll(/^ {4}ensures def_eq \{ result ≡ specs\.(\w+)/gm)].map((m) => m[1]!).filter((f) => functions.has(f)))} : List<&2, String>}:\n  {==}\n`,
];

/** The imports and `pub data` declarations of specs/Lib.antt, for laws_core.bend. */
function readSpecParts(text: string): Part[] {
  const ls = text.replace(/\n$/, "").split("\n");
  const parts: Part[] = [];
  let [out, from, i]: [string[], number, number] = [[], 0, 0];
  const renderData = (indent: string): string => {
    const m = new RegExp(`^${indent}pub data (\\S+) : Type 0 where$`).exec(ls[i] ?? "");
    if (!m) throw new FallbackReason(`specs/Lib.antt has a bad data header at line ${i + 1}`);
    i++;
    const ctors: string[] = [];
    const cRe = new RegExp(`^${indent}  (\\S+) : (.+)$`);
    while (i < ls.length) {
      const cm = cRe.exec(ls[i]!);
      if (!cm) break;
      const sig = cm[2]!.split(" → ");
      ctors.push(`CtorDecl{${quote(cm[1]!)}, ${strs(sig.slice(0, -1))}, ${quote(sig.at(-1)!)}}`);
      i++;
    }
    return `DataDecl{${quote(m[1]!)}, ${list(ctors)}}`;
  };
  while (i < ls.length) {
    const l = ls[i]!;
    const impFrom = /^from (\S+) use (.+)$/.exec(l);
    const impUse = /^use (\S+) as (\S+)$/.exec(l);
    if (impFrom) {
      out.push(`SImp{ImpFrom{${quote(impFrom[1]!)}, ${strs(impFrom[2]!.split(", ").map((s) => s.trim()))}}}`);
      i++;
    } else if (impUse) {
      out.push(`SImp{ImpUse{${quote(impUse[1]!)}, ${quote(impUse[2]!)}}}`);
      i++;
    } else if (l.startsWith("pub data ")) {
      out.push(`SData{${renderData("")}}`);
    } else if (l === "mutual" && (ls[i + 1] ?? "").startsWith("  pub data ")) {
      i++;
      const ds: string[] = [];
      while (i < ls.length && ls[i]!.startsWith("  pub data ")) {
        ds.push(renderData("  "));
        if (ls[i] === "" && (ls[i + 1] ?? "").startsWith("  pub data ")) i++;
      }
      out.push(`SMut{${list(ds)}}`);
    } else {
      out.push(`SOther{${quote(l)}}`);
      i++;
    }
    if (ls.slice(from, i).join("\n").length > 8_000 || i >= ls.length) {
      parts.push({ items: out, lines: ls.slice(from, i) });
      [out, from] = [[], i];
    }
  }
  return parts;
}

export const specPartsProofs = (text: string): string[] => [
  ...fileProofs("spec_parts", "SpecPart", "show_spec_parts", readSpecParts(text)),
  "def spec_datas() -> List<&2, DataDecl>:\n  spec_part_datas(spec_parts())\n",
  "def spec_parts_closed() -> {spec_parts_ok(spec_parts()) == True{} : Bool}:\n  {==}\n",
];
