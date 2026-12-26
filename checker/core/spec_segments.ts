// A segment is a closed set of definitions, NOT a new input file. Its table
// has no call entries for the remainder. Bend checks the cut on the same tree
// it prints, before the caller can attribute any of the meanings to the core.
import type { Book } from "../book.ts";
import type { Catalog, Problem } from "../catalog.ts";
import { reject } from "../source.ts";
import { TAKEN_APART } from "./f32.ts";
import { expensiveLiterals } from "./spec_literals.ts";
import {
  bendList, collectDefs, collectTreeNames, emitTrieHelper, MAX_CORE_SPEC_BYTES,
  quote, type SpecFileAst,
} from "./spec_common.ts";

export interface Segment {
  readonly file: SpecFileAst;
  readonly omitted: ReadonlySet<string>;
  readonly reason: string;
}

// Budget even the scaffolding (imports, steps, types, helpers) in full.
// Only subtract disjoint equation bytes actually taken out of the evaluator.
// Don't split one declaration, a mutual group or a chain of pooled literals.
export function segment(sf: SpecFileAst, catalog: Catalog, bytes: number): Segment | undefined {
  const large = bytes > MAX_CORE_SPEC_BYTES;
  const bits = [...catalog.models].filter(([, model]) => model === "bits").map(([name]) => name);
  if (bytes > 2 * MAX_CORE_SPEC_BYTES) return;
  const defs = collectDefs(sf);
  if (large && defs.some(d => d.name.startsWith("lit_"))) return;
  const expensive = expensiveLiterals(catalog, defs);
  if (!large && !bits.length && !expensive.length) return { file: sf, omitted: new Set(), reason: "" };
  const reason = bits.length ? TAKEN_APART : expensive.length ? "large Nat proof budget" : "the specification is too large for the core";
  return closedSegment(sf, catalog, { roots: [...bits, ...expensive], reason, bytes });
}

interface Cut {
  readonly roots: Iterable<string>;
  readonly reason: string;
  // Only the spec core can request further byte-driven cuts. The effects
  // core enforces the byte limit on the complete file before building a model.
  readonly bytes?: number;
}

// The caller decides which budget failed. The same dependency and guard
// closure, checked again by segmentProofs, applies to either evaluator.
export function closedSegment(sf: SpecFileAst, catalog: Catalog, cut: Cut): Segment | undefined {
  const users = new Map<string, Set<string>>();
  const edge = (from: string, to: string) => {
    let names = users.get(from);
    if (!names) users.set(from, names = new Set());
    names.add(to);
  };
  const weights = new Map<string, number>();
  for (const d of collectDefs(sf)) {
    const deps = new Set<string>();
    let size = 0;
    for (const e of d.eqs) {
      collectTreeNames(e.r, deps);
      size += Buffer.byteLength(e.rawL) + Buffer.byteLength(e.rawR) + 3;
    }
    weights.set(d.name, size);
    for (const callee of deps) edge(callee, d.name);
    const owner = /^(.+?)_fits(?:_here)*$/.exec(d.name)?.[1];
    if (owner && catalog.specs.guards.has(d.name)) {
      edge(owner, d.name);
      edge(d.name, owner);
    }
  }
  const omitted = new Set<string>();
  let remaining = cut.bytes ?? 0;
  const omit = (name: string) => {
    const queue = new Set([name]);
    for (const n of queue) {
      if (omitted.has(n)) continue;
      omitted.add(n);
      remaining -= weights.get(n) ?? 0;
      for (const user of users.get(n) ?? []) queue.add(user);
    }
  };
  for (const name of cut.roots) omit(name);
  // Prefer removing a single large payload over many unrelated small ones.
  if (remaining > MAX_CORE_SPEC_BYTES) {
    for (const [name] of [...weights].sort((a, b) => b[1] - a[1])) {
      if (remaining <= MAX_CORE_SPEC_BYTES) break;
      if (catalog.functions.has(name) || catalog.specs.guards.has(name)) omit(name);
    }
  }
  const functions = [...catalog.functions.keys()];
  if (remaining > MAX_CORE_SPEC_BYTES || !functions.some(n => !omitted.has(n)) || !functions.some(n => omitted.has(n))) return;
  const file = { imports: sf.imports, items: sf.items.filter(it => it.k !== "IDef" || !omitted.has(it.d.name)) };
  if (collectDefs(file).some(d => omitted.has(d.name))) return;
  return { file, omitted, reason: cut.reason };
}

// Account for every mapped function against the checked book, not just the
// planned table. A partial proof must never look like a full-core result.
export function verifiedSegment(part: Segment, catalog: Catalog,
  proof: { readonly book: Book; readonly names: readonly string[] }) {
  const proved = new Set(proof.names);
  for (const name of proved) {
    if (part.omitted.has(name)) reject(`unexpected component theorem for ${name}`);
    for (const theorem of ["sig_match", "def_eqs", "mean"]) {
      const key = `${theorem}_${name}`;
      const d = proof.book.tlds[key];
      if (d?.$ !== "Def" || !d.v) reject(`missing component theorem ${key}`);
    }
  }
  const fallback: Problem[] = [];
  const component: string[] = [];
  for (const name of catalog.functions.keys()) {
    if (part.omitted.has(name)) fallback.push({ name, reason: part.reason });
    else if (proved.has(name)) component.push(name);
    else reject(`missing component proof for ${name}`);
  }
  if (!fallback.length || !component.length) reject("incomplete component partition");
  return { component, fallback };
}

// The very same Boolean function selects the declarations and forbids
// outgoing edges, including references hidden under let/elim. A wrong trie
// cannot change the set: Bend also compares the complete ordered inventory.
export function segmentProofs(part: Segment): string[] {
  if (!part.omitted.size) return [];
  const out: string[] = [];
  emitTrieHelper(out, "seg_skip", "Bool", "lazy_bool", "", "", "False{}",
    [...part.omitted].map(n => [n, "True{}"]));
  const names = bendList(collectDefs(part.file).map(d => quote(d.name)));
  out.push(`def seg_keep(s: String) -> Bool:
  Bool.not(seg_skip(s))
def seg_def(d: DefDecl) -> Bool:
  DefDecl{_, s, _, _} = d
  seg_keep(s)
def seg_file(sf: SpecFile) -> SpecFile:
  SpecFile{imps, +its} = sf
  SpecFile{imps, [IMutData{items_datas(its)}, IMutDef{List.filter(~DefDecl, ~seg_def, items_defs(its))}]}
def segment() -> SpecFile:
  seg_file(spec())
def seg_term(t: T) -> Bool:
  match t:
    case Nm{s}: seg_keep(s)
    case Nu{_}: True{}
    case Pa{u}: seg_term(u)
    case Ap{f, x}: Bool.and(seg_term(f), seg_term(x))
    case ApNl{f, x}: Bool.and(seg_term(f), seg_term(x))
    case Op{_, x, y}: Bool.and(seg_term(x), seg_term(y))
    case Le{_, _, x, u}: Bool.and(seg_term(x), seg_term(u))
    case El{x, arms}: Bool.and(seg_term(x), seg_term(arms))
    case Ar{_, _, u, r}: Bool.and(seg_term(u), seg_term(r))
    case No{}: True{}
def seg_eq(e: Eq) -> Bool:
  Eq{_, r} = e
  seg_term(r)
def seg_closed(d: DefDecl) -> Bool:
  DefDecl{_, _, _, es} = d
  List.all(&2, Eq, seg_eq, es)
def segment_inventory() -> {all_def_names(file_defs(segment())) == ${names} : List<&2, String>}:
  {==}
def segment_closed() -> {List.all(&2, DefDecl, seg_closed, file_defs(segment())) == True{} : Bool}:
  {==}
`);
  return out;
}

export function segmentCoverage(part: Segment, text: string, checked: readonly string[]): string[] {
  if (!part.omitted.size) return [];
  const names = new Set(collectDefs(part.file).map(d => d.name));
  const selected = [...text.matchAll(/^ {4}ensures def_eq \{ result ≡ specs\.(\w+)/gm)]
    .map(m => m[1]).filter((n): n is string => n !== undefined && names.has(n));
  const complete = new Set(checked);
  for (const n of selected) if (!complete.has(n)) reject(`missing component proof for ${n}`);
  return [`def segment_pair(+s: String) -> Bool:
  Bool.pick(Bool, seg_keep(s), seg_keep(owner(s)), seg_skip(owner(s)))
def segment_guards() -> {List.all(&2, String, s => segment_pair(s), guards_of(file_defs(spec()), all_def_names(file_defs(spec())), functions(kernel()))) == True{} : Bool}:
  {==}
def segment_functions() -> {List.filter(~String, ~seg_keep, functions(kernel())) == ${bendList(selected.map(quote))} : List<&2, String>}:
  {==}
`];
}
