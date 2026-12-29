// not Bend: b2r's independent check of theorem headers in the loaded Bend book.
import type { Book, Source } from "./book.ts";
import type { Expr, Statement } from "./antt.ts";
import { reject } from "./source.ts";

const LIB = /^(?:#!\[targets\("x86_64-linux"\)\]\n\n)?pub mod kernel;\n(pub mod laws;\n)?$/;
const BUILD = /^(?:load\("\/\/bazel:rules\.bzl", "rattle_library"\)\n\n)?rattle_library\(\n {4}name = "([a-z][a-z0-9_]*)",\n(?: {4}deps = \["\/\/library\/std"\],\n)?\)\n$/;

/** Rattle reads src/kernel.rt and src/laws.rt only if src/lib.rt says so. */
export function crateName(manifest: string, read: (path: string) => string): string {
  const { crate_name: name, laws = [] }: { crate_name?: unknown; laws?: { placement: string }[] } = JSON.parse(manifest);
  const lib = LIB.exec(read("src/lib.rt"));
  if (!lib || (!lib[1] && laws.some((l) => l.placement === "laws_module"))) reject("src/lib.rt does not have the modules of this crate");
  if (typeof name !== "string" || BUILD.exec(read("BUILD.bazel"))?.[1] !== name) reject("the manifest and BUILD.bazel name different crates");
  return name;
}

/** Where the laws that Rattle proves and those of LAWS.bend are not the same ones. */
export function otherLaws(
  names: ReadonlySet<string>,
  source: Source,
  skipped?: ReadonlySet<string>,
): { name: string; reason: string }[] {
  const isLaw = (key: string) => { const d = source.book.tlds[key]; return d?.$ === "Def" && d.l; };
  return [
    ...Object.keys(source.book.tlds)
      .filter((key) => key.startsWith("L:") && isLaw(key) && !names.has(key.slice(2)) && !skipped?.has(key.slice(2)))
      .map((key) => ({ name: key.slice(2), reason: "Rattle does not prove it" })),
    ...[...names].filter((name) => !isLaw(`L:${name}`)).map((name) => ({ name, reason: "LAWS.bend does not have it" })),
  ];
}

const STANDARD_DATA_ADTS = new Set([
  "Nat", "U32", "F32", "Char", "Bool", "String", "Empty", "Unit", "Cmp",
  "List", "Maybe", "Array", "Word", "Word.Nil", "Word.Con", "Sigma", "Either",
]);

/**
 * Independently verify from Bend's own book that a law in LAWS.bend actually uses
 * a custom proposition (recursive/inductive Type-valued family or raw custom ADT
 * proposition) rather than a standard Rattle proposition that must not be skipped.
 */
export function isCustomPropLaw(source: Source, name: string, translatedAdtKeys?: ReadonlySet<string>): boolean {
  const decl = source.book.tlds[`L:${name}`];
  if (decl?.$ !== "Def" || !decl.l) return false;

  const isCustomBinder = (raw: unknown, depth: number): boolean => {
    const t = source.bend.term_wnf(source.book, raw);
    if (!t || typeof t !== "object" || !("$" in t)) return false;
    if (t.$ === "Eql") return false;
    if (t.$ === "App" || t.$ === "Mat") return true;
    if (t.$ === "All" && "A" in t && "B" in t && typeof t.B === "function") {
      const b = source.bend.term_wnf(source.book, t.B({ $: "Var", k: "k" in t ? t.k : "_", i: depth }));
      if (b && typeof b === "object" && "$" in b && b.$ === "ADT" && "k" in b && b.k === "Empty") {
        return isCustomProp(t.A, depth);
      }
      return false;
    }
    if (t.$ === "ADT" && "k" in t && typeof t.k === "string") {
      if (t.k === "Either" && "x" in t && Array.isArray(t.x)) {
        return t.x.slice(-2).some((arm) => isCustomProp(arm, depth));
      }
      if (t.k === "Sigma" && "x" in t && Array.isArray(t.x)) {
        const [left, right] = t.x.slice(-2);
        if (left && isCustomBinder(left, depth)) return true;
        if (right) {
          const rw = source.bend.term_wnf(source.book, right);
          if (rw && typeof rw === "object" && "$" in rw && rw.$ === "Lam" && "f" in rw && typeof rw.f === "function") {
            return isCustomBinder(rw.f({ $: "Var", k: "k" in rw ? rw.k : "_", i: depth }), depth + 1);
          }
        }
        return false;
      }
      if (STANDARD_DATA_ADTS.has(t.k) || translatedAdtKeys?.has(t.k)) return false;
      const adt = source.book.tlds[t.k];
      if (adt?.$ === "ADT") return true;
    }
    return false;
  };

  const isCustomProp = (raw: unknown, depth: number): boolean => {
    const t = source.bend.term_wnf(source.book, raw);
    if (!t || typeof t !== "object" || !("$" in t)) return false;
    if (t.$ === "Eql") return false;
    if (t.$ === "All" && "A" in t && "B" in t && typeof t.B === "function") {
      if (isCustomBinder(t.A, depth)) return true;
      return isCustomProp(t.B({ $: "Var", k: "k" in t ? t.k : "_", i: depth }), depth + 1);
    }
    if (t.$ === "ADT" && "k" in t && typeof t.k === "string") {
      if (t.k === "Unit" || t.k === "Empty") return false;
      if (t.k === "Either" && "x" in t && Array.isArray(t.x)) {
        return t.x.slice(-2).some((arm) => isCustomProp(arm, depth));
      }
      if (t.k === "Sigma" && "x" in t && Array.isArray(t.x)) {
        const [left, right] = t.x.slice(-2);
        if (left && isCustomBinder(left, depth)) return true;
        if (right) {
          const rw = source.bend.term_wnf(source.book, right);
          if (rw && typeof rw === "object" && "$" in rw && rw.$ === "Lam" && "f" in rw && typeof rw.f === "function") {
            return isCustomProp(rw.f({ $: "Var", k: "k" in rw ? rw.k : "_", i: depth }), depth + 1);
          }
        }
        return false;
      }
      return true;
    }
    return true;
  };

  return isCustomProp(decl.T, 0);
}

/** Inspect both statements, even when the caller has a proof for the law. */
export function usesFloatBits(source: Source, name: string, statement: Statement, models: ReadonlyMap<string, string>): boolean {
  const decl = source.book.tlds[`L:${name}`];
  if (decl?.$ !== "Def" || !decl.l) reject("LAWS.bend does not have it");
  const bits = (e: Expr): boolean => {
    if (models.get(e.head) === "bits" || e.head === "b2r_bits.to_bits") return true;
    if (e.head === "b2r_bits.of_bits" && e.args.length === 2 &&
        (e.args[1]!.args.length > 0 || !/^\d+$/.test(e.args[1]!.head))) return true;
    return e.args.some(bits);
  };
  const claim = (c: Statement["says"]): boolean => {
    if ("parts" in c) return c.parts.some(claim);
    if ("binder" in c) return claim(c.body);
    if ("sides" in c) return c.sides.some(bits);
    return c.op === "pred" && bits(c.expr);
  };
  const bendBits = (node: unknown): boolean => {
    if (!node || typeof node !== "object") return false;
    if ("$" in node && node.$ === "Ref" && "k" in node && node.k === "F32.bits") return true;
    return Object.values(node).some(bendBits);
  };
  return claim(statement.says) || statement.given.some((g) => "op" in g && claim(g)) ||
    bendBits(JSON.parse(source.bend.term_key(source.bend.term_lower(decl.T))));
}

type Open =
  | { $: "All"; k: string; erased: boolean; A: unknown; B: (v: object) => unknown }
  | { $: "Eql"; T: unknown }
  | { $: "ADT"; k: string; x: unknown[] }
  | { $: "Other" };

function inspect(t: unknown): Open {
  if (!t || typeof t !== "object" || !("$" in t)) reject("invalid Bend term");
  switch (t.$) {
    case "All":
      if ("k" in t && typeof t.k === "string" && "q" in t && t.q && typeof t.q === "object" && "$" in t.q &&
          "A" in t && "B" in t && typeof t.B === "function") {
        const body = t.B;
        return { $: "All", k: t.k, erased: t.q.$ === "None", A: t.A, B: (v) => body(v) };
      }
      return reject("invalid Bend binder");
    case "Eql":
      if ("T" in t) return { $: "Eql", T: t.T };
      return reject("invalid Bend equality");
    case "ADT":
      if ("k" in t && typeof t.k === "string" && "x" in t && Array.isArray(t.x)) return { $: "ADT", k: t.k, x: t.x };
      return reject("invalid Bend datatype");
    default: return { $: "Other" };
  }
}
const ATOMIC = new Set(["Nat", "U32", "Char", "Bool", "String", "Empty", "Unit", "Cmp", "Word.Nil", "Word.Con"]);

/**
 * Checks whether a law in LAWS.bend quantifies over functions/IO or compares
 * F32 (multiple NaNs) or erased non-proof fields, directly on Bend's loaded book.
 * Also records any ADT with erased non-proof fields so checkLawsProof can verify it.
 */
export function lawOutside(source: Source, name: string): { less?: string; erased: Map<string, string[][]> } {
  const { bend, book } = source;
  const decl = book.tlds[`L:${name}`];
  if (decl?.$ !== "Def" || !decl.l) reject("LAWS.bend does not have it");
  const open = (t: unknown) => inspect(bend.term_wnf(book, t));
  const show = (t: unknown, bound: readonly string[]) => source.show(bend.term_lower(t, bound.length), [...bound]);
  const second = (term: unknown, depth: number): unknown => {
    const lam = bend.term_force(term);
    if (!lam || typeof lam !== "object" || !("$" in lam) || lam.$ !== "Lam" || !("f" in lam) || typeof lam.f !== "function") reject("invalid Sigma type");
    return lam.f({ $: "Var", k: "_", i: depth });
  };
  let less: string | undefined;
  const erased = new Map<string, string[][]>();
  const seen = new Set<string>();
  const active = new Map<string, number>();

  const denied = (t: Open, depth: number) => {
    if (t.$ !== "All") return;
    const from = open(t.A), to = open(t.B({ $: "Var", k: "_", i: depth }));
    return from.$ === "Eql" && to.$ === "ADT" && to.k === "Empty" ? from : undefined;
  };
  const isClaim = (t: Open, depth: number): boolean => {
    if (t.$ === "Eql" || denied(t, depth) !== undefined) return true;
    if (t.$ === "ADT" && t.k === "Either") return t.x.slice(-2).every((x) => isClaim(open(x), depth));
    if (t.$ === "ADT" && t.k === "Sigma") {
      const a = open(t.x[2]!);
      return isClaim(a, depth) && isClaim(open(second(t.x[3], depth)), depth + 1);
    }
    return false;
  };
  const fieldAnTT = (t: Open): string => {
    if (t.$ !== "ADT") return "?";
    if (t.k === "Nat" || t.k === "U32" || t.k === "Char") return "ℕ";
    if (t.k === "Bool") return "Bool";
    if (t.k === "String") return "Text";
    if (t.k === "F32") return "b2r_float.Float";
    return t.x.length === 0 ? t.k.replace(/^[KL]:/, "") : "?";
  };
  const visitType = (raw: unknown, equation: boolean, bound: readonly string[]) => {
    const shownOrig = show(raw, bound);
    const t = open(raw);
    if (t.$ === "All") {
      if (denied(t, bound.length) === undefined) less ??= `Rattle does not have every ${shownOrig}`;
      return;
    }
    if (t.$ !== "ADT") return;
    if (t.k === "F32") { if (equation) less ??= "Rattle has one NaN, and Bend has many"; return; }
    if (t.k === "IO.OP") { less ??= `Rattle does not have every ${shownOrig}`; return; }
    if (ATOMIC.has(t.k)) return;
    const key = `${equation ? 1 : 0}:${show(bend.term_wnf(book, raw), bound)}`;
    if (seen.has(key) || (active.get(t.k) ?? 0) >= 4) return;
    seen.add(key);
    const adt = book.tlds[t.k];
    if (adt?.$ !== "ADT") return;
    active.set(t.k, (active.get(t.k) ?? 0) + 1);
    let hasErasedNonProof = false;
    const ctorLive: string[][] = [];
    for (const ctor of adt.c) {
      let f = open(ctor.T);
      for (const arg of t.x.slice(0, adt.n)) {
        if (f.$ !== "All" || !arg || typeof arg !== "object") reject(`invalid constructor ${ctor.k}`);
        f = open(f.B(arg));
      }
      const local = [...bound];
      const liveFields: string[] = [];
      while (f.$ === "All") {
        const fa = open(f.A);
        const isErased = f.erased;
        const proof = isClaim(fa, local.length);
        if (isErased && !proof) {
          hasErasedNonProof = true;
          if (equation) less ??= `Rattle does not have ${f.k}, which is a part of ${shownOrig}`;
        } else if (proof) {
          if (adt.c.length === 1) inspectClaim(f.A, local);
        } else {
          liveFields.push(fieldAnTT(fa));
          visitType(f.A, equation, local);
        }
        const i = local.push(f.k) - 1;
        f = open(f.B({ $: "Var", k: f.k, i }));
      }
      ctorLive.push(liveFields);
    }
    if (hasErasedNonProof) erased.set(source.name(t.k), ctorLive);
    active.set(t.k, (active.get(t.k) ?? 1) - 1);
  };
  const inspectClaim = (raw: unknown, bound: readonly string[]) => {
    const t = open(raw);
    const eq = denied(t, bound.length) ?? t;
    if (eq.$ === "Eql") { visitType(eq.T, true, bound); return; }
    if (t.$ === "ADT" && t.k === "Either") {
      for (const arm of t.x.slice(-2)) inspectClaim(arm, bound);
      return;
    }
    if (t.$ === "ADT" && t.k === "Sigma") {
      inspectClaim(t.x[2]!, bound);
      inspectClaim(second(t.x[3], bound.length), [...bound, "_"]);
    }
  };

  const names: string[] = [];
  let raw = decl.T;
  let cur = open(raw);
  while (cur.$ === "All" && !denied(cur, names.length)) {
    const a = open(cur.A);
    if (isClaim(a, names.length)) inspectClaim(cur.A, names);
    else visitType(cur.A, false, names);
    const i = names.push(cur.k) - 1;
    raw = cur.B({ $: "Var", k: cur.k, i });
    cur = open(raw);
  }
  inspectClaim(raw, names);
  return { less, erased };
}

/** Both concrete implications must use the header that Bend read, with its original bindings. */
export function checkLawHeader(source: Source, proof: Book, name: string, text: string, omitted: ReadonlyMap<string, boolean>): void {
  const decl = source.book.tlds[`L:${name}`];
  const from = proof.tlds[`real_from_rattle_${name}`];
  const to = proof.tlds[`real_to_rattle_${name}`];
  const mismatch = `core law ${name} does not match L.${name} in LAWS.bend`;
  if (decl?.$ !== "Def" || !decl.l || from?.$ !== "Def" || to?.$ !== "Def") reject(mismatch);
  const { bend } = source;
  const left = bend.term_lower(from.T);
  const right = bend.term_lower(to.T);
  if (left.$ !== "All" || right.$ !== "All") reject(mismatch);
  const header = source.states(text, []);
  const aliases = { ns: "", al: { K: "Original", L: "Laws" } };
  const shown = source.show(bend.term_lower(header));
  if (bend.term_show(left.B, -1, [left.k], aliases) !== shown ||
      bend.term_show(right.A, -1, [], aliases) !== shown ||
      !source.agree(header, decl.T, 0, omitted)) reject(mismatch);
}

/** Verifies that LawsCore.bend proved every required file, ADT, and per-law theorem. */
export function checkLawsProof(
  source: Source,
  book: Book,
  names: readonly string[],
  hasLawsModule: boolean,
  hasKernelLaw: boolean,
  erased: ReadonlyMap<string, string[][]>,
): void {
  const showType = (k: string) => {
    const d = book.tlds[k];
    if (d?.$ !== "Def") reject(`missing theorem ${k}`);
    return source.bend.term_show(source.bend.term_lower(d.T), -1, [], { ns: "", al: {} });
  };
  if (showType("spec_parts_closed") !== "{spec_parts_ok(spec_parts) == True{} : Bool}") reject("missing spec_parts_closed");
  if (hasLawsModule) {
    if (!/^\{parts_ok\(laws_rt, "[^"]+"\) == True\{\} : Bool\}$/.test(showType("laws_rt_closed"))) reject("bad laws_rt_closed");
    if (!/^\{rust_names\(laws_in\(laws_rt\)\) == .* : List<&2, String>\}$/.test(showType("laws_rt_names"))) reject("bad laws_rt_names");
  }
  if (hasKernelLaw && showType("kernel_closed") !== "{items_closed(kernel) == True{} : Bool}") reject("bad kernel_closed");
  const tyDecl = book.tlds["Ty"];
  if (tyDecl?.$ !== "ADT") reject("missing Ty");
  for (const c of tyDecl.c) {
    if (["Bad", "Num", "Boo"].includes(c.k)) continue;
    if (c.k === "W32") {
      if (showType("word_type") !== "{El(real_ops, W32{}) == U32 : Type}" ||
          showType("word_source") !== '{bend_type_of("U32") == W32{} : Ty}' ||
          showType("word_target") !== '{ty_name(W32{}) == "ℕ" : String}' ||
          showType("char_binder") !== '{rt_type_of("ℕ") == Num{} : Ty}') reject("bad U32 correspondence");
      continue;
    }
    if (c.k === "Ch") {
      if (showType("char_type") !== "{El(real_ops, Ch{}) == Char : Type}" ||
          showType("char_source") !== '{bend_type_of("Char") == Ch{} : Ty}' ||
          showType("char_binder") !== '{rt_type_of("ℕ") == Num{} : Ty}') reject("bad literal Char correspondence");
      continue;
    }
    if (c.k === "F32Input") {
      const expected = [
        '{El(real_ops, F32Input{}) == F32 : Type}',
        '{ty_name(F32Input{}) == "b2r_float.Float" : String}',
        '{rt_type_of("b2r_float.Float") == F32Input{} : Ty}',
        '{bend_type_of("F32") == F32Input{} : Ty}',
        '{float_spec_import(spec_parts) == True{} : Bool}',
      ];
      if (hasLawsModule) expected.push("{float_law_import(laws_rt) == True{} : Bool}");
      if (hasKernelLaw) expected.push("{float_kernel_import(kernel) == True{} : Bool}");
      for (const [i, claim] of expected.entries()) {
        if (showType(`input_f32_${i}`) !== claim) reject(`bad Float input correspondence: ${claim}`);
      }
      continue;
    }
    if (c.k === "Txt") {
      if (showType("data_Txt") !== "{data_is_text(spec_datas) == True{} : Bool}") reject("missing data_Txt");
      continue;
    }
    const iso = `data_iso_${c.k}`;
    const pr = `data_pr_${c.k}`;
    const er = `data_erased_${c.k}`;
    if (iso in book.tlds) {
      if (!showType(iso).startsWith(`data_iso(real_ops, spec_datas, ty_name(${c.k}{}), ${c.k}{}, `)) reject(`bad ${iso}`);
    } else if (pr in book.tlds) {
      if (!showType(pr).startsWith(`data_pr_ok(real_ops, spec_datas, ty_name(${c.k}{}), ${c.k}{}, `)) reject(`bad ${pr}`);
    } else if (er in book.tlds) {
      const shown = showType(er);
      const m = /^Pair\(\{El\(real_ops, (\w+)\{\}\) == ([\w.]+) : Type\}, \{data_erased_ok\(spec_datas, (\w+)\{\}, "([^"]+)", (.*)\) == True\{\} : Bool\}\)$/.exec(shown);
      if (!m || m[1] !== c.k || m[3] !== c.k) reject(`bad ${er}: ${shown}`);
      const bendKey = m[2]!.replace(/^Original\./, "K.").replace(/^Laws\./, "L.");
      const want = erased.get(bendKey);
      const bendStrs = (xs: string[]) => `[${xs.map((f) => JSON.stringify(f)).join(", ")}]`;
      const bendLists = (xss: string[][]) => `[${xss.map(bendStrs).join(", ")}]`;
      if (!want || m[5] !== bendLists(want)) reject(`erased ADT mismatch for ${c.k}`);
    } else {
      reject(`missing ADT correspondence theorem for ${c.k}`);
    }
  }
  for (const name of names) {
    const tRt = showType(`text_rt_${name}`);
    if (!tRt.startsWith(`{show_rt(rt_${name}) == law_text(`) || !tRt.endsWith(" : String}")) reject(`bad text_rt_${name}`);
    if (showType(`reads_rt_${name}`) !== `{is_rt_law(rt_${name}) == True{} : Bool}`) reject(`bad reads_rt_${name}`);
    const tBend = showType(`text_bend_${name}`);
    if (!tBend.startsWith(`{show_bend(bend_${name}) == "`) || !tBend.endsWith('" : String}')) reject(`bad text_bend_${name}`);
    if (showType(`reads_bend_${name}`) !== `{is_bend_law(bend_${name}) == True{} : Bool}`) reject(`bad reads_bend_${name}`);
    const fRt = showType(`from_rattle_${name}`);
    if (!fRt.startsWith("@+ops:Ops -> ") || !fRt.includes(`says_rt(ops, rt_${name}, `) || !fRt.endsWith(`says_bend(ops, bend_${name}, False{})`)) reject(`bad from_rattle_${name}`);
    const toRt = showType(`to_rattle_${name}`);
    if (!toRt.startsWith("@+ops:Ops -> ") || !toRt.includes(`says_bend(ops, bend_${name}, True{})`) || !toRt.includes(`says_rt(ops, rt_${name}, `) || !toRt.endsWith(", False{})")) reject(`bad to_rattle_${name}`);
    if (!showType(`real_from_rattle_${name}`).startsWith(`@proved:says_rt(real_ops, rt_${name}, `)) reject(`bad real_from_rattle_${name}`);
    const rTo = showType(`real_to_rattle_${name}`);
    if (!rTo.includes(`says_rt(real_ops, rt_${name}, `) || !rTo.endsWith(", False{})")) reject(`bad real_to_rattle_${name}`);
  }
}
