import type { IrAdt, IrModule } from "./ir.ts";
import type { LeanList } from "./lean_emit_types.ts";
import { Names } from "./names.ts";

/**
 * Audit-sensitive substrings that must never appear anywhere inside a generated
 * Lean identifier so static and kernel audits remain completely clean.
 */
const BANNED_AUDIT_SUBSTRINGS = [
  "sorry",
  "admit",
  "native_decide",
  "implemented_by",
  "trustcompiler",
  "ofreducebool",
  "set_option",
];

/**
 * Exact (case-insensitive) directive/unsafe/meta words replaced with neutral
 * fallback bases rather than prefixed.
 */
const BANNED_AUDIT_WORDS: ReadonlySet<string> = new Set([
  "axiom",
  "axioms",
  "unsafe",
  "partial",
  "extern",
  "opaque",
  "macro",
  "macro_rules",
  "elab",
  "syntax",
  "import",
  "open",
  "attribute",
  "meta",
  "prelude",
  "noncomputable",
]);

/**
 * Lean 4 keywords, tactic names, prelude types/values, and core namespaces
 * reserved so generated identifiers never clash with Lean syntax or tactics.
 */
const LEAN_RESERVED: ReadonlySet<string> = new Set([
  // Keywords & commands
  "abbrev", "as", "at", "attribute", "axiom", "axioms", "begin", "by", "calc",
  "catch", "class", "coinductive", "def", "deriving", "do", "elab", "else",
  "end", "example", "export", "extends", "extern", "for", "from", "fun",
  "have", "hiding", "if", "import", "in", "inductive", "infix", "infixl",
  "infixr", "instance", "is", "let", "local", "macro", "macro_rules", "match", "matches",
  "meta", "mutual", "namespace", "nomatch", "noncomputable", "notation", "of",
  "on", "opaque", "open", "partial", "postfix", "prefix", "prelude", "private",
  "protected", "rec", "renaming", "return", "scoped", "section", "set_option",
  "show", "sorry", "structure", "syntax", "termination_by", "decreasing_by",
  "then", "theorem", "to", "try", "universe", "universes", "unless", "unsafe",
  "using", "variable", "via", "where", "while", "with", "without", "yield",
  // Tactic names we emit or rely on
  "ac_rfl", "admit", "all_goals", "any_goals", "apply", "assumption", "cases",
  "constructor", "contradiction", "decide", "done", "dsimp", "exact", "first",
  "induction", "intro", "intros", "left", "native_decide", "omega", "rcases",
  "repeat", "rfl", "right", "simp", "simp_all", "split", "subst", "trivial",
  // Lean core / Std types, constructors, functions, and root namespaces
  "Nat", "Bool", "Int", "Prop", "Type", "Sort", "Unit", "PUnit", "Empty",
  "PEmpty", "True", "False", "And", "Or", "Not", "Eq", "NE", "Iff", "Exists",
  "Sigma", "PSigma", "Prod", "Sum", "Option", "List", "Array", "String",
  "Char", "UInt8", "UInt16", "UInt32", "UInt64", "USize", "Float", "BitVec",
  "Fin", "Subtype", "Decidable", "DecidableEq", "BEq", "Ord", "LT", "LE",
  "GT", "GE", "Add", "Sub", "Mul", "Div", "Mod", "Min", "Max", "Inhabited",
  "Nonempty", "Repr", "ToString", "IO", "Std", "Init", "Lean", "Core",
  "System", "B2R",
  "true", "false", "zero", "succ", "none", "some", "nil", "cons", "inl",
  "inr", "mk", "fst", "snd", "id", "cond", "ite", "dite", "not", "and", "or",
  "xor", "min", "max",
]);

/** Auto-generated declarations Lean places inside every `inductive` namespace. */
const CTOR_RESERVED: ReadonlySet<string> = new Set([
  ...LEAN_RESERVED,
  "rec",
  "recOn",
  "casesOn",
  "noConfusion",
  "noConfusionType",
  "ctorIdx",
  "below",
  "brecOn",
  "binductionOn",
  "injEq",
  "sizeOf",
  "sizeOf_spec",
  "elim",
  "mk",
]);

function hasBannedAuditToken(ident: string): boolean {
  const lower = ident.toLowerCase();
  if (BANNED_AUDIT_WORDS.has(lower)) return true;
  return BANNED_AUDIT_SUBSTRINGS.some((sub) => lower.includes(sub));
}

function cleanRawIdent(raw: string): string {
  return raw
    .replace(/[^A-Za-z0-9_]/g, "_")
    .replace(/_+/g, "_")
    .replace(/^_+/, "")
    .replace(/_+$/, "");
}

function neutralBase(
  raw: string,
  role: "adt" | "ctor" | "def" | "law" | "var",
  reserved: ReadonlySet<string>,
): string {
  const cleaned = cleanRawIdent(raw);
  if (!cleaned || hasBannedAuditToken(cleaned)) {
    switch (role) {
      case "adt":
        return "Adt";
      case "ctor":
        return "Ctor";
      case "def":
        return "fn";
      case "law":
        return "law_prop";
      case "var":
        return "v";
    }
  }
  const startsWithDigit = /^\d/.test(cleaned);
  switch (role) {
    case "law": {
      const candidate = `law_${cleaned}`;
      return reserved.has(candidate) || hasBannedAuditToken(candidate) ? "law_prop" : candidate;
    }
    case "adt": {
      if (startsWithDigit || reserved.has(cleaned)) return "Adt";
      return cleaned;
    }
    case "ctor": {
      if (startsWithDigit || reserved.has(cleaned)) return "Ctor";
      return cleaned;
    }
    case "def": {
      if (startsWithDigit || reserved.has(cleaned)) return `fn_${cleaned}`;
      return cleaned;
    }
    case "var": {
      if (startsWithDigit || reserved.has(cleaned)) return "v";
      return cleaned;
    }
  }
}

export interface LeanNameTable {
  readonly lists: ReadonlyMap<string, LeanList>;
  readonly topLevel: Names;
  readonly adtNames: ReadonlyMap<string, string>;
  readonly ctorNames: ReadonlyMap<string, ReadonlyMap<string, string>>;
  readonly defNames: ReadonlyMap<string, string>;
  readonly lawNames: readonly string[];
  localScope(extraReserved?: Iterable<string>): LeanLocalScope;
}

export class LeanLocalScope {
  private readonly names: Names;

  constructor(topTaken: ReadonlySet<string>, extraReserved: Iterable<string> = []) {
    this.names = new Names([...LEAN_RESERVED, ...extraReserved], [topTaken]);
  }

  claimVar(raw: string): string {
    const base = neutralBase(raw, "var", LEAN_RESERVED);
    return this.names.claim(base, "_", 1);
  }

  claimHyp(index: number): string {
    return this.names.claim(`h_${index}`, "_", 2);
  }

  claimHelper(base: string): string {
    const safe = neutralBase(base, "var", LEAN_RESERVED);
    return this.names.claim(safe, "_", 1);
  }
}

export function buildLeanNames(ir: IrModule, lists: ReadonlyMap<string, LeanList>): LeanNameTable {
  const topLevel = new Names(LEAN_RESERVED);
  const adtNames = new Map<string, string>();
  const ctorNames = new Map<string, ReadonlyMap<string, string>>();
  const defNames = new Map<string, string>();
  const lawNames: string[] = [];

  for (const adt of ir.adts) {
    const list = lists.get(adt.shortName);
    if (list) {
      adtNames.set(adt.shortName, "List");
      ctorNames.set(adt.shortName, list.ctors);
      continue;
    }
    const base = neutralBase(adt.shortName, "adt", LEAN_RESERVED);
    const leanAdt = topLevel.claim(base, "_", 2);
    adtNames.set(adt.shortName, leanAdt);

    const ctorsForAdt = allocateCtorNames(adt);
    ctorNames.set(adt.shortName, ctorsForAdt);
  }

  for (const def of ir.defs) {
    const base = neutralBase(def.shortName, "def", LEAN_RESERVED);
    const leanDef = topLevel.claim(base, "_", 2);
    defNames.set(def.shortName, leanDef);
  }

  for (const law of ir.laws) {
    const base = neutralBase(law.shortName, "law", LEAN_RESERVED);
    const leanLaw = topLevel.claim(base, "_", 2);
    lawNames.push(leanLaw);
  }

  return {
    lists,
    topLevel,
    adtNames,
    ctorNames,
    defNames,
    lawNames,
    localScope(extraReserved?: Iterable<string>) {
      return new LeanLocalScope(topLevel.taken, extraReserved);
    },
  };
}

function allocateCtorNames(adt: IrAdt): Map<string, string> {
  const ctorAlloc = new Names(CTOR_RESERVED);
  const map = new Map<string, string>();
  for (const ctor of adt.ctors) {
    const base = neutralBase(ctor.shortName, "ctor", CTOR_RESERVED);
    const leanCtor = ctorAlloc.claim(base, "_", 2);
    map.set(ctor.shortName, leanCtor);
  }
  return map;
}
