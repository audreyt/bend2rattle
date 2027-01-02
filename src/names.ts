import type { LoadedBendBundle } from "./loader.ts";

export function qualifyPrefix(ns: string): string {
  return ns === "" ? "" : `${ns}:`;
}

export function stripPrefix(fullName: string, ns: string): string {
  const prefix = qualifyPrefix(ns);
  if (prefix && fullName.startsWith(prefix)) return fullName.slice(prefix.length);
  // An imported module is named by the way to it. Leave out where that starts.
  return fullName.replace(/^(\.\.\/)+|^0x[0-9a-f]+\//, "");
}

// A variable has one spelling in Rust, its contract and the specs. In
// particular, zero and suc would be constructors on the left of an equation,
// and so would those of AnTT's Prim.
const SHARED = [
  // AnTT's keywords, from antt/tools/words/words.json.
  "data", "record", "where", "module", "mutual", "deriving", "use", "mod",
  "pub", "package", "unfoldable", "abbrev", "axiom", "unfold", "open", "unfolding",
  "ruleset", "let", "in", "do", "elim", "as", "infix", "infixl",
  "infixr", "Type", "coe", "fcoe", "tcoe", "hcom", "com",
  "zero", "suc", "true", "false", "result", "specs", "types", "contracts", "tt",
  "max", "min", "length", "take", "drop", "cond", "not", "eqb", "leb", "ltb",
  "yes", "no", "refl",
];
const RUST_RESERVED = new Set([
  ...SHARED, "abstract", "become", "box", "break", "continue", "extern", "final", "gen", "macro", "override", "priv",
  "try", "typeof", "unsafe", "unsized", "virtual", "yield", "type", "match", "fn", "ref", "loop", "move",
  "self", "Self", "super", "crate", "impl", "trait", "for", "if", "else", "while", "return", "struct", "enum",
  "const", "static", "mut", "async", "await", "dyn", "the",
]);
const TYPES = new Set(["Bool", "List", "Option", "None", "Some", "Type", "GpuOptions", "Promise", "AbortSignal"]);
const RUST_PRELUDE = [
  // Rust 2021 and 2024 std::prelude types, traits, and variants.
  "Copy", "Send", "Sized", "Sync", "Unpin", "Drop",
  "Fn", "FnMut", "FnOnce", "AsyncFn", "AsyncFnMut", "AsyncFnOnce",
  "Box", "ToOwned", "Clone", "PartialEq", "PartialOrd", "Eq", "Ord",
  "AsRef", "AsMut", "Into", "From", "Default",
  "Iterator", "Extend", "IntoIterator", "DoubleEndedIterator", "ExactSizeIterator",
  "Option", "Some", "None", "Result", "Ok", "Err",
  "ToString", "Vec", "TryFrom", "TryInto", "FromIterator",
  "Future", "IntoFuture",
  // Rust primitive types and standard library crate roots.
  "bool", "char", "str",
  "i8", "i16", "i32", "i64", "i128", "isize",
  "u8", "u16", "u32", "u64", "u128", "usize",
  "f32", "f64",
  "std", "core", "alloc",
];
// What src/kernel.rt itself imports or writes. The WebAssembly glue has types of
// its own (Wire, Flat, Words, Shelf, Place), but it stands outside `mod kernel`
// and always writes `kernel::Place` for a type of the user. Those stay free.
const SUPPORT_TYPES = ["Self", "Model", "Infallible", "MaybeNan", "FloatCast"];
// A list that is kept as one vector has this variant next to its own constructors.
const SUPPORT_CTORS = new Set(["Flat"]);
const RESERVED_TYPES = new Set([...TYPES, ...RUST_PRELUDE, ...SUPPORT_TYPES, "String"]);
const ANTT_RESERVED = new Set([...SHARED, ...TYPES, "from", "Result", "Ok", "Err", "Unit"]);
// Prefixes reserved for names that the translator and its Rust/WGSL/Wasm writers invent.
const isInternal = (name: string): boolean => name.startsWith("b2r_") || name.startsWith("rt_list_");

export const isReservedType = (name: string): boolean =>
  RESERVED_TYPES.has(name) || RUST_RESERVED.has(name) || isInternal(name.toLowerCase());

export function toSnakeIdent(name: string): string {
  if (name.endsWith(" runtime")) return spelling(name);
  const replaced = name
    .replaceAll(".", "_")
    .replace(/([a-z0-9])([A-Z])/g, "$1_$2")
    .replace(/[^A-Za-z0-9_]/g, "_")
    .toLowerCase();
  const base = /^\d/.test(replaced) ? `n_${replaced}` : replaced;
  return RUST_RESERVED.has(base) || isInternal(base) ? `b_${base}` : base;
}

export function toAnttIdent(name: string): string {
  if (name.endsWith(" runtime")) return spelling(name);
  const replaced = name.replaceAll(".", "_").replace(/[^A-Za-z0-9_]/g, "_");
  const base = /^\d/.test(replaced) ? `n_${replaced}` : replaced;
  return ANTT_RESERVED.has(base) || isInternal(base.toLowerCase()) ? `k_${base}` : base;
}

// No Bend identifier contains a space. A private reference can still carry
// the spelling we want to print without ever resolving to a source function.
export function runtimeName<T extends string>(name: T): `${T} runtime` {
  return `${name} runtime`;
}

export const spelling = (name: string) => name.split(" ", 1)[0]!;

// Keep the spelling separate from the key. Two different lists of type
// arguments can have the same spelling even before case conversion.
export class Names {
  private readonly used: Set<string>;
  private readonly assigned = new Map<string, string>();

  // Local scopes consult the module's names without copying them per binder.
  constructor(reserved: Iterable<string> = [], private readonly outer: readonly ReadonlySet<string>[] = []) {
    this.used = new Set(reserved);
  }

  private has(name: string): boolean {
    return this.used.has(name) || this.outer.some((scope) => scope.has(name));
  }

  claim(base: string, separator = "_", first = 2, beside?: Names): string {
    let name = base;
    for (let n = first; this.has(name) || beside?.has(name); n++) name = `${base}${separator}${n}`;
    this.used.add(name);
    beside?.used.add(name);
    return name;
  }

  /** The name for a key. It is not one of `beside` either. */
  name(key: string, base: string, separator = "_", beside?: Names): string {
    const known = this.assigned.get(key);
    if (known !== undefined) return known;
    const name = this.claim(base, separator, 2, beside);
    this.assigned.set(key, name);
    return name;
  }

  condition(base: string): string {
    // Preserve the existing escape for Base's Nat.read.fits.
    let name = `${base}_fits`;
    while (this.has(name)) name += "_here";
    return this.claim(name);
  }

  get taken(): ReadonlySet<string> {
    return this.used;
  }
}

const RATTLE = [
  "_", "ghost", "requires", "ensures", "invariant", "decreases", "proof", "proofs", "axioms", "proved", "unsafe", "extern",
  "unproved", "proves_on_build", "total", "unconfined", "needs", "given", "default_tactic", "this_target",
  // Rattle keeps NAME-uses for what the function NAME uses.
  "uses",
];
const IMPORTS = [
  "text_eq", "bit_and", "bit_or", "bit_xor", "b2r_arith", "b2r_bits", "b2r_compare", "b2r_convert",
  "b2r_float", "b2r_integer", "b2r_numbers", "b2r_core",
];
const PROOF_IMPORTS = ["ThisTarget", "to_bits", "Float", "binary32", "canonicalize", "fin", "inf", "is_nan", "nan", "ap", "sym"];

export const lawNames = () => new Names([...RATTLE, ...PROOF_IMPORTS, "def_eq", "fits"]);

export const fieldNames = () => new Names([...RATTLE, "from"]);

export function literalName(value: string): string {
  const slug = value.replace(/[^A-Za-z0-9]+/g, "_").replace(/^_+|_+$/g, "").toLowerCase();
  return slug ? `lit_${slug}` : "lit_empty";
}

export class StructuralNames {
  readonly rust = new Names(RATTLE);
  readonly specs: Names;
  private readonly internal: Names;
  private readonly ambiguous = new Set<string>();
  readonly renamed = new Map<string, string>();

  constructor(private readonly bundle: LoadedBendBundle, kernel: (name: string) => boolean, _boxed: boolean) {
    this.specs = new Names([...RATTLE, ...IMPORTS, ...RUST_PRELUDE, ...SUPPORT_TYPES]);
    const names = [...new Set(bundle.book.order)].filter((name) =>
      kernel(name) || (bundle.libraryNames.has(name) && !bundle.baseNames.has(name)));
    const locals = new Set<string>();
    for (const name of names) {
      const local = this.local(name);
      if (locals.has(local)) this.ambiguous.add(local);
      locals.add(local);
    }
    this.internal = new Names(locals);
    // Reserve source declarations before specialization or dependency sorting.
    for (const name of names) {
      const def = bundle.book.tlds[name];
      const local = this.local(name);
      if (!def || name.includes("~") || (def.$ === "Def" && def.i)) continue;
      let t = bundle.bend.term_lower(def.T);
      let generic = false;
      while (t.$ === "All") {
        let domain = t.A;
        while (domain.$ === "All") domain = domain.B;
        generic ||= domain.$ === "Typ";
        t = t.B;
      }
      if (generic) continue;
      if (def.$ === "ADT") {
        const type = this.type(name, local, []);
        // MkFoo is invented, so a later declaration of MkFoo takes priority.
        for (const c of def.c) if (!this.specs.taken.has(this.ctorBase(c.k, ""))) this.ctor(type, c.k, "");
      } else if (!def.x) {
        if (t.$ === "Typ") this.type(name, local, []);
        else if (t.$ !== "Eql") this.fn(name, local);
      }
    }
  }

  /** The name without its module, if that is the kernel or LAWS.bend. */
  local(name: string): string {
    const { kernelNamespace, lawsNamespace } = this.bundle;
    return stripPrefix(name, lawsNamespace && name.startsWith(qualifyPrefix(lawsNamespace)) ? lawsNamespace : kernelNamespace);
  }

  // Two packages can export the same path. Keep the whole Bend name in the
  // call graph and manifest, but never put a package digest in a target name.
  sourceName(name: string): string {
    const local = this.local(name);
    return this.ambiguous.has(local) ? name : local;
  }

  generated(key: string, base: string): string {
    const local = this.local(base);
    return base.slice(0, base.length - local.length) + this.internal.name(key, local, " ");
  }

  fn(key: string, local: string) {
    const base = spelling(local);
    return {
      rustName: this.rust.name(key, toSnakeIdent(base)),
      anttName: this.specs.name(`fn ${key}`, toAnttIdent(base)),
    };
  }

  private data(base: string): string {
    const plain = base.replaceAll(/[^\w]/g, "_");
    if (TYPES.has(plain) || isInternal(plain.toLowerCase())) return `Own${plain}`;
    if (plain === plain.toLowerCase() && (RUST_RESERVED.has(plain) || ANTT_RESERVED.has(plain))) return `Own${plain}`;
    return plain;
  }

  type(source: string, base: string, args: readonly string[]): string {
    const plain = !this.bundle.baseNames.has(source) && base === "String" && args.length === 0
      ? "OwnString"
      : this.data(base + args.join(""));
    // Rust lets a type and a function share a name, but Rattle then renames one.
    const name = this.specs.name(JSON.stringify([source, ...args]), plain, "", this.rust);
    if (name !== plain || this.ambiguous.has(this.local(source))) {
      this.renamed.set(name, source.includes(" ") ? plain : this.sourceName(source));
    }
    return name;
  }

  private ctorBase(source: string, suffix: string): string {
    const at = Math.max(source.lastIndexOf("."), source.lastIndexOf(":"));
    return this.data(source.slice(at + 1) + suffix);
  }

  ctor(type: string, source: string, suffix: string): string {
    const plain = this.ctorBase(source, suffix);
    // Rattle's Model calls the type of the specs Value, next to the constructors.
    const base = this.specs.taken.has(plain) || SUPPORT_CTORS.has(plain) || plain === "Value" || plain === "String" ? `Mk${plain}` : plain;
    const name = this.specs.name(`ctor ${type} ${source}`, base, "");
    const local = this.local(source);
    // A prelude escape and a real source constructor can both look like MkFoo.
    // Record the source name so law read-back never has to guess which it is.
    if (name !== plain) {
      this.renamed.set(name, local.includes(":") ? source : local);
    }
    return name;
  }

  locals(extra: Iterable<string> = []): Names {
    return new Names([...extra, "_", "from"], [this.rust.taken, this.specs.taken]);
  }

  typeParams(extra: Iterable<string> = []): Names {
    return new Names(extra, [this.specs.taken]);
  }

  support(params: Iterable<string>) {
    // The float helper needs the same name in both files.
    const bits = this.locals(params).claim("b2r_f32_bits");
    return { bits, eq: this.specs.claim("str_eq"), empty: this.specs.claim("str_is_empty") };
  }
}
