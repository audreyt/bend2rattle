// Only the part of the pinned Bend API needed to inventory a checked book.
type Type =
  | { readonly $: "All"; readonly q: { readonly $: string }; readonly A: Type; readonly B: Type }
  | { readonly $: "Ref"; readonly k: string }
  | { readonly $: "ADT"; readonly k: string; readonly x: readonly Type[] }
  | { readonly $: "Ann"; readonly x: Type }
  | { readonly $: "Typ" | "Var" | "Eql" };

type Declaration =
  | { readonly $: "ADT"; readonly n: number; readonly c: readonly {
      readonly k: string; readonly n: number;
    }[] }
  | { readonly $: "Def"; readonly T: unknown; readonly v: unknown; readonly e?: unknown;
      readonly u?: boolean; readonly b?: boolean; readonly i?: readonly string[] };

export interface Book {
  readonly tlds: Readonly<Record<string, Declaration>>;
  readonly open: number;
  readonly hols: number;
}

export interface Bend {
  book_nil(): Book;
  book_load(book: Book, path: string, ns: string, seen: Map<string, string | null>): Promise<number>;
  book_valid(book: Book): void;
  term_lower(type: unknown): Type;
  err_show(error: unknown): string;
}

export interface Signature {
  readonly name: string;
  readonly target: string;
  readonly inputs: readonly string[];
  readonly result: string;
  readonly instance: boolean;
}

export interface Inventory {
  readonly variants: ReadonlyMap<string, readonly string[]>;
  readonly signatures: ReadonlyMap<string, Signature>;
  readonly excluded: readonly string[];
}

export function reject(reason: string): never {
  throw new TypeError(reason);
}

function unannotated(t: Type): Type {
  return t.$ === "Ann" ? unannotated(t.x) : t;
}

// Inspect the original module alone, before loading any supplied equality.
export function inventory(bend: Bend, book: Book): Inventory {
  const variants = new Map<string, readonly string[]>([["Bool", ["False", "True"]]]);
  const payloads = new Set<string>();
  const local = Object.entries(book.tlds).filter(([name]) => name.startsWith("kernel."));
  for (const [key, decl] of local) {
    if (decl.$ !== "ADT") continue;
    if (decl.n || !decl.c.length) reject(`unsupported datatype ${key}`);
    if (decl.c.some(c => c.n !== 0)) payloads.add(key);
    else variants.set(`K.${key.slice(7)}`, decl.c.map(c => `K.${c.k.slice(7)}`));
  }
  function scalar(type: Type): string | undefined {
    const t = unannotated(type);
    if (t.$ === "All" || t.$ === "Typ" || t.$ === "Var" || t.$ === "Eql") return;
    if (t.$ !== "Ref" && t.$ !== "ADT") reject(`unsupported type form ${t.$}`);
    if (t.k === "List" || t.k === "Maybe" || payloads.has(t.k)) return;
    if (t.$ === "ADT" && t.x.length) reject(`unexpected arguments to ${t.k}`);
    const name = t.k.replace(/^kernel\./, "K.");
    if (name === "Nat" || name === "String" || variants.has(name)) return name;
    return reject(`unsupported type ${t.k}`);
  }

  const signatures = new Map<string, Signature>();
  const excluded: string[] = [];
  for (const [key, decl] of local) {
    if (decl.$ !== "Def") continue;
    const name = key.slice(7);
    const instance = /~\d+$/.test(name);
    let type = unannotated(bend.term_lower(decl.T));
    // Template substitution leaves its erased prefix on the checked type.
    if (instance) {
      while (type.$ === "All" && type.q.$ === "None") type = unannotated(type.B);
    }
    const inputs: string[] = [];
    while (type.$ === "All") {
      const param = scalar(type.A);
      if (!param) break;
      inputs.push(param);
      type = unannotated(type.B);
    }
    const result = scalar(type);
    if (!result) {
      excluded.push(name);
      continue;
    }
    const target = name.replace("~", "_");
    if (!/^[a-z_][a-z0-9_]*$/.test(target) || signatures.has(target)) {
      reject(`unsupported or ambiguous scalar name ${name}`);
    }
    signatures.set(target, { name, target, inputs, result, instance });
  }
  if (![...signatures.values()].some(s => !s.instance)) reject("no scalar obligations");
  return { signatures, variants, excluded };
}
