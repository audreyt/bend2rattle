// A perfect Array as one block of memory, for the WebAssembly crate only. Rattle
// proves things about the tree, and the kernel that it reads stays as it was.
//
// The enum of an Array type gets a third form, `Flat`, with the 2^k items of a
// perfect tree from left to right. A tree whose halves differ in length stays a
// node, so every answer is that of the tree. Code that takes an array apart
// calls `open()` first, and code that builds one calls `leaf` or `node`.
import type { IrAdt, IrDef, IrModule, IrType } from "./ir.ts";
import type { LoadedBendBundle } from "./loader.ts";

const OPERATIONS = "new|size|swap|set|get|get_unchecked|clone";
/** Base's functions with a path of their own on the flat form, at one type. Array.atomic.* is made of get and set. */
const DIRECT = new RegExp(`^Array\\.(${OPERATIONS})\\.[^.]+$`);
/** A name that a program can give to a definition of its own, which could then be taken for one of Base. */
const LOOKALIKE = new RegExp(`(^|[^\\w.])(?:Array\\.(${OPERATIONS})|U32\\.(?:min|max))(\\.|$)`);

const same = (a: IrType, b: IrType): boolean => a.kind === b.kind && (a.kind !== "Adt" || (b.kind === "Adt" && a.name === b.name));

/** Writes a flat answer for wasm-host.js without making its tree. */
const WIRE_ITEMS = `
/// The items of a perfect tree as the tree writes them: a 1 before each left half, a 0 before the last item.
fn put_items<T: Wire>(items: &mut impl Iterator<Item = T>, mut length: usize, w: &mut Vec<u32>) {
    while length > 1 {
        length /= 2;
        w.push(1);
        put_items(items, length, w);
    }
    w.push(0);
    items.next().unwrap().put(w);
}
`;

export class FlatArrays {
  /** The type of an item, for each Array type that has the flat form. */
  private readonly items = new Map<string, IrType>();

  constructor(private readonly ir: IrModule, private readonly direct: boolean) {
    for (const adt of ir.adts) {
      const [leaf, node] = adt.ctors;
      if (adt.fullName !== "Array" || adt.kind !== "enum" || adt.ctors.length !== 2 || leaf?.fields.length !== 1) continue;
      if (node?.fields.length !== 2 || !node.fields.every((f) => same(f.type, { kind: "Adt", name: adt.shortName }))) continue;
      // An item that holds this type of array again is in a box. Such a tree stays as it is.
      if (ir.trees?.cycles.has(adt.shortName)) continue;
      this.items.set(adt.shortName, leaf.fields[0]!.type);
    }
  }

  get any(): boolean { return this.items.size > 0 || this.ir.cellStore !== undefined; }

  has(adt: string): boolean { return this.items.has(adt); }

  isCells(adt: string): boolean { return this.ir.cellStore?.cells === adt; }

  cellBlock(): IrType | undefined { return this.ir.cellStore?.block; }

  /** Moves between a Vec and the linked-list form of the shared-array cell store. */
  cellOps(adt: IrAdt, block: string): string {
    const [none, more] = adt.ctors.map((c) => c.shortName);
    return `impl ${adt.shortName} {
    pub fn into_vec(self) -> ::std::vec::Vec<${block}> {
        match self {
            Self::Flat(v) => v,
            Self::${none} => ::std::vec::Vec::new(),
            mut list => {
                let mut v = ::std::vec::Vec::new();
                while let Self::${more}(b, rest) = list { v.push(b); list = *rest; }
                v
            }
        }
    }

    pub fn open(self) -> Self {
        match self {
            Self::Flat(mut v) if !v.is_empty() => {
                let head = v.remove(0);
                Self::${more}(head, ::std::boxed::Box::new(Self::Flat(v)))
            }
            Self::Flat(_) => Self::${none},
            list => list,
        }
    }
}`;
  }

  /** What the kernel calls instead of this constructor. Neither takes a box. */
  maker(adt: IrAdt, ctor: string): string {
    return adt.ctors[0]!.shortName === ctor ? "leaf" : "node";
  }

  /** The steps between the flat form and the tree, to go after the type. `item` is the Rust type of an item. */
  operations(adt: IrAdt, item: string): string {
    const [leaf, node] = adt.ctors.map((c) => c.shortName);
    return `impl ${adt.shortName} {
    pub fn leaf(item: ${item}) -> Self { Self::Flat(::std::vec![item]) }

    /// Two perfect halves of one length are a perfect tree. Any other two stay a node.
    pub fn node(xs: Self, ys: Self) -> Self {
        match (xs, ys) {
            (Self::Flat(mut xs), Self::Flat(ys)) if xs.len() == ys.len() => {
                xs.extend(ys);
                Self::Flat(xs)
            }
            (xs, ys) => Self::${node}(::std::boxed::Box::new(xs), ::std::boxed::Box::new(ys)),
        }
    }

    /// The constructor that the tree has at its root.
    pub fn open(self) -> Self {
        match self {
            Self::Flat(mut xs) if xs.len() > 1 => {
                let ys = xs.split_off(xs.len() / 2);
                Self::${node}(::std::boxed::Box::new(Self::Flat(xs)), ::std::boxed::Box::new(Self::Flat(ys)))
            }
            Self::Flat(mut xs) => Self::${leaf}(xs.pop().unwrap()),
            tree => tree,
        }
    }
}`;
  }

  /** The body of a function of Base, after its path for the flat form. Any other body comes back as it is. */
  body(def: IrDef, body: string): string {
    const store = this.ir.cellStore;
    if (store) {
      if (def.shortName === store.allocate) {
        const [block, cells] = def.params.map((p) => p.rustName);
        const ret = def.returnType.kind === "Adt" ? this.ir.adtByName.get(def.returnType.name) : undefined;
        const fields = ret?.ctors[0]?.fields;
        if (ret && fields?.length === 2) {
          return `{ let mut b2r_v = ${cells}.into_vec(); let b2r_i = b2r_v.len() as u64; b2r_v.push(${block}); ${ret.shortName} { ${fields[0]!.rustName}: b2r_i, ${fields[1]!.rustName}: ${store.cells}::Flat(b2r_v) } }`;
        }
      } else if (def.shortName === store.take) {
        const [index, cells] = def.params.map((p) => p.rustName);
        const ret = def.returnType.kind === "Adt" ? this.ir.adtByName.get(def.returnType.name) : undefined;
        const fields = ret?.ctors[0]?.fields;
        if (ret && fields?.length === 2) {
          return `{ let mut b2r_v = ${cells}.into_vec(); let b2r_b = b2r_v.remove(${index} as usize); ${ret.shortName} { ${fields[0]!.rustName}: b2r_b, ${fields[1]!.rustName}: ${store.cells}::Flat(b2r_v) } }`;
        }
      } else if (def.shortName === store.put) {
        const [index, block, cells] = def.params.map((p) => p.rustName);
        return `{ let mut b2r_v = ${cells}.into_vec(); b2r_v.insert(${index} as usize, ${block}); ${store.cells}::Flat(b2r_v) }`;
      }
    }
    if (this.direct && (def.shortName === "U32.min" || def.shortName === "U32.max")
      && def.params.length === 2 && def.params.every((p) => p.type.kind === "U32") && def.returnType.kind === "U32") {
      const [a, b] = def.params.map((p) => p.rustName);
      return def.shortName === "U32.min" ? `${a}.min(${b})` : `${a}.max(${b})`;
    }
    const operation = this.direct ? DIRECT.exec(def.shortName)?.[1] : undefined;
    const held = operation === "new" ? def.returnType : def.params[0]?.type;
    const name = held?.kind === "Adt" ? held.name : "";
    const item = this.items.get(name);
    if (!operation || !item) return body;
    const array: IrType = { kind: "Adt", name };
    const takes = (...types: IrType[]) => types.length === def.params.length && types.every((t, n) => same(t, def.params[n]!.type));
    /** The answer with the array first, if the function returns such a pair. */
    const pair = (second: IrType) => {
      const adt = def.returnType.kind === "Adt" ? this.ir.adtByName.get(def.returnType.name) : undefined;
      const fields = adt?.kind === "struct" ? adt.ctors[0]!.fields : [];
      if (!adt || fields.length !== 2 || !same(fields[0]!.type, array) || !same(fields[1]!.type, second)) return;
      return (first: string, value: string) => `${adt.shortName} { ${fields[0]!.rustName}: ${first}, ${fields[1]!.rustName}: ${value} }`;
    };
    const [a, i, v] = def.params.map((p) => p.rustName);
    const flat = `${name}::Flat(b2r_items)`;
    // The tree code finds the size on the left spine and masks the index with it.
    const at = `let b2r_at = (${i} & (b2r_items.len() as u32).wrapping_sub(1)) as usize;`;
    const path = (steps: readonly string[], answer: string | undefined) => answer === undefined ? body : `match ${a} {
        ${name}::Flat(mut b2r_items) => {
${[...steps, answer].map((line) => `            ${line}`).join("\n")}
        },
        ${a} => ${body.replaceAll("\n", "\n        ")},
    }`;
    switch (operation) {
      case "new": {
        if (!takes({ kind: "Nat" }, item) || !same(def.returnType, array)) return body;
        const [depth, value] = [a, i];
        // The tree would need as much room and more, so what does not fit stops here as it does there.
        return `{
        let b2r_length = <u32 as ::core::convert::TryFrom<_>>::try_from(${depth}).ok().and_then(|depth| 1usize.checked_shl(depth)).expect("an Array of 2^d items does not fit");
        ${name}::Flat(::std::vec![${value}; b2r_length])
    }`;
      }
      case "size":
        return takes(array) ? path(["let b2r_size = b2r_items.len() as u32;"], pair({ kind: "U32" })?.(flat, "b2r_size")) : body;
      case "swap":
        if (!takes(array, { kind: "U32" }, item)) return body;
        return path([at, `let b2r_old = ::std::mem::replace(&mut b2r_items[b2r_at], ${v});`], pair(item)?.(flat, "b2r_old"));
      case "set":
        if (!takes(array, { kind: "U32" }, item) || !same(def.returnType, array)) return body;
        return path([at, `b2r_items[b2r_at] = ${v};`], flat);
      case "get": case "get_unchecked":
        return takes(array, { kind: "U32" }) ? path([at, "let b2r_old = b2r_items[b2r_at].clone();"], pair(item)?.(flat, "b2r_old")) : body;
      case "clone":
        return takes(array) ? path([], pair(array)?.(`${name}::Flat(b2r_items.clone())`, flat)) : body;
      default:
        return body;
    }
  }

  /** The edge to wasm-host.js for these types, which sends and reads the tree. For the crate root. */
  wire(adts: readonly IrAdt[]): string {
    const impls = adts.filter((adt) => this.has(adt.shortName)).map((adt) => {
      const [leaf, node] = adt.ctors.map((c) => c.shortName);
      return `
impl Wire for kernel::${adt.shortName} {
    fn get(r: &mut Words) -> Self {
        let links = u32::get(r);
        let mut x = match u32::get(r) { 0 => Self::leaf(Wire::get(r)), _ => unreachable!() };
        for _ in 0..links { x = match u32::get(r) { 1 => Self::node(Wire::get(r), x), _ => unreachable!() }; }
        x
    }
    fn put(self, w: &mut Vec<u32>) {
        let mut x = self;
        loop { x = match x {
            Self::Flat(items) => { let length = items.len(); return put_items(&mut items.into_iter(), length, w); }
            Self::${leaf}(f0) => { w.push(0); f0.put(w); return; }
            Self::${node}(f0, f1) => { w.push(1); f0.put(w); *f1 }
        } }
    }
}
`;
    });
    return impls.length ? WIRE_ITEMS + impls.join("") : "";
  }
}

/** How the WebAssembly crate holds the arrays of this program, if it has any that can be flat. */
export function flatArrays(bundle: LoadedBendBundle, ir: IrModule): FlatArrays | undefined {
  const lookalike = Object.keys(bundle.book.tlds).some((name) => !bundle.baseNames.has(name) && LOOKALIKE.test(name));
  const flat = new FlatArrays(ir, !lookalike);
  return flat.any ? flat : undefined;
}
