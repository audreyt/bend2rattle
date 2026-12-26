// How a value lies in 32-bit words between wasm and the GPU. A kernel keeps every
// value this way too: a name stands for as many words as its type is wide. Values of
// a recursive type live in the heap and are carried as a one-word index (or with bit
// 31 set for a constructor that holds no words).
import { components } from "./graph.ts";
import type { IrAdt, IrModule, IrType } from "./ir.ts";

/** WGSL allows at most 255 parameters on a function. Above that, a flat function takes one array of words. */
export const MAX_PARAMS = 255;
/** Tint rejects any fixed-size array or private value wider than 32,768 bytes (8,192 u32 words). */
export const MAX_ARRAY = 8192;
/** Bit 31 marks a constructor of a recursive type that needs no heap words. */
export const IMM_BIT = 0x80000000;

/** Why a function is no kernel. The message goes on from "it does not run on the GPU:". */
export class Refused extends Error {}

export function refuse(reason: string): never {
  throw new Refused(reason);
}

export interface CtorLayout {
  /** The first word of a type with several constructors. */
  readonly tag: number | undefined;
  /** All the words of the type, the padding too. */
  readonly width: number;
  /** Where each field starts, after the tag. */
  readonly fields: readonly { readonly at: number; readonly width: number }[];
}

export interface RecCtor {
  readonly index: number;
  readonly shortName: string;
  /** Words of fields (excluding any leading tag word). Zero means an immediate `IMM_BIT | index`. */
  readonly payload: number;
  /** Words allocated in the heap (0 for nullary; payload + (tagged ? 1 : 0) otherwise). */
  readonly nodeWords: number;
  /** Where each field starts inside the heap node, relative to its index. */
  readonly fields: readonly { readonly at: number; readonly width: number }[];
}

export interface RecLayout {
  /** Whether a heap node begins with a tag word (more than one constructor holds words). */
  readonly tagged: boolean;
  /** Whether at least one constructor is an immediate with bit 31 set. */
  readonly hasNullary: boolean;
  /** When untagged, the constructor index of the single heap-allocated constructor. */
  readonly onlyHeapCtor: number | undefined;
  readonly ctors: readonly RecCtor[];
}

/** The ADTs of `ir` that belong to a recursive cycle, excluding `Array` (which has its own handle). */
export function recursiveAdts(ir: IrModule): Set<string> {
  const uses = (name: string): string[] => {
    const adt = ir.adtByName.get(name);
    if (!adt) return [];
    return adt.ctors.flatMap((c) => c.fields.flatMap((f) => (f.type.kind === "Adt" ? [f.type.name] : [])));
  };
  const found = new Set<string>();
  for (const group of components(ir.adts.map((a) => a.shortName), uses)) {
    if (group.some((n) => uses(n).some((u) => group.includes(u)))) {
      for (const n of group) if (ir.adtByName.get(n)!.fullName !== "Array") found.add(n);
    }
  }
  return found;
}

export class Layout {
  /** A value with an array or a recursive type came by, so the kernel needs the heap. */
  heap = false;
  /** A value with an array came by, so the kernel needs array helpers and race checks. */
  arrays = false;
  /** A recursive type came by, so the kernel needs heap node allocation. */
  nodes = false;
  readonly recursive: ReadonlySet<string>;
  private readonly widths = new Map<string, number>();
  private readonly recs = new Map<string, RecLayout>();
  private readonly open = new Set<string>();

  constructor(readonly ir: IrModule) {
    this.recursive = recursiveAdts(ir);
  }

  adt(name: string): IrAdt {
    return this.ir.adtByName.get(name) ?? refuse(`it has a value of the unknown type ${name}`);
  }

  isArray(name: string): boolean {
    return this.adt(name).fullName === "Array";
  }

  isRecursive(name: string): boolean {
    return this.recursive.has(name);
  }

  /** Whether a value of `type` holds any array, directly or inside a constructor. */
  hasArray(type: IrType, seen = new Set<string>()): boolean {
    if (type.kind !== "Adt" || seen.has(type.name)) return false;
    seen.add(type.name);
    const adt = this.adt(type.name);
    return adt.fullName === "Array" || adt.ctors.some((c) => c.fields.some((f) => this.hasArray(f.type, seen)));
  }

  /** Whether a value of `type` points into the heap (an array or a recursive type). */
  hasHeap(type: IrType, seen = new Set<string>()): boolean {
    if (type.kind !== "Adt" || seen.has(type.name)) return false;
    seen.add(type.name);
    const adt = this.adt(type.name);
    return adt.fullName === "Array" || this.recursive.has(type.name)
      || adt.ctors.some((c) => c.fields.some((f) => this.hasHeap(f.type, seen)));
  }

  width(type: IrType): number {
    switch (type.kind) {
      case "Bool": case "U32": case "Char": case "F32": return 1;
      case "Nat": return 2;
      case "Adt": return this.adtWidth(type.name);
      default: return refuse(`it has a ${type.kind}, which has no fixed size`);
    }
  }

  private adtWidth(name: string): number {
    const known = this.widths.get(name);
    if (known !== undefined) return known;
    if (this.open.has(name)) refuse(`it has a value of the recursive type ${name}`);
    const adt = this.adt(name);
    if (adt.given && (adt.given.io || adt.given.program || (adt.handle && adt.ctors.length <= 1))) {
      refuse("it takes or returns a function");
    }
    if (adt.handle && !adt.given) refuse(`it has a ${adt.fullName}, which only a host can make`);
    if (adt.empty) refuse(`it has a value of ${adt.fullName}, and there is none`);
    if (this.recursive.has(name)) {
      this.widths.set(name, 1);
      this.nodes = true;
      this.heap = true;
      try {
        this.rec(name);
      } catch (cause) {
        this.widths.delete(name);
        throw cause;
      }
      return 1;
    }
    this.open.add(name);
    try {
      const width = adt.fullName === "Array" ? this.handle(adt) : this.fields(adt);
      this.widths.set(name, width);
      return width;
    } finally {
      this.open.delete(name);
    }
  }

  /** An array is where its items start in the heap, and the logarithm of how many there are. */
  private handle(adt: IrAdt): number {
    const item = adt.ctors[0]?.fields[0]?.type;
    if (!item || this.width(item) !== 1) refuse(`it has an ${adt.shortName}, whose items are wider than one word`);
    if (this.hasArray(item)) refuse(`it has an ${adt.shortName}, whose items hold another array`);
    this.arrays = true;
    this.heap = true;
    return 2;
  }

  private fields(adt: IrAdt): number {
    const widest = Math.max(0, ...adt.ctors.map((c) => c.fields.reduce((sum, f) => sum + this.width(f.type), 0)));
    const width = adt.ctors.length > 1 ? 1 + widest : widest;
    if (width > MAX_ARRAY) refuse(`it has a ${adt.shortName} of ${width} words, more than the ${MAX_ARRAY} that a GPU value can hold`);
    return width;
  }

  rec(name: string): RecLayout {
    const known = this.recs.get(name);
    if (known) return known;
    this.adtWidth(name);
    const adt = this.adt(name);
    const payloads = adt.ctors.map((c) => c.fields.reduce((sum, f) => sum + this.width(f.type), 0));
    const nonNullary = payloads.filter((p) => p > 0).length;
    const tagged = nonNullary > 1;
    const hasNullary = payloads.some((p) => p === 0);
    const onlyHeapCtor = !tagged && nonNullary === 1 ? payloads.findIndex((p) => p > 0) : undefined;
    const ctors = adt.ctors.map((c, index): RecCtor => {
      const payload = payloads[index]!;
      let at = tagged ? 1 : 0;
      const fields = c.fields.map((f) => {
        const width = this.width(f.type);
        const field = { at, width };
        at += width;
        return field;
      });
      const nodeWords = payload === 0 ? 0 : (tagged ? 1 : 0) + payload;
      if (nodeWords > MAX_ARRAY) refuse(`it has a ${adt.shortName} of ${nodeWords} words, more than the ${MAX_ARRAY} that a GPU value can hold`);
      return { index, shortName: c.shortName, payload, nodeWords, fields };
    });
    const layout: RecLayout = { tagged, hasNullary, onlyHeapCtor, ctors };
    this.recs.set(name, layout);
    return layout;
  }

  ctor(adtName: string, ctorName: string): CtorLayout {
    const adt = this.adt(adtName);
    const width = this.adtWidth(adtName);
    const index = adt.ctors.findIndex((c) => c.shortName === ctorName);
    const ctor = adt.ctors[index] ?? refuse(`it has the unknown constructor ${ctorName}`);
    const tagged = adt.ctors.length > 1;
    let at = tagged ? 1 : 0;
    const fields = ctor.fields.map((f) => {
      const field = { at, width: this.width(f.type) };
      at += field.width;
      return field;
    });
    return { tag: tagged ? index : undefined, width, fields };
  }
}
