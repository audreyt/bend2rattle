// How a value lies in 32-bit words between wasm and the GPU. A kernel keeps every
// value this way too: a name stands for as many words as its type is wide.
import type { IrAdt, IrModule, IrType } from "./ir.ts";

/** WGSL allows at most 255 parameters on a function. Above that, a flat function takes one array of words. */
export const MAX_PARAMS = 255;
/** Tint rejects any fixed-size array or private value wider than 32,768 bytes (8,192 u32 words). */
export const MAX_ARRAY = 8192;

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

export class Layout {
  /** A value with an array came by, so the kernel needs the heap. */
  heap = false;
  private readonly widths = new Map<string, number>();
  private readonly arrays = new Map<string, boolean>();
  private readonly open = new Set<string>();

  constructor(readonly ir: IrModule) {}

  adt(name: string): IrAdt {
    return this.ir.adtByName.get(name) ?? refuse(`it has a value of the unknown type ${name}`);
  }

  isArray(name: string): boolean {
    return this.adt(name).fullName === "Array";
  }

  /** Whether a value of `type` holds any array, directly or inside a constructor. */
  hasArray(type: IrType): boolean {
    if (type.kind !== "Adt") return false;
    const known = this.arrays.get(type.name);
    if (known !== undefined) return known;
    const adt = this.adt(type.name);
    if (adt.fullName === "Array") {
      this.arrays.set(type.name, true);
      return true;
    }
    this.arrays.set(type.name, false);
    const found = adt.ctors.some((c) => c.fields.some((f) => this.hasArray(f.type)));
    this.arrays.set(type.name, found);
    return found;
  }

  width(type: IrType): number {
    switch (type.kind) {
      case "Bool": case "Nat": case "U32": case "Char": case "F32": return 1;
      case "Adt": return this.adtWidth(type.name);
      default: return refuse(`it has a ${type.kind}, which has no fixed size`);
    }
  }

  private adtWidth(name: string): number {
    const known = this.widths.get(name);
    if (known !== undefined) return known;
    if (this.open.has(name)) refuse(`it has a value of the recursive type ${name}`);
    const adt = this.adt(name);
    if (adt.given) refuse("it takes or returns a function");
    if (adt.handle) refuse(`it has a ${adt.fullName}, which only a host can make`);
    if (adt.union) refuse("it has a type that depends on a value");
    if (adt.empty) refuse(`it has a value of ${adt.fullName}, and there is none`);
    this.open.add(name);
    const width = adt.fullName === "Array" ? this.handle(adt) : this.fields(adt);
    this.open.delete(name);
    this.widths.set(name, width);
    return width;
  }

  /** An array is where its items start in the heap, and the logarithm of how many there are. */
  private handle(adt: IrAdt): number {
    const item = adt.ctors[0]?.fields[0]?.type;
    if (!item || this.width(item) !== 1) refuse(`it has an ${adt.shortName}, whose items are wider than one word`);
    this.heap = true;
    return 2;
  }

  private fields(adt: IrAdt): number {
    const widest = Math.max(0, ...adt.ctors.map((c) => c.fields.reduce((sum, f) => sum + this.width(f.type), 0)));
    const width = adt.ctors.length > 1 ? 1 + widest : widest;
    if (width > MAX_ARRAY) refuse(`it has a ${adt.shortName} of ${width} words, more than the ${MAX_ARRAY} that a GPU value can hold`);
    return width;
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
