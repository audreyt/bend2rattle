// A call marked with `!` in a program that shares arrays. There an array is the number
// of a block in a list of cells, and two names of one array have the same number.
//
// The GPU gets each block that the arguments name once, so the two names stay one array
// there too. Afterwards the blocks go back to their own places, where whoever else holds
// the number finds them, and an array that the GPU made becomes a new block at the end.
import type { IrAdt, IrDef, IrModule, IrType } from "./ir.ts";
import { rust } from "./wasm_flat.ts";

export interface SharedTarget {
  /** The function as Bend has it, with arrays in its signature. */
  readonly def: IrDef;
  /** What the kernel calls: the same with numbers, and the cells as its last argument. */
  readonly worker: IrDef;
}

const adtOf = (type: IrType | undefined, ir: IrModule): IrAdt => {
  const adt = type?.kind === "Adt" ? ir.adtByName.get(type.name) : undefined;
  if (!adt) throw new Error(`no datatype for ${type?.kind}`);
  return adt;
};

export class Shelf {
  private readonly cells: IrAdt;
  private readonly block: IrType;
  private readonly arrays = new Map<string, IrAdt>();
  private readonly codecs = new Map<string, string>();

  constructor(private readonly ir: IrModule, targets: readonly SharedTarget[]) {
    this.cells = adtOf(targets[0]?.worker.params.at(-1)?.type, ir);
    const block = this.cells.ctors[1]?.fields[0]?.type;
    if (!block) throw new Error("cells without a block");
    this.block = block;
  }

  private holds(type: IrType, seen = new Set<string>()): boolean {
    if (type.kind !== "Adt" || seen.has(type.name)) return false;
    seen.add(type.name);
    const adt = adtOf(type, this.ir);
    return adt.fullName === "Array" || adt.ctors.some((c) => c.fields.some((f) => this.holds(f.type, seen)));
  }

  /** Rust that lays the value at `x`, a reference, out in `w`. `type` is Bend's, `inner` has numbers for the arrays. */
  private lay(type: IrType, inner: IrType, x: string): string {
    if (!this.holds(type)) return `${x}.clone().lay(w, &mut Vec::new())`;
    const adt = adtOf(type, this.ir);
    if (adt.fullName === "Array") {
      this.arrays.set(adt.shortName, adt);
      return `shelf.lay_${adt.shortName}(*${x} as usize, w)`;
    }
    this.codec(adt, adtOf(inner, this.ir));
    return `lay_in_${adt.shortName}(${x}, shelf, w)`;
  }

  /** Rust that reads such a value from the words `w`. */
  private pick(type: IrType, inner: IrType, w: string): string {
    if (!this.holds(type)) return `Flat::pick(${w}, &[])`;
    const adt = adtOf(type, this.ir);
    if (adt.fullName === "Array") {
      this.arrays.set(adt.shortName, adt);
      return `shelf.pick_${adt.shortName}(${w}) as u64`;
    }
    this.codec(adt, adtOf(inner, this.ir));
    return `pick_in_${adt.shortName}(${w}, shelf)`;
  }

  private codec(adt: IrAdt, inner: IrAdt): void {
    if (this.codecs.has(adt.shortName)) return;
    this.codecs.set(adt.shortName, "");
    const tagged = adt.ctors.length > 1;
    const name = `kernel::${inner.shortName}`;
    const shape = (i: number, values: readonly string[]) => {
      const c = inner.ctors[i]!;
      if (inner.kind === "struct") return `${name} { ${c.fields.map((f, n) => `${f.rustName}: ${values[n]}`).join(", ")} }`;
      return values.length ? `${name}::${c.shortName}(${values.join(", ")})` : `${name}::${c.shortName}`;
    };
    const lays = adt.ctors.map((c, i) => {
      const fits = c.fields.map((f, n) => `fits &= ${this.lay(f.type, inner.ctors[i]!.fields[n]!.type, `f${n}`)}; `).join("");
      return `        ${shape(i, c.fields.map((_, n) => `f${n}`))} => { ${tagged ? `w.push(${i}); ` : ""}${fits}}`;
    });
    const picks = adt.ctors.map((c, i) => {
      const values = c.fields.map((f, n) => {
        const from = [tagged ? "1" : "0", ...c.fields.slice(0, n).map((g) => `<${rust(g.type)} as Flat>::WORDS`)].join(" + ");
        return this.pick(f.type, inner.ctors[i]!.fields[n]!.type, `&w[${from}..]`);
      });
      return `        ${i === adt.ctors.length - 1 ? "_" : i} => ${shape(i, values)},`;
    });
    this.codecs.set(adt.shortName, `
fn lay_in_${adt.shortName}(x: &${name}, shelf: &mut Shelf, w: &mut Vec<u32>) -> bool {
    let end = w.len() + <kernel::${adt.shortName} as Flat>::WORDS;
    let mut fits = true;
    match x {
${lays.join("\n")}
    }
    w.resize(end, 0);
    fits
}

fn pick_in_${adt.shortName}(w: &[u32], shelf: &mut Shelf) -> ${name} {
    match ${tagged ? "w[0]" : "0"} {
${picks.join("\n")}
    }
}
`);
  }

  /** The pattern of a block that holds this type of array. */
  private held(array: IrAdt, x: string): string {
    if (this.block.kind === "Adt" && this.block.name === array.shortName) return `kernel::${array.shortName}::Flat(${x})`;
    const sum = adtOf(this.block, this.ir);
    const ctor = sum.ctors.find((c) => c.fields[0]?.type.kind === "Adt" && c.fields[0].type.name === array.shortName);
    if (!ctor) throw new Error(`no block for ${array.shortName}`);
    return `kernel::${sum.shortName}::${ctor.shortName}(kernel::${array.shortName}::Flat(${x}))`;
  }

  private onShelf(array: IrAdt): string {
    const name = array.shortName;
    const make = this.held(array, "items");
    return `
impl Shelf {
    /// The place of a block in the heap. A block named twice is there once.
    fn lay_${name}(&mut self, number: usize, w: &mut Vec<u32>) -> bool {
        if let Some(place) = self.places.iter().find(|p| p.number == number) {
            w.extend([place.from, place.log2]);
            return true;
        }
        let Some(${this.held(array, "items")}) = self.cells.get(number) else { return false };
        let (from, log2) = (self.heap.len() as u32, items.len().trailing_zeros());
        let mut fits = true;
        for x in items { fits &= x.clone().lay(&mut self.heap, &mut Vec::new()); }
        self.places.push(Place { number, from, log2, back: Self::back_${name} });
        w.extend([from, log2]);
        fits
    }

    fn back_${name}(words: &[u32]) -> ${rust(this.block)} {
        let items = words.iter().map(|x| Flat::pick(&[*x], &[])).collect();
        ${make}
    }

    fn pick_${name}(&mut self, w: &[u32]) -> usize {
        let (from, log2) = (w[0], w[1]);
        if let Some(place) = self.places.iter().find(|p| p.from == from && p.log2 == log2) { return place.number; }
        let number = self.cells.len();
        self.cells.push(Self::back_${name}(&self.heap[from as usize..from as usize + (1 << log2)]));
        self.places.push(Place { number, from, log2, back: Self::back_${name} });
        number
    }
}
`;
  }

  /** The functions for \`crate::bang\`. Each has the name of the worker. \`kernels\` are their numbers. */
  calls(targets: readonly SharedTarget[], kernels: readonly number[]): string {
    return targets.map(({ def, worker }, n) => {
      const kernel = kernels[n]!;
      const own = (t: IrType) => rust(t).replace("kernel::", "super::kernel::");
      const [answer] = adtOf(worker.returnType, this.ir).ctors[0]!.fields;
      const fields = adtOf(worker.returnType, this.ir).ctors[0]!.fields.map((f) => f.rustName);
      const inputs = worker.params.slice(0, -1);
      const lays = inputs.map((p, i) => this.lay(def.params[i]!.type, p.type, `&a${i}`)).map((lay) => `fits &= ${lay}; `).join("");
      // A pattern takes the reference apart. A plain name is one already.
      return `
pub fn ${worker.rustName}(${worker.params.map((p, i) => `a${i}: ${rust(p.type)}`).join(", ")}) -> ${rust(worker.returnType)} {
    let cells = a${inputs.length};
    if wants(${kernel}) == 0 { return kernel::${worker.rustName}(${[...inputs.map((_, i) => `a${i}`), "cells"].join(", ")}); }
    let shelf = &mut Shelf::new(cells);
    let w = &mut Vec::new();
    let mut fits = true;
    ${lays.replaceAll("*&", "")}
    if !fits { unfit(${kernel}); }
    if !fits || !shelf.ask(${kernel}, w, <${rust(def.returnType)} as Flat>::WORDS) {
        return kernel::${worker.rustName}(${[...inputs.map((_, i) => `a${i}`), "shelf.cells()"].join(", ")});
    }
    let w = &std::mem::take(&mut shelf.answer);
    let value = ${this.pick(def.returnType, answer!.type, "w")};
    ${rust(worker.returnType)} { ${fields[0]}: value, ${fields[1]}: shelf.cells() }
}
`;
    }).join("");
  }

  /** The type that the functions use. Ask for it after them. */
  rust(): string {
    const [none, more] = this.cells.ctors.map((c) => `kernel::${this.cells.shortName}::${c.shortName}`);
    return `
struct Place { number: usize, from: u32, log2: u32, back: fn(&[u32]) -> ${rust(this.block)} }

/// The blocks of the program, and where those that the GPU sees are in its heap.
struct Shelf { cells: Vec<${rust(this.block)}>, heap: Vec<u32>, places: Vec<Place>, answer: Vec<u32> }

impl Shelf {
    fn new(mut list: kernel::${this.cells.shortName}) -> Self {
        let mut cells = Vec::new();
        while let ${more}(block, rest) = list {
            cells.push(block);
            list = *rest;
        }
        Shelf { cells, heap: Vec::new(), places: Vec::new(), answer: Vec::new() }
    }

    /// False if the call has to run here. Otherwise the blocks are as the GPU left them.
    fn ask(&mut self, kernel: u32, args: &[u32], answer: usize) -> bool {
        let length = bang(kernel, args.as_ptr(), args.len(), self.heap.as_ptr(), self.heap.len());
        if length < 0 { return false; }
        let mut words = WORDS.take();
        assert!(words.len() == length as usize && words.len() >= answer);
        self.heap = words.split_off(answer);
        self.answer = words;
        for p in &self.places {
            self.cells[p.number] = (p.back)(&self.heap[p.from as usize..p.from as usize + (1 << p.log2)]);
        }
        true
    }

    fn cells(&mut self) -> kernel::${this.cells.shortName} {
        std::mem::take(&mut self.cells).into_iter().rev().fold(${none}, |rest, block| ${more}(block, Box::new(rest)))
    }
}
${[...this.arrays.values()].map((adt) => this.onShelf(adt)).join("")}${[...this.codecs.values()].join("")}`;
  }
}
