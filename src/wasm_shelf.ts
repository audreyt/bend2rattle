// A call marked with `!` in a program that shares arrays. There an array is the number
// of a block in a list of cells, and two names of one array have the same number.
//
// The GPU gets each block that the arguments name once, so the two names stay one array
// there too. Afterwards the blocks go back to their own places, where whoever else holds
// the number finds them, and an array that the GPU made becomes a new block at the end.
import { IMM_BIT, type Layout } from "./gpu_layout.ts";
import type { IrAdt, IrDef, IrModule, IrType } from "./ir.ts";
import { childField } from "./recursive.ts";
import { own, recTagExpr, rust } from "./wasm_flat.ts";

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

  constructor(private readonly ir: IrModule, targets: readonly SharedTarget[], private readonly layout: Layout) {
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
  private lay(type: IrType, inner: IrType, x: string, target = "w"): string {
    if (!this.holds(type)) return `(${x}).lay(${target}, &mut shelf.heap)`;
    const adt = adtOf(type, this.ir);
    if (adt.fullName === "Array") {
      this.arrays.set(adt.shortName, adt);
      return `shelf.lay_${adt.shortName}(*${x} as usize, ${target})`;
    }
    this.codec(adt, adtOf(inner, this.ir));
    return `crate::lay_in_${adt.shortName}(${x}, shelf, ${target})`;
  }

  /** Rust that reads such a value from the words `w`. */
  private pick(type: IrType, inner: IrType, w: string): string {
    if (!this.holds(type)) return `crate::Flat::pick(${w}, &shelf.heap)`;
    const adt = adtOf(type, this.ir);
    if (adt.fullName === "Array") {
      this.arrays.set(adt.shortName, adt);
      return `shelf.pick_${adt.shortName}(${w}) as u64`;
    }
    this.codec(adt, adtOf(inner, this.ir));
    return `crate::pick_in_${adt.shortName}(${w}, shelf)`;
  }

  private codec(adt: IrAdt, inner: IrAdt): void {
    if (this.codecs.has(adt.shortName)) return;
    this.codecs.set(adt.shortName, "");
    const name = `kernel::${inner.shortName}`;
    const shape = (i: number, values: readonly string[]) => {
      const c = inner.ctors[i]!;
      if (inner.kind === "struct") return `${name} { ${c.fields.map((f, n) => `${f.rustName}: ${values[n]}`).join(", ")} }`;
      return values.length ? `${name}::${c.shortName}(${values.join(", ")})` : `${name}::${c.shortName}`;
    };
    if (this.layout.isRecursive(adt.shortName)) {
      const rec = this.layout.rec(adt.shortName);
      const lays = adt.ctors.map((c, i) => {
        const rc = rec.ctors[i]!;
        const pat = shape(i, c.fields.map((_, n) => `f${n}`));
        if (i === 0 && adt.given && adt.handle) return `        ${pat} => return false,`;
        if (rc.payload === 0) return `        ${pat} => { w.push(${(IMM_BIT | i) >>> 0}u32); true }`;
        const stores = c.fields.map((f, n) => {
          const { at, width } = rc.fields[n]!;
          const innerField = inner.ctors[i]!.fields[n]!;
          const ref = childField(inner, innerField, this.ir.trees) && this.holds(f.type) ? `&**f${n}` : `f${n}`;
          const put = `fw.clear(); if !${this.lay(f.type, innerField.type, ref, "&mut fw")} { return false; } `;
          return width === 0 ? put : `${put}shelf.heap[ptr + ${at}..ptr + ${at + width}].copy_from_slice(&fw); `;
        }).join("");
        const tagStore = rec.tagged ? `shelf.heap[ptr] = ${i}; ` : "";
        return `        ${pat} => { let ptr = shelf.heap.len(); if ptr >= ${IMM_BIT}usize || ${rc.nodeWords}usize > ${IMM_BIT}usize - ptr { return false; } shelf.heap.resize(ptr + ${rc.nodeWords}, 0); ${tagStore}let mut fw: Vec<u32> = Vec::new(); ${stores}w.push(ptr as u32); true }`;
      });
      const picks = adt.ctors.map((c, i) => {
        const rc = rec.ctors[i]!;
        if (rc.payload === 0) {
          const empty = c.fields.map((f, n) => {
            const innerField = inner.ctors[i]!.fields[n]!;
            const picked = this.pick(f.type, innerField.type, "&[]");
            return childField(inner, innerField, this.ir.trees) ? `Box::new(${picked})` : picked;
          });
          return `        ${i} => ${shape(i, empty)},`;
        }
        const values = c.fields.map((f, n) => {
          const innerField = inner.ctors[i]!.fields[n]!;
          const picked = this.pick(f.type, innerField.type, `&node[${rc.fields[n]!.at}..]`);
          return childField(inner, innerField, this.ir.trees) ? `Box::new(${picked})` : picked;
        });
        return `        ${i} => { let ptr = word as usize; let node: [u32; ${rc.nodeWords}] = shelf.heap[ptr..ptr + ${rc.nodeWords}].try_into().unwrap(); ${shape(i, values)} }`;
      });
      this.codecs.set(adt.shortName, `
fn lay_in_${adt.shortName}(x: &${name}, shelf: &mut Shelf, w: &mut Vec<u32>) -> bool {
    match x {
${lays.join("\n")}
    }
}

fn pick_in_${adt.shortName}(w: &[u32], shelf: &mut Shelf) -> ${name} {
    let word = w[0];
    let tag = ${recTagExpr(rec, "word", "shelf.heap")};
    match tag {
${picks.join("\n")}
        _ => unreachable!(),
    }
}
`);
      return;
    }
    const tagged = adt.ctors.length > 1;
    const lays = adt.ctors.map((c, i) => {
      if (i === 0 && adt.given && adt.handle) return `        ${shape(i, c.fields.map(() => "_"))} => return false,`;
      const fits = c.fields.map((f, n) => `if !${this.lay(f.type, inner.ctors[i]!.fields[n]!.type, `f${n}`)} { return false; } `).join("");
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
    match x {
${lays.join("\n")}
    }
    w.resize(end, 0);
    true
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
        let (from, log2) = (self.heap.len(), items.len().trailing_zeros());
        if from >= ${IMM_BIT}usize || items.len() > ${IMM_BIT}usize - from { return false; }
        self.heap.resize(from + items.len(), 0);
        let mut slot = Vec::with_capacity(1);
        for (i, x) in items.iter().enumerate() {
            slot.clear();
            if !x.lay(&mut slot, &mut self.heap) { return false; }
            self.heap[from + i] = slot[0];
        }
        self.places.push(Place { number, from: from as u32, log2, back: Self::back_${name} });
        w.extend([from as u32, log2]);
        true
    }

    fn back_${name}(words: &[u32], heap: &[u32]) -> ${rust(this.block)} {
        let items = words.iter().map(|x| Flat::pick(&[*x], heap)).collect();
        ${make}
    }

    fn pick_${name}(&mut self, w: &[u32]) -> usize {
        let (from, log2) = (w[0], w[1]);
        if let Some(place) = self.places.iter().find(|p| p.from == from && p.log2 == log2) { return place.number; }
        let number = self.cells.len();
        self.cells.push(Self::back_${name}(&self.heap[from as usize..from as usize + (1 << log2)], &self.heap));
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
      const [answer] = adtOf(worker.returnType, this.ir).ctors[0]!.fields;
      const fields = adtOf(worker.returnType, this.ir).ctors[0]!.fields.map((f) => f.rustName);
      const inputs = worker.params.slice(0, -1);
      const lays = inputs.map((p, i) => this.lay(def.params[i]!.type, p.type, `&a${i}`)).map((lay) => `fits = fits && ${lay}; `).join("");
      // A pattern takes the reference apart. A plain name is one already.
      return `
pub fn ${worker.rustName}(${worker.params.map((p, i) => `a${i}: ${own(p.type)}`).join(", ")}) -> ${own(worker.returnType)} {
    let cells = a${inputs.length};
    if super::wants(${kernel}) == 0 { return super::kernel::${worker.rustName}(${[...inputs.map((_, i) => `a${i}`), "cells"].join(", ")}); }
    let shelf = &mut super::Shelf::new(cells);
    let w = &mut Vec::new();
    let mut fits = true;
    ${lays.replaceAll("*&", "")}
    if !fits { super::unfit(${kernel}); }
    if !fits || !shelf.ask(${kernel}, w, <${own(def.returnType)} as super::Flat>::WORDS) {
        return super::kernel::${worker.rustName}(${[...inputs.map((_, i) => `a${i}`), "shelf.cells()"].join(", ")});
    }
    let w = &std::mem::take(&mut shelf.answer);
    let value = ${this.pick(def.returnType, answer!.type, "w")};
    ${own(worker.returnType)} { ${fields[0]}: value, ${fields[1]}: shelf.cells() }
}
`;
    }).join("");
  }

  /** The type that the functions use. Ask for it after them. */
  rust(): string {
    return `
struct Place { number: usize, from: u32, log2: u32, back: fn(&[u32], &[u32]) -> ${rust(this.block)} }

/// The blocks of the program, and where those that the GPU sees are in its heap.
struct Shelf { cells: Vec<${rust(this.block)}>, heap: Vec<u32>, places: Vec<Place>, answer: Vec<u32> }

impl Shelf {
    fn new(list: kernel::${this.cells.shortName}) -> Self {
        Shelf { cells: list.into_vec(), heap: Vec::new(), places: Vec::new(), answer: Vec::new() }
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
            self.cells[p.number] = (p.back)(&self.heap[p.from as usize..p.from as usize + (1 << p.log2)], &self.heap);
        }
        true
    }

    fn cells(&mut self) -> kernel::${this.cells.shortName} {
        kernel::${this.cells.shortName}::Flat(std::mem::take(&mut self.cells))
    }
}
${[...this.arrays.values()].map((adt) => this.onShelf(adt)).join("")}${[...this.codecs.values()].join("")}`;
  }
}
