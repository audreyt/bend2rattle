// A value in a fixed number of 32-bit words, as a GPU sees it. gpu.ts has the same
// layout on its side: a tag, if there is more than one constructor, then the fields,
// then zeros up to the widest constructor. The items of an array are in a heap.
import type { IrAdt, IrAdtCtor, IrModule, IrType } from "./ir.ts";

export const FLAT = `
/// A value in a fixed number of words, as the GPU sees it. The items of an array go to the heap.
trait Flat: Sized {
    const WORDS: usize;
    /// False if the value does not fit.
    fn lay(self, w: &mut Vec<u32>, heap: &mut Vec<u32>) -> bool;
    fn pick(w: &[u32], heap: &[u32]) -> Self;
}

const fn wider(a: usize, b: usize) -> usize { if a > b { a } else { b } }

impl Flat for u32 {
    const WORDS: usize = 1;
    fn lay(self, w: &mut Vec<u32>, _: &mut Vec<u32>) -> bool { w.push(self); true }
    fn pick(w: &[u32], _: &[u32]) -> Self { w[0] }
}

impl Flat for bool {
    const WORDS: usize = 1;
    fn lay(self, w: &mut Vec<u32>, _: &mut Vec<u32>) -> bool { w.push(self as u32); true }
    fn pick(w: &[u32], _: &[u32]) -> Self { w[0] != 0 }
}

impl Flat for u64 {
    const WORDS: usize = 1;
    fn lay(self, w: &mut Vec<u32>, _: &mut Vec<u32>) -> bool { w.push(self as u32); self <= u32::MAX as u64 }
    fn pick(w: &[u32], _: &[u32]) -> Self { w[0] as u64 }
}

impl Flat for f32 {
    const WORDS: usize = 1;
    fn lay(self, w: &mut Vec<u32>, _: &mut Vec<u32>) -> bool { w.push(if self.is_nan() { 0x7fc00000 } else { self.to_bits() }); true }
    fn pick(w: &[u32], _: &[u32]) -> Self { f32::from_bits(w[0]) }
}
`;

/** Every type that these types hold, themselves included. */
export function reached(types: readonly IrType[], ir: IrModule): IrAdt[] {
  const found = new Set<string>();
  const visit = (type: IrType) => {
    if (type.kind !== "Adt" || found.has(type.name)) return;
    found.add(type.name);
    for (const c of ir.adtByName.get(type.name)?.ctors ?? []) for (const f of c.fields) visit(f.type);
  };
  types.forEach(visit);
  return ir.adts.filter((adt) => found.has(adt.shortName));
}

export const rust = (type: IrType): string => {
  switch (type.kind) {
    case "Bool": return "bool";
    case "Nat": return "u64";
    case "U32": case "Char": return "u32";
    case "F32": return "f32";
    case "Adt": return `kernel::${type.name}`;
    default: throw new Error(`${type.kind} is not a type of structural mode`);
  }
};

function flatArray(adt: IrAdt): string {
  return `
impl Flat for kernel::${adt.shortName} {
    const WORDS: usize = 2;
    fn lay(self, w: &mut Vec<u32>, heap: &mut Vec<u32>) -> bool {
        let items = match self { Self::Flat(items) => items, Self::${adt.ctors[0]!.shortName}(x) => vec![x], _ => return false };
        w.extend([heap.len() as u32, items.len().trailing_zeros()]);
        let mut fits = true;
        for x in items { fits &= x.lay(heap, &mut Vec::new()); }
        fits
    }
    fn pick(w: &[u32], heap: &[u32]) -> Self {
        let from = w[0] as usize;
        Self::Flat(heap[from..from + (1 << w[1])].iter().map(|x| Flat::pick(&[*x], &[])).collect())
    }
}
`;
}

export function flat(adt: IrAdt): string {
  if (adt.fullName === "Array") return flatArray(adt);
  const tagged = adt.ctors.length > 1;
  const names = (c: IrAdtCtor) => c.fields.map((_, i) => `f${i}`);
  const shape = (c: IrAdtCtor, values: readonly string[]) => {
    if (adt.kind === "struct") return `Self { ${c.fields.map((f, i) => `${f.rustName}: ${values[i]}`).join(", ")} }`;
    return values.length ? `Self::${c.shortName}(${values.join(", ")})` : `Self::${c.shortName}`;
  };
  const width = (c: IrAdtCtor) => c.fields.map((f) => `<${rust(f.type)} as Flat>::WORDS`).join(" + ") || "0";
  const widest = adt.ctors.map(width).reduce((a, b) => `wider(${a}, ${b})`);
  const lays = adt.ctors.map((c, i) => `            ${shape(c, names(c))} => { ${tagged ? `w.push(${i}); ` : ""}${names(c).map((f) => `fits &= ${f}.lay(w, heap); `).join("")}}`);
  const picks = adt.ctors.map((c, i) => {
    const values = c.fields.map((f, n) => {
      const before = c.fields.slice(0, n).map((g) => `<${rust(g.type)} as Flat>::WORDS`);
      return `Flat::pick(&w[${[tagged ? "1" : "0", ...before].join(" + ")}..], heap)`;
    });
    return `            ${i === adt.ctors.length - 1 ? "_" : i} => ${shape(c, values)},`;
  });
  return `
impl Flat for kernel::${adt.shortName} {
    const WORDS: usize = ${tagged ? "1 + " : ""}${widest};
    fn lay(self, w: &mut Vec<u32>, heap: &mut Vec<u32>) -> bool {
        let end = w.len() + Self::WORDS;
        let mut fits = true;
        match self {
${lays.join("\n")}
        }
        w.resize(end, 0);
        fits
    }
    fn pick(w: &[u32], heap: &[u32]) -> Self {
        match ${tagged ? "w[0]" : "0"} {
${picks.join("\n")}
        }
    }
}
`;
}
