// A value in a fixed number of 32-bit words, as a GPU sees it. gpu.ts has the same
// layout on its side: a tag, if there is more than one constructor, then the fields,
// then zeros up to the widest constructor. Arrays and recursive values live in a heap.
import { NAN_BITS } from "./f32.ts";
import { IMM_BIT, type Layout, type RecLayout } from "./gpu_layout.ts";
import type { IrAdt, IrAdtCtor, IrModule, IrType } from "./ir.ts";

export const FLAT = `
/// A value in a fixed number of words, as the GPU sees it. Arrays and recursive nodes go to the heap.
trait Flat: Sized {
    const WORDS: usize;
    /// False if the value does not fit.
    fn lay(&self, w: &mut Vec<u32>, heap: &mut Vec<u32>) -> bool;
    fn pick(w: &[u32], heap: &[u32]) -> Self;
}

const fn wider(a: usize, b: usize) -> usize { if a > b { a } else { b } }

impl Flat for u32 {
    const WORDS: usize = 1;
    fn lay(&self, w: &mut Vec<u32>, _: &mut Vec<u32>) -> bool { w.push(*self); true }
    fn pick(w: &[u32], _: &[u32]) -> Self { w[0] }
}

impl Flat for bool {
    const WORDS: usize = 1;
    fn lay(&self, w: &mut Vec<u32>, _: &mut Vec<u32>) -> bool { w.push(*self as u32); true }
    fn pick(w: &[u32], _: &[u32]) -> Self { w[0] != 0 }
}

impl Flat for u64 {
    const WORDS: usize = 2;
    fn lay(&self, w: &mut Vec<u32>, _: &mut Vec<u32>) -> bool { w.extend([*self as u32, (*self >> 32) as u32]); true }
    fn pick(w: &[u32], _: &[u32]) -> Self { (w[0] as u64) | ((w[1] as u64) << 32) }
}

impl Flat for f32 {
    const WORDS: usize = 1;
    fn lay(&self, w: &mut Vec<u32>, _: &mut Vec<u32>) -> bool { w.push(if self.is_nan() { ${NAN_BITS} } else { self.to_bits() }); true }
    fn pick(w: &[u32], _: &[u32]) -> Self { f32::from_bits(w[0]) }
}

impl<T: Flat> Flat for Box<T> {
    const WORDS: usize = T::WORDS;
    fn lay(&self, w: &mut Vec<u32>, heap: &mut Vec<u32>) -> bool { (**self).lay(w, heap) }
    fn pick(w: &[u32], heap: &[u32]) -> Self { Box::new(T::pick(w, heap)) }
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

/** Types referenced inside mod bang must not resolve to a local function called kernel. */
export const own = (t: IrType) => rust(t).replace("kernel::", "super::kernel::");

function flatArray(adt: IrAdt): string {
  return `
impl Flat for kernel::${adt.shortName} {
    const WORDS: usize = 2;
    fn lay(&self, w: &mut Vec<u32>, heap: &mut Vec<u32>) -> bool {
        let items: &[_] = match self { Self::Flat(items) => items.as_slice(), Self::${adt.ctors[0]!.shortName}(x) => std::slice::from_ref(x), _ => return false };
        let from = heap.len();
        if from >= ${IMM_BIT}usize || items.len() > ${IMM_BIT}usize - from { return false; }
        w.extend([from as u32, items.len().trailing_zeros()]);
        heap.resize(from + items.len(), 0);
        let mut slot = Vec::with_capacity(1);
        for (i, x) in items.iter().enumerate() {
            slot.clear();
            if !x.lay(&mut slot, heap) { return false; }
            heap[from + i] = slot[0];
        }
        true
    }
    fn pick(w: &[u32], heap: &[u32]) -> Self {
        let from = w[0] as usize;
        Self::Flat(heap[from..from + (1 << w[1])].iter().map(|x| Flat::pick(&[*x], heap)).collect())
    }
}
`;
}

/** Rust expression that extracts the constructor tag from a recursive handle `word` and `heap`. */
export function recTagExpr(shape: RecLayout, word: string, heap: string): string {
  if (shape.tagged) {
    return shape.hasNullary
      ? `if (${word} & ${IMM_BIT}u32) != 0 { ${word} & 0x7fffffff } else { ${heap}[${word} as usize] }`
      : `${heap}[${word} as usize]`;
  }
  const only = shape.onlyHeapCtor ?? 0;
  return shape.hasNullary ? `if (${word} & ${IMM_BIT}u32) != 0 { ${word} & 0x7fffffff } else { ${only} }` : `${only}u32`;
}

function shapeOf(adt: IrAdt, c: IrAdtCtor, values: readonly string[]): string {
  if (adt.kind === "struct") return `Self { ${c.fields.map((f, i) => `${f.rustName}: ${values[i]}`).join(", ")} }`;
  return values.length ? `Self::${c.shortName}(${values.join(", ")})` : `Self::${c.shortName}`;
}

/** Iterative heap lay/pick for a direct-recursive ADT, so deep lists and one-sided trees use O(1) stack. */
function flatDirectRecursive(adt: IrAdt, shape: RecLayout): string {
  const isSelf = (f: IrAdtCtor["fields"][number]) => f.type.kind === "Adt" && f.type.name === adt.shortName;
  const layArms = adt.ctors.map((c, i) => {
    const rc = shape.ctors[i]!;
    const pat = shapeOf(adt, c, c.fields.map((_, n) => `f${n}`));
    if (i === 0 && adt.given && adt.handle) return `                ${pat} => return false,`;
    if (rc.payload === 0) return `                ${pat} => ${(IMM_BIT | i) >>> 0}u32,`;
    const stores = c.fields.map((f, n) => {
      const { at, width } = rc.fields[n]!;
      if (isSelf(f)) return `stack.push((Some(ptr + ${at}), &**f${n})); `;
      if (width === 0) return `fw.clear(); if !f${n}.lay(&mut fw, heap) { return false; } `;
      return `fw.clear(); if !f${n}.lay(&mut fw, heap) { return false; } heap[ptr + ${at}..ptr + ${at + width}].copy_from_slice(&fw); `;
    }).join("");
    const tagStore = shape.tagged ? `heap[ptr] = ${i}; ` : "";
    return `                ${pat} => { let ptr = heap.len(); if ptr >= ${IMM_BIT}usize || ${rc.nodeWords}usize > ${IMM_BIT}usize - ptr { return false; } heap.resize(ptr + ${rc.nodeWords}, 0); ${tagStore}${stores}ptr as u32 }`;
  });
  const readArms = adt.ctors.map((c, i) => {
    const rc = shape.ctors[i]!;
    if (rc.payload === 0) return `                        ${i} => vals.push(${shapeOf(adt, c, c.fields.map(() => "Flat::pick(&[], heap)"))}),`;
    const selfIdxs = c.fields.flatMap((f, n) => (isSelf(f) ? [n] : []));
    if (selfIdxs.length === 0) {
      const picks = c.fields.map((_, n) => `Flat::pick(&heap[ptr + ${rc.fields[n]!.at}..], heap)`);
      return `                        ${i} => { let ptr = word as usize; vals.push(${shapeOf(adt, c, picks)}); }`;
    }
    const pushes = selfIdxs.map((n) => `steps.push(Step::Read(heap[ptr + ${rc.fields[n]!.at}])); `).join("");
    return `                        ${i} => { let ptr = word as usize; steps.push(Step::Build(${i}, ptr)); ${pushes}}`;
  });
  const buildArms = adt.ctors.flatMap((c, i) => {
    const rc = shape.ctors[i]!;
    if (rc.payload === 0 || !c.fields.some(isSelf)) return [];
    const pops = c.fields.flatMap((f, n) => (isSelf(f) ? [`let f${n} = Box::new(vals.pop().unwrap()); `] : [])).join("");
    const values = c.fields.map((f, n) => (isSelf(f) ? `f${n}` : `Flat::pick(&heap[ptr + ${rc.fields[n]!.at}..], heap)`));
    return [`                    ${i} => { ${pops}vals.push(${shapeOf(adt, c, values)}); }`];
  });
  return `
impl Flat for kernel::${adt.shortName} {
    const WORDS: usize = 1;
    fn lay(&self, w: &mut Vec<u32>, heap: &mut Vec<u32>) -> bool {
        let mut root = 0u32;
        let mut fw: Vec<u32> = Vec::new();
        let mut stack: Vec<(Option<usize>, &Self)> = vec![(None, self)];
        while let Some((dst, val)) = stack.pop() {
            let word = match val {
${layArms.join("\n")}
            };
            match dst { None => root = word, Some(at) => heap[at] = word }
        }
        w.push(root);
        true
    }
    fn pick(w: &[u32], heap: &[u32]) -> Self {
        enum Step { Read(u32), Build(u32, usize) }
        let mut steps: Vec<Step> = vec![Step::Read(w[0])];
        let mut vals: Vec<Self> = Vec::new();
        while let Some(step) = steps.pop() {
            match step {
                Step::Read(word) => {
                    let tag = ${recTagExpr(shape, "word", "heap")};
                    match tag {
${readArms.join("\n")}
                        _ => unreachable!(),
                    }
                }
                Step::Build(tag, ptr) => match tag {
${buildArms.join("\n")}
                    _ => unreachable!(),
                },
            }
        }
        vals.pop().unwrap()
    }
}
`;
}

/** Heap lay/pick for a mutually-recursive ADT. */
function flatMutualRecursive(adt: IrAdt, shape: RecLayout): string {
  const layArms = adt.ctors.map((c, i) => {
    const rc = shape.ctors[i]!;
    const pat = shapeOf(adt, c, c.fields.map((_, n) => `f${n}`));
    if (i === 0 && adt.given && adt.handle) return `            ${pat} => return false,`;
    if (rc.payload === 0) return `            ${pat} => ${(IMM_BIT | i) >>> 0}u32,`;
    const stores = c.fields.map((_, n) => {
      const { at, width } = rc.fields[n]!;
      if (width === 0) return `fw.clear(); if !f${n}.lay(&mut fw, heap) { return false; } `;
      return `fw.clear(); if !f${n}.lay(&mut fw, heap) { return false; } heap[ptr + ${at}..ptr + ${at + width}].copy_from_slice(&fw); `;
    }).join("");
    const tagStore = shape.tagged ? `heap[ptr] = ${i}; ` : "";
    return `            ${pat} => { let ptr = heap.len(); if ptr >= ${IMM_BIT}usize || ${rc.nodeWords}usize > ${IMM_BIT}usize - ptr { return false; } heap.resize(ptr + ${rc.nodeWords}, 0); ${tagStore}let mut fw: Vec<u32> = Vec::new(); ${stores}ptr as u32 }`;
  });
  const pickArms = adt.ctors.map((c, i) => {
    const rc = shape.ctors[i]!;
    if (rc.payload === 0) return `            ${i} => ${shapeOf(adt, c, c.fields.map(() => "Flat::pick(&[], heap)"))},`;
    const values = c.fields.map((_, n) => `Flat::pick(&heap[ptr + ${rc.fields[n]!.at}..], heap)`);
    return `            ${i} => { let ptr = word as usize; ${shapeOf(adt, c, values)} }`;
  });
  return `
impl Flat for kernel::${adt.shortName} {
    const WORDS: usize = 1;
    fn lay(&self, w: &mut Vec<u32>, heap: &mut Vec<u32>) -> bool {
        let word = match self {
${layArms.join("\n")}
        };
        w.push(word);
        true
    }
    fn pick(w: &[u32], heap: &[u32]) -> Self {
        let word = w[0];
        let tag = ${recTagExpr(shape, "word", "heap")};
        match tag {
${pickArms.join("\n")}
            _ => unreachable!(),
        }
    }
}
`;
}

export function flat(adt: IrAdt, ir: IrModule, layout: Layout): string {
  if (adt.fullName === "Array") return flatArray(adt);
  if (layout.isRecursive(adt.shortName)) {
    const shape = layout.rec(adt.shortName);
    return ir.trees?.cycles.has(adt.shortName) ? flatMutualRecursive(adt, shape) : flatDirectRecursive(adt, shape);
  }
  const tagged = adt.ctors.length > 1;
  const names = (c: IrAdtCtor) => c.fields.map((_, i) => `f${i}`);
  const width = (c: IrAdtCtor) => c.fields.map((f) => `<${rust(f.type)} as Flat>::WORDS`).join(" + ") || "0";
  const widest = adt.ctors.map(width).reduce((a, b) => `wider(${a}, ${b})`);
  const lays = adt.ctors.map((c, i) => i === 0 && adt.given && adt.handle
    ? `            ${shapeOf(adt, c, names(c))} => return false,`
    : `            ${shapeOf(adt, c, names(c))} => { ${tagged ? `w.push(${i}); ` : ""}${names(c).map((f) => `if !${f}.lay(w, heap) { return false; } `).join("")}}`);
  const picks = adt.ctors.map((c, i) => {
    const values = c.fields.map((_, n) => {
      const before = c.fields.slice(0, n).map((g) => `<${rust(g.type)} as Flat>::WORDS`);
      return `Flat::pick(&w[${[tagged ? "1" : "0", ...before].join(" + ")}..], heap)`;
    });
    return `            ${i === adt.ctors.length - 1 ? "_" : i} => ${shapeOf(adt, c, values)},`;
  });
  return `
impl Flat for kernel::${adt.shortName} {
    const WORDS: usize = ${tagged ? "1 + " : ""}${widest};
    fn lay(&self, w: &mut Vec<u32>, heap: &mut Vec<u32>) -> bool {
        let end = w.len() + Self::WORDS;
        match self {
${lays.join("\n")}
        }
        w.resize(end, 0);
        true
    }
    fn pick(w: &[u32], heap: &[u32]) -> Self {
        match ${tagged ? "w[0]" : "0"} {
${picks.join("\n")}
        }
    }
}
`;
}
