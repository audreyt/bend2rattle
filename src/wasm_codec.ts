// The Rust side of the edge in wasm-host.js: read arguments from 32-bit words,
// call the kernel, and write the answer. There is no unsafe code in it.
import type { IrAdt, IrAdtCtor, IrDef, IrModule } from "./ir.ts";
import { childField } from "./recursive.ts";

const HEAD = `// The edge between the kernel and wasm-host.js. Written by bend2rattle; do not edit.
#![allow(warnings)]
mod kernel;

use std::cell::RefCell;

type Words = std::vec::IntoIter<u32>;

thread_local! {
    /// The arguments before a call, and the answer after it.
    static WORDS: RefCell<Vec<u32>> = const { RefCell::new(Vec::new()) };
}

#[no_mangle]
pub extern "C" fn b2r_room(words: usize) -> *mut u32 {
    WORDS.with_borrow_mut(|w| {
        *w = vec![0; words];
        w.as_mut_ptr()
    })
}

#[no_mangle]
pub extern "C" fn b2r_answer() -> *const u32 {
    WORDS.with_borrow(|w| w.as_ptr())
}

fn call<T: Wire>(f: impl FnOnce(&mut Words) -> T) -> usize {
    let answer = f(&mut WORDS.take().into_iter());
    let mut words = Vec::new();
    answer.put(&mut words);
    let length = words.len();
    WORDS.set(words);
    length
}

trait Wire: Sized {
    fn get(r: &mut Words) -> Self;
    fn put(self, w: &mut Vec<u32>);
}

impl Wire for u32 {
    fn get(r: &mut Words) -> Self { r.next().unwrap() }
    fn put(self, w: &mut Vec<u32>) { w.push(self) }
}

impl Wire for bool {
    fn get(r: &mut Words) -> Self { u32::get(r) != 0 }
    fn put(self, w: &mut Vec<u32>) { w.push(self as u32) }
}

impl Wire for u64 {
    fn get(r: &mut Words) -> Self {
        let low = u32::get(r) as u64;
        low | (u32::get(r) as u64) << 32
    }
    fn put(self, w: &mut Vec<u32>) { w.extend([self as u32, (self >> 32) as u32]) }
}

impl Wire for f32 {
    fn get(r: &mut Words) -> Self { f32::from_bits(u32::get(r)) }
    fn put(self, w: &mut Vec<u32>) { w.push(self.to_bits()) }
}

impl<T: Wire> Wire for Box<T> {
    fn get(r: &mut Words) -> Self { Box::new(T::get(r)) }
    fn put(self, w: &mut Vec<u32>) { (*self).put(w) }
}
`;

/** Whether the last field of a constructor is a value of the same type, which makes it a link of a chain. */
export function isLink(adt: IrAdt, ctor: IrAdtCtor): boolean {
  const last = ctor.fields.at(-1);
  return last?.type.kind === "Adt" && last.type.name === adt.shortName;
}

function wire(adt: IrAdt, ir: IrModule, shared: boolean): string {
  const tagged = adt.ctors.length > 1;
  const tag = (i: number) => (tagged ? `w.push(${i}); ` : "");
  const pattern = (c: IrAdtCtor) => {
    if (adt.kind === "struct") return `Self { ${c.fields.map((f, i) => `${f.rustName}: f${i}`).join(", ")} }`;
    return c.fields.length ? `Self::${c.shortName}(${c.fields.map((_, i) => `f${i}`).join(", ")})` : `Self::${c.shortName}`;
  };
  const read = (c: IrAdtCtor, link: boolean) => {
    const edge = shared ? "::std::rc::Rc" : "Box";
    const values = c.fields.map((_, i) => (link && i === c.fields.length - 1 ? `${edge}::new(x)` : "Wire::get(r)"));
    if (adt.kind === "struct") return `Self { ${c.fields.map((f, i) => `${f.rustName}: ${values[i]}`).join(", ")} }`;
    return values.length ? `Self::${c.shortName}(${values.join(", ")})` : `Self::${c.shortName}`;
  };
  // A match on the tag, for the constructors that are links or for the others.
  const readers = (links: boolean) => {
    const arms = adt.ctors.flatMap((c, i) => (isLink(adt, c) === links ? [`${i} => ${read(c, links)},`] : []));
    return `match ${tagged ? "u32::get(r)" : "0"} { ${arms.join(" ")} _ => unreachable!() }`;
  };
  const chain = adt.ctors.some((c) => isLink(adt, c));
  const writers = adt.ctors.map((c, i) => {
    const link = isLink(adt, c);
    const puts = c.fields.slice(0, link ? -1 : undefined).map((_, n) => `f${n}.put(w); `).join("");
    const tail = `f${c.fields.length - 1}`;
    const next = shared ? `::std::rc::Rc::unwrap_or_clone(${tail})` : `*${tail}`;
    return `            ${pattern(c)} => { ${tag(i)}${puts}${link ? next : "return;"} }`;
  });
  for (const c of adt.ctors) {
    const last = c.fields.at(-1);
    if (last && isLink(adt, c) && !childField(adt, last, ir.trees)) throw new Error(`${adt.shortName} holds itself without a box`);
  }
  return `
impl Wire for kernel::${adt.shortName} {
    fn get(r: &mut Words) -> Self {
${chain ? `        let links = u32::get(r);
        let mut x = ${readers(false)};
        for _ in 0..links { x = ${readers(true)}; }
        x` : `        ${readers(false)}`}
    }
    fn put(self, w: &mut Vec<u32>) {
${chain ? `        let mut x = self;
        loop { x = match x {
${writers.join("\n")}
        } }` : `        match self {
${writers.join("\n")}
        }`}
    }
}
`;
}

/** The crate root: these functions, and the types that they take and return. */
export function wireRust(ir: IrModule, defs: readonly IrDef[], adts: readonly IrAdt[], shared: ReadonlySet<string>): string {
  const calls = defs.map((d, i) => `
#[no_mangle]
pub extern "C" fn b2r_call${i}() -> usize {
    call(|r| kernel::${d.rustName}(${d.params.map(() => "Wire::get(r)").join(", ")}))
}
`);
  const edge = shared.size ? `
impl<T: Wire + Clone> Wire for ::std::rc::Rc<T> {
    fn get(r: &mut Words) -> Self { Self::new(T::get(r)) }
    fn put(self, w: &mut Vec<u32>) { Self::unwrap_or_clone(self).put(w) }
}
` : "";
  return [HEAD, edge, ...adts.map((adt) => wire(adt, ir, shared.has(adt.shortName))), ...calls].join("");
}
