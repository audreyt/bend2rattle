// The calls that Bend marks with `!`, in the WebAssembly crate. Each asks the host
// first, which can answer from a GPU. If it does not, the call runs here.
import type { IrDef, IrModule, IrType } from "./ir.ts";
import { childField } from "./recursive.ts";
import { FLAT, flat, reached, rust } from "./wasm_flat.ts";
import { Shelf } from "./wasm_shelf.ts";

const HOST = `
/// What the host does for a call that Bend marks with \`!\`.
#[link(wasm_import_module = "b2r")]
unsafe extern "C" {
    /// Whether it wants to see the arguments of this kernel at all.
    safe fn wants(kernel: u32) -> u32;
    /// Give it the arguments and the items of their arrays. It answers with the number of words that it
    /// left in WORDS, or -1 to have the call run here. It can also throw, and call again from the start.
    safe fn bang(kernel: u32, args: *const u32, args_words: usize, heap: *const u32, heap_words: usize) -> i32;
    /// The arguments do not fit the layout of the GPU, so the call runs here.
    safe fn unfit(kernel: u32);
}
`;

const ASK = `
fn ask<T: Flat>(kernel: u32, lay: impl FnOnce(&mut Vec<u32>, &mut Vec<u32>) -> bool) -> Option<T> {
    if wants(kernel) == 0 { return None; }
    let (mut args, mut heap) = (Vec::new(), Vec::new());
    if !lay(&mut args, &mut heap) {
        unfit(kernel);
        return None;
    }
    let length = bang(kernel, args.as_ptr(), args.len(), heap.as_ptr(), heap.len());
    if length < 0 { return None; }
    let words = WORDS.take();
    assert!(words.len() == length as usize && words.len() >= T::WORDS);
    let (answer, items) = words.split_at(T::WORDS);
    Some(T::pick(answer, items))
}
`;

export interface BangTarget {
  /** The function after `!`, with the signature that Bend has. */
  readonly def: IrDef;
  /** In a program that shares arrays, what the kernel calls instead. */
  readonly worker?: IrDef | undefined;
  /** Whether a GPU can run it. If not, the host is only told that the call happened. */
  readonly able: boolean;
}

/** The Rust for these calls. The kernel has `crate::bang::NAME` where Bend has `NAME!`, and a target is known by its place here. */
export function bangRust(ir: IrModule, targets: readonly BangTarget[]): string {
  if (!targets.length) return "";
  const able = targets.filter((t) => t.able);
  const adts = reached(able.flatMap(({ def }) => [def.returnType, ...def.params.map((p) => p.type)]), ir);
  for (const adt of adts) {
    if (adt.fullName !== "Array" && adt.ctors.some((c) => c.fields.some((f) => childField(adt, f, ir.trees)))) {
      throw new Error(`${adt.shortName} is recursive and has no fixed size`);
    }
  }
  const own = (t: IrType) => rust(t).replace("kernel::", "super::kernel::");
  const signature = (d: IrDef) => `pub fn ${d.rustName}(${d.params.map((p, i) => `a${i}: ${own(p.type)}`).join(", ")}) -> ${own(d.returnType)}`;
  const here = (d: IrDef) => `super::kernel::${d.rustName}(${d.params.map((_, i) => `a${i}`).join(", ")})`;
  const calls = targets.map(({ def, worker, able: runs }, kernel) => {
    if (!runs) return `\n${signature(worker ?? def)} {\n    super::wants(${kernel});\n    ${here(worker ?? def)}\n}\n`;
    if (worker) return "";
    const lays = def.params.map((_, i) => `a${i}.clone().lay(w, heap)`).join(" & ") || "true";
    return `\n${signature(def)} {\n    if let Some(answer) = super::ask(${kernel}, |w, heap| ${lays}) { return answer; }\n    ${here(def)}\n}\n`;
  });
  const shared = targets.flatMap(({ def, worker, able: runs }, kernel) => (runs && worker ? [{ def, worker, kernel }] : []));
  let shelf = "";
  if (shared.length) {
    const blocks = new Shelf(ir, shared);
    calls.push(blocks.calls(shared, shared.map((t) => t.kernel)));
    shelf = blocks.rust();
  }
  const code = able.length ? `${FLAT}${ASK}${adts.map(flat).join("")}${shelf}` : "";
  return `${HOST}${code}\npub mod bang {\n${able.length ? "    use super::Flat as _;\n" : ""}${calls.join("")}}\n`;
}
