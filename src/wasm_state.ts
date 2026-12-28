import type { IrDef, IrModule, IrType } from "./ir.ts";

interface Candidate {
  readonly name: string;
  readonly def: IrDef;
  readonly params: readonly (IrType | null)[];
  readonly arity: number;
}

/** A handle owns one instance. No address, pointer table or shared memory
 * crosses the boundary. The same Rust functions serve both APIs. */
export function stateAbi(exports: readonly Candidate[], ir: IrModule) {
  const plain = exports.map((f, call) => ({ ...f, call }))
    .filter(f => f.params.length === f.arity && f.params.every(p => p !== null));
  const stateTypes = new Set<string>();
  for (const { def, params } of plain) {
    const first = params[0];
    if (first?.kind !== "Adt" || def.returnType.kind !== "Adt" || first.name !== def.returnType.name) continue;
    const adt = ir.adtByName.get(first.name);
    if (adt && adt.fullName !== "String" && adt.fullName !== "Array" && ir.trees?.owned.has(first.name)) {
      stateTypes.add(first.name);
    }
  }
  const rust: string[] = [];
  const interfaces: string[] = [];
  const factories: string[] = [];
  const plan = [];
  for (const [index, type] of [...stateTypes].entries()) {
    const slot = `B2R_STATE_${index}`;
    const state = `b2r_State${index}`;
    const seeds = plain.filter(f => f.def.returnType.kind === "Adt" && f.def.returnType.name === type);
    const methods = plain.filter(f => f.params[0]?.kind === "Adt" && f.params[0].name === type);
    const fresh = `${slot}.with_borrow(|s| s.as_ref().unwrap().clone())`;
    rust.push(`
thread_local! {
    static ${slot}: RefCell<Option<kernel::${type}>> = const { RefCell::new(None) };
}
#[no_mangle]
pub extern "C" fn b2r_snapshot${index}() -> usize { call(|_| ${fresh}) }
`);
    for (const { name, call, def } of seeds) {
      const args = def.params.map(() => "Wire::get(&mut r)").join(", ");
      rust.push(`#[no_mangle]
pub extern "C" fn b2r_start${call}() {
    let mut r = WORDS.take().into_iter();
    ${slot}.set(Some(kernel::${def.rustName}(${args})));
}
`);
      const key = JSON.stringify(name);
      factories.push(`  readonly ${key}: (...args: Parameters<typeof b2r_module[${key}]>) => ${state};`);
    }
    const reads = [];
    const steps = [];
    for (const f of methods) {
      const { def, name, call } = f;
      const key = JSON.stringify(name);
      const fn = `typeof b2r_module[${key}]`;
      const signature = `    readonly ${key}: (...args: b2r_Tail<Parameters<${fn}>>) => `;
      const args = def.params.slice(1).map(() => ", Wire::get(r)").join("");
      reads.push(`${signature}ReturnType<${fn}>;`);
      rust.push(`#[no_mangle]
pub extern "C" fn b2r_read${call}() -> usize {
    call(|r| kernel::${def.rustName}(${fresh}${args}))
}
`);
      if (seeds.includes(f)) {
        steps.push(`${signature}void;`);
        rust.push(`#[no_mangle]
pub extern "C" fn b2r_step${call}() {
    let r = &mut WORDS.take().into_iter();
    ${slot}.set(Some(kernel::${def.rustName}(${slot}.take().unwrap()${args})));
}
`);
      }
    }
    plan.push({ index, seeds: seeds.map(f => f.name), methods: methods.map(f => f.name) });
    interfaces.push(`interface ${state} {
  readonly read: {
${reads.join("\n")}
  };
  readonly step: {
${steps.join("\n")}
  };
  snapshot(): ${type};
  close(): void;
}`);
  }
  const declaration = plan.length ? `
type b2r_Tail<A> = A extends [unknown, ...infer Rest] ? Rest : never;
${interfaces.join("\n")}
export declare const retain: {
${factories.join("\n")}
};
` : "";
  return { rust: rust.join(""), declaration, plan };
}
