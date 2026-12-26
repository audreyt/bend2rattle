// Direct Wasm parameters and results for the scalar subset of the wire ABI.
import type { IrDef, IrType } from "./ir.ts";

const ABI = { Bool: "u32", U32: "u32", F32: "f32", Nat: "u64" } as const;
type Scalar = keyof typeof ABI;

function scalar(type: IrType): type is { kind: Scalar } {
  return Object.hasOwn(ABI, type.kind);
}

export function scalarRust(def: IrDef, call: number): string | undefined {
  if (!scalar(def.returnType)) return;
  const params: string[] = [];
  const args: string[] = [];
  for (const { type } of def.params) {
    if (!scalar(type)) return;
    const name = `a${params.length}`;
    params.push(`${name}: ${ABI[type.kind]}`);
    switch (type.kind) {
      case "Bool": args.push(`${name} != 0`); break;
      // JS-to-Wasm may carry a NaN payload. The wire always gives the kernel this NaN.
      case "F32": args.push(`if ${name}.is_nan() { f32::from_bits(0x7fc0_0000) } else { ${name} }`); break;
      case "U32": case "Nat": args.push(name); break;
    }
  }
  const invoke = `kernel::${def.rustName}(${args.join(", ")})`;
  const answer = def.returnType.kind === "Bool" ? `u32::from(${invoke})` : invoke;
  return `
#[no_mangle]
pub extern "C" fn b2r_scalar${call}(${params.join(", ")}) -> ${ABI[def.returnType.kind]} {
    ${answer}
}
`;
}
