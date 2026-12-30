// not Bend: b2r selects scalar ABI signatures and emits Rust for Wasm.
// The column ABI for uncurried scalar Wasm exports. The Rust loop calls the
// same kernel as the word codec, but does not encode or allocate per row.
import { MAX_SAFE_NAT, type IrDef, type IrModule, type IrType } from "./ir.ts";
import { mentions } from "./preconditions.ts";

const columns = {
  U32: { array: "Uint32Array", width: 4 },
  F32: { array: "Float32Array", width: 4 },
  Bool: { array: "Uint8Array", width: 1 },
  Nat: { array: "Float64Array", width: 8 },
} as const;

type Scalar = keyof typeof columns;

interface Candidate {
  readonly name: string;
  readonly def: IrDef;
  readonly params: readonly (IrType | null)[];
  readonly arity: number;
}

interface BatchRow {
  readonly name: string;
  readonly call: number;
  readonly rustName: string;
  readonly params: readonly Scalar[];
  readonly answer: Scalar;
}

function scalar(type: IrType | null): Scalar | undefined {
  switch (type?.kind) {
    case "U32": case "F32": case "Bool": case "Nat": return type.kind;
    default: return undefined;
  }
}

function rowRust({ call, rustName, params, answer }: BatchRow): string {
  const split = params.map((kind, i) => {
    const arg = `a${i}`;
    const { width } = columns[kind];
    return `        let (${arg}, data) = data.split_at_mut(rows * ${width});\n` +
      (kind === "Bool" ? "" : `        let (${arg}, _) = ${arg}.as_chunks::<${width}>();\n`);
  }).join("");
  const checks = params.map((kind, i) => {
    switch (kind) {
      case "Bool": return `        if a${i}.iter().any(|&b| b > 1) { return 1; }\n`;
      case "Nat": return `        if a${i}.iter().any(|&b| !valid_nat(f64::from_le_bytes(b))) { return 2; }\n`;
      case "U32": case "F32": return "";
    }
  }).join("");
  const args = params.map((kind, i) => {
    const cell = `a${i}[i]`;
    switch (kind) {
      case "U32": return `u32::from_le_bytes(${cell})`;
      case "F32": return `input_float(${cell})`;
      case "Bool": return `${cell} != 0`;
      case "Nat": return `f64::from_le_bytes(${cell}) as u64`;
    }
  }).join(", ");
  const value = {
    U32: "value.to_le_bytes()",
    F32: "value.to_le_bytes()",
    Bool: "u8::from(value)",
    Nat: "(value as f64).to_le_bytes()",
  }[answer];
  const { width } = columns[answer];
  return `
    fn call${call}(data: &mut [u8], rows: usize) -> u32 {
${split}${checks}        let out = &mut data[..rows * ${width}];
${answer === "Bool" ? "" : `        let (out, _) = out.as_chunks_mut::<${width}>();\n`}        for i in 0..rows {
            let value = kernel::${rustName}(${args});
${answer === "Nat" ? "            if value > MAX_NAT { return 3; }\n" : ""}            out[i] = ${value};
        }
        0
    }
`;
}

function batchRust(rows: readonly BatchRow[]): string {
  if (!rows.length) return "";
  return `
mod b2r_batch_abi {
    use super::kernel;
    use std::cell::RefCell;

    const MAX_NAT: u64 = ${MAX_SAFE_NAT};

    thread_local! {
        static DATA: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    }

    #[no_mangle]
    pub extern "C" fn b2r_batch_room(bytes: usize) -> usize {
        DATA.with_borrow_mut(|data| {
            data.resize(bytes, 0);
            data.as_mut_ptr() as usize
        })
    }

    #[no_mangle]
    pub extern "C" fn b2r_batch_call(call: u32, rows: usize) -> u32 {
        DATA.with_borrow_mut(|data| match call {
${rows.map(({ call }) => `            ${call} => call${call}(data, rows),\n`).join("")}            _ => unreachable!(),
        })
    }

    fn valid_nat(x: f64) -> bool {
        x >= 0.0 && x <= MAX_NAT as f64 && (x as u64) as f64 == x
    }

    fn input_float(bytes: [u8; 4]) -> f32 {
        let x = f32::from_le_bytes(bytes);
        // The stock host passes this same quiet NaN for every JS NaN.
        if x.is_nan() { f32::from_bits(0x7fc00000) } else { x }
    }
${rows.map(rowRust).join("")}}
`;
}

/** Shared CPU eligibility. Use each host's actual visible parameter slots. */
export function batchRows(functions: readonly Candidate[], ir: IrModule) {
  const bangs = ir.defs.some((def) => mentions(def.body, (e) => e.kind === "Call" && e.bang === true));
  const marked = bangs || ir.lostMarks?.length || ir.shared?.lostMarks?.length ||
    ir.shared?.defs.some((def) => mentions(def.body, (e) => e.kind === "Call" && e.bang === true));
  return marked ? [] : functions.flatMap<BatchRow>(({ name, def, params, arity }, call) => {
    if (!arity || arity !== params.length || params.length !== def.params.length) return [];
    const answer = scalar(def.returnType);
    const kinds = params.map(scalar);
    if (!answer || !kinds.every((kind) => kind !== undefined)) return [];
    return [{ name, call, rustName: def.rustName, params: kinds, answer }];
  });
}

/** Generate neither a batch handler nor a signature when the scalar call is not first-order. */
export function batchAbi(functions: readonly Candidate[], ir: IrModule, bangs: boolean) {
  const rows = bangs ? [] : batchRows(functions, ir);
  const signatures = rows.map(({ name, params, answer }) =>
    `  readonly ${JSON.stringify(name)}: (${params.map((p, i) => `a${i}: globalThis.${columns[p].array}`).join(", ")}) => globalThis.${columns[answer].array};\n`);
  return {
    enabled: rows.length > 0,
    names: rows.map(({ name }) => name),
    rust: batchRust(rows),
    metadata: JSON.stringify(rows.map(({ name, call, params, answer }) => ({ name, call, params, answer }))),
    declaration: `/** Apply a scalar kernel to equal-length columns. Bool columns contain 0 or 1. */\nexport declare const batch: {\n${signatures.join("")}};\n`,
  };
}
