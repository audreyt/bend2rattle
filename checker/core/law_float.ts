import { F32_TYPE } from "./f32.ts";
import { FallbackReason } from "./spec_common.ts";
import type { Specs } from "../antt.ts";

// Interpret only the input slot of opaque Bool-valued operations. There
// is deliberately no isomorphism between the two sets of NaN payloads.
export function floatInput(spec: Specs, names: ReadonlySet<string>, types: ReadonlySet<string>) {
  if (!types.has(F32_TYPE) || spec.data.has(F32_TYPE)) throw new FallbackReason("expected a pinned Float binder");
  let used = false;
  for (const name of names) {
    const signature = spec.defs.get(name)?.types;
    if (!signature?.includes(F32_TYPE)) continue;
    if (signature.at(-1) !== "Bool") throw new FallbackReason("Float inputs require a Bool result");
    used = true;
  }
  if (!used) throw new FallbackReason("no Bool operation on a Float input");
  return { code: "F32Input", antt: F32_TYPE, bend: "F32", el: "F32", realEl: "F32", kind: "input" } as const;
}

export function floatInputProofs(module: boolean, inline: boolean): string[] {
  const claims = [
    'El(real_ops(), F32Input{}) == F32 : Type',
    'ty_name(F32Input{}) == "b2r_float.Float" : String',
    'rt_type_of("b2r_float.Float") == F32Input{} : Ty',
    'bend_type_of("F32") == F32Input{} : Ty',
    'float_spec_import(spec_parts()) == True{} : Bool',
  ];
  if (module) claims.push("float_law_import(laws_rt()) == True{} : Bool");
  if (inline) claims.push("float_kernel_import(kernel()) == True{} : Bool");
  return claims.map((claim, i) => `def input_f32_${i}() -> {${claim}}:\n  {==}\n`);
}
