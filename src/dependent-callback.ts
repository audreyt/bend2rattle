import type { Boundary } from "./dependent.ts";
import type { IrType } from "./ir.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";

function abi(t: IrType): string {
  switch (t.kind) {
    case "Bool": return "bool";
    case "Nat": return "u64";
    case "List":
      if (t.inner.kind === "Bool" || t.inner.kind === "Nat") return `&[${abi(t.inner)}]`;
      break;
  }
  throw new Bend2RattleUnsupportedError("implementation", `cannot pass ${t.kind} across pointer boundary`);
}

// Refinement by observation: the external implementation cannot see an
// invalid input or release a result other than the checked kernel's answer.
export function checkedImplementation(boundary: Boundary) {
  const { def } = boundary;
  const type = def.returnType;
  if (type.kind !== "Maybe" || (type.inner.kind !== "Bool" && type.inner.kind !== "Nat")) {
    throw new Bend2RattleUnsupportedError(def.shortName, "expected a scalar implementation result");
  }
  const result = abi(type.inner);
  const domain = def.params.map(p => abi(p.type));
  const args = def.params.map(p => p.rustName).join(", ");
  const parameters = def.params.map((p, i) => `${p.rustName}: ${domain[i]}`);
  const entry = `checked_${def.rustName}`;
  const pointer = `fn(${domain.join(", ")}) -> ${result}`;
  const signature = [`implementation: ${pointer}`, ...parameters].join(", ");
  return {
    entry, pointer,
    content: `#![dialect(Rust)]
use crate::kernel;

#[unconfined]
pub fn ${entry}(${signature}) -> Option<${result}> {
    let expected = kernel::${def.rustName}(${args})?;
    let observed = implementation(${args});
    if observed == expected { Some(observed) } else { None }
}
`,
  };
}
