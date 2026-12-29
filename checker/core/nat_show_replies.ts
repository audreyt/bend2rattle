// not Bend: b2r's untrusted proof planner identifies the resume signatures and captures.
import type { Catalog } from "../catalog.ts";
import type { DefAst } from "./spec_common.ts";

// Identify the client separately from the four Base functions. The caller's
// meaning proof still has to check the order of requests and saved values.
export function natShowReplies(c: Catalog, defs: ReadonlyMap<string, DefAst>) {
  const functions = [...c.functions.values()];
  const resume = (answer: string) => {
    const after = `After${answer}InNat`;
    const type = answer === "Nat" ? "ℕ" : answer;
    const entry = [...c.generated].find(([name, origin]) => origin === `resume.${after}` &&
      defs.get(name)?.sig.join() === `${after},${type},StepNat`);
    const tags = c.data.get(after);
    if (entry && tags) return { name: entry[0], tags };
  };
  if (functions.length === 5 && c.generated.size === 2 && !c.effects.size &&
      functions.some(f => f.def.types.join() === "Text,ℕ,StepNat" && !f.frame)) {
    const saved = (answer: string, count: number) => {
      const tags = resume(answer)?.tags;
      if (tags?.size !== 2) return false;
      const fields = [...tags.values()];
      return fields.every(fs => fs.every(t => t === "ℕ")) &&
        fields.some(fs => fs.length === 1) && fields.some(fs => fs.length === count);
    };
    if (saved("Nat", 2) && saved("Unit", 3)) return { kind: "replies" } as const;
    return;
  }

  if (functions.length !== 6 || c.generated.size !== 3 ||
      !functions.some(f => f.key.startsWith("K:") && !f.frame && f.result === "IO(Nat)" &&
        f.def.types.at(-1) === "StepNat" && f.def.types.includes("FnNatToText") && f.def.types.includes("FnTextToIOMaybeNat")) ||
      !functions.some(f => f.key === "Maybe.default" && f.callee === f.key && !f.prefix.length && !f.frame &&
        f.def.types.join() === "MaybeNat,ℕ,ℕ")) return;
  const print = resume("MaybeNat");
  if (print?.tags.size !== 1 || resume("Text")?.tags.size !== 1 || resume("Unit")?.tags.size !== 1) return;
  const [capture] = print.tags;
  if (capture && capture[1].join() === "ℕ") return { kind: "lookup", print: print.name, capture: capture[0] } as const;
}
