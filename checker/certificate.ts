import { decode, type FunctionBody } from "./expressions.ts";
import { reject, type Inventory } from "./source.ts";

export interface Target {
  readonly runtime: string;
  readonly specs: string;
}

function runtimeType(type: string, result = false): string {
  if (type === "Nat") return "u64";
  if (type === "Bool") return "bool";
  if (type === "String") return result ? "String" : "&str";
  return type.slice(2);
}

function specType(type: string): string {
  if (type === "Nat") return "ℕ";
  if (type === "String") return "List ℕ";
  return type.replace(/^K\./, "");
}

// Number projections by target order, never by manifest or supplied law order.
function bodies(runtime: string, source: Inventory): ReadonlyMap<string, FunctionBody> {
  const result = new Map<string, FunctionBody>();
  for (const block of runtime.split(/^#\[total\]\n/m).slice(1)) {
    const name = /^pub fn (\w+)\(/.exec(block)?.[1] ?? reject("malformed runtime header");
    const sig = source.signatures.get(name);
    if (!sig) continue; // Non-scalars and law witnesses are commitment-only.
    if (result.has(name)) reject(`duplicate scalar ${name}`);
    const parts = /^pub fn \w+\((.*)\) -> (\w+)\n((?:    (?:requires|ensures) .+\n)+)\{\n([\s\S]*)\n\}\n*$/.exec(block);
    if (!parts || parts[2] !== runtimeType(sig.result, true)) reject(`bad signature for ${name}`);
    const args = parts[1] ? parts[1].split(", ") : [];
    if (args.length !== sig.inputs.length) reject(`arity mismatch for ${name}`);
    const params = sig.inputs.map((type, i) => {
      const [param, actual, extra] = (args[i] ?? "").split(": ");
      if (!param || !/^[a-z_]\w*$/.test(param) || actual !== runtimeType(type) || extra !== undefined) {
        reject(`bad parameter ${i} of ${name}`);
      }
      return param;
    });
    if (new Set(params).size !== params.length) reject(`duplicate parameter of ${name}`);
    const refs = params.map((p, i) => `(${p}${sig.inputs[i] === "String" ? ".now" : ""})`);
    const eq = `    ensures def_eq { result ≡ specs.${name} ${refs.join(" ")} }`;
    const defs = parts[3]?.split("\n").filter(line => line.startsWith("    ensures def_eq "));
    if (defs?.length !== 1 || defs[0] !== eq) reject(`wrong def_eq for ${name}`);
    result.set(name, { ...sig, ir: `ir${result.size}`, params, body: parts[4] ?? reject("missing body") });
  }
  for (const name of source.signatures.keys()) {
    if (!result.has(name)) reject(`missing runtime scalar ${name}`);
  }
  return result;
}

function obligation(fn: FunctionBody, source: Inventory): string {
  const params = fn.inputs.map((_, i) => `p${i}`);
  const args = `(${params.join(", ")})`;
  const law = `check_${fn.ir}`;
  const lines = [`law ${law}:`];
  const split: string[] = [];
  let patterns = [""];
  for (const [i, type] of fn.inputs.entries()) {
    lines.push(`  for p${i}: ${type}`);
    const choices = source.variants.get(type);
    if (!choices) continue;
    if (patterns.length * choices.length > 256) reject("too many proof cases");
    split.push(`p${i}`);
    patterns = patterns.flatMap(p => choices.map(c => `${p} ${c}{}`));
  }
  lines.push(`  {K.${fn.name}${args} == ${fn.ir}${args} : ${fn.result}}`, "", `def ${law}${args}:`);
  if (split.length) {
    lines.push(`  match ${split.join(" ")}:`);
    for (const pattern of patterns) lines.push(`    case${pattern}:`, "      {==}");
  } else {
    lines.push("  {==}");
  }
  return lines.join("\n");
}

export function reconstruct(target: Target, source: Inventory) {
  const functions = bodies(target.runtime, source);
  const literals = new Map<string, string>();
  for (const [, name, bytes] of target.specs.matchAll(/^abbrev pub (lit_\w+) : List ℕ\n\1 = \[ ([\d, ]+) \]$/gm)) {
    if (!name || !bytes || literals.has(bytes)) reject("ambiguous AnTT literal");
    literals.set(bytes, name);
  }
  const blocks = target.specs.trimEnd().split("\n\n");
  const projections: string[] = [];
  const obligations: string[] = [];
  const checked: string[] = [];
  for (const fn of functions.values()) {
    const expr = decode(fn, { functions, literals, variants: source.variants });
    const signature = [...fn.inputs, fn.result].map(specType).join(" → ");
    const spec = `abbrev pub ${fn.target} : ${signature}\n${fn.target} ${fn.params.join(" ")} = ${expr.spec}`;
    const matches = blocks.filter(b => b.startsWith(`abbrev pub ${fn.target} : `));
    if (matches.length !== 1 || matches[0] !== spec) reject(`AnTT equation mismatch: ${fn.name}`);
    const inputs = fn.inputs.map((t, i) => `+p${i}: ${t}`).join(", ");
    projections.push(`def ${fn.ir}(${inputs}) -> ${fn.result}:\n  ${expr.bend}`);
    if (!fn.instance) {
      checked.push(fn.name);
      obligations.push(obligation(fn, source));
    }
  }
  const header = "import Base\nimport ./kernel.bend as K";
  const script = [header, ...projections, ...obligations].join("\n\n") + "\n";
  return { script, checked, projections: projections.length };
}
