import { cpSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import type { Engine } from "../checker/book.ts";
import { links } from "../checker/contracts.ts";
import { roundtrip } from "../checker/roundtrip.ts";

// Match whole terms, not the first token (which might be a pattern).
function alter(body: string, result: string | undefined): [string, string] | undefined {
  if (body === "Map_new_Nat") return ["nonempty map", "(MLeafNat SNil 0)"];
  if (body === "Set_new") return ["nonempty set", "(MLeafUnit SNil MkUnit)"];
  if (body.includes("EmptyNever") && body.includes("NoneEmpty ↦ (EmitNat (n))")) {
    return ["reachable answer", body.replace("NoneEmpty ↦ (EmitNat (n))", "NoneEmpty ↦ (EmitNat (0))")];
  }
  if (/^\(cond \(x0\) \(x1\) \(x2\)\)$/.test(body)) return ["swap branches", "(cond (x0) (x2) (x1))"];
  if (result === "Cmp" && body.includes("(LT)") && body.includes("(GT)")) {
    return ["swap constructors", body.replace(/\((LT|GT)\)/g, (s) => s === "(LT)" ? "(GT)" : "(LT)")];
  }
  if (/^\(\(x0\) - \(x1\)\)$|^\(\(\(x0\) \+ 4294967296 - \(x1\)\) % 4294967296\)$/.test(body)) {
    return ["swap arguments", body.replace(/\bx[01]\b/g, (s) => s === "x0" ? "x1" : "x0")];
  }
  if (body.includes("(TupleNatBool (0) (false))")) {
    return ["pair field", body.replace("(TupleNatBool (0) (false))", "(TupleNatBool (0) (true))")];
  }
  if (body === "(not (x0))" || /^\(List_(?:take|drop)_Nat \(x0\) \(x1\)\)$/.test(body)) return ["drop call", "x0"];
  if (result === "bool") return ["result", `(not (${body}))`];
  if (result === "u64") return ["result", `((${body}) + 1)`];
  if (result === "u32") return ["result", `(((${body}) + 1) % 4294967296)`];
  const literal = /\b(true|false|\d+)\b(?!\s*↦)/;
  if (literal.test(body)) {
    return ["literal", body.replace(literal, (x) => x === "true" ? "false" : x === "false" ? "true" : x === "0" ? "1" : "0")];
  }
}

export async function challenge(
  engine: Engine,
  kernel: string,
  out: string,
  unread: number,
  runCheck: (kernel: string, out: string) => Promise<Awaited<ReturnType<typeof roundtrip>>> = (k, o) => roundtrip(engine, k, o),
) {
  const read = (name: string) => readFileSync(join(out, name), "utf8");
  const runtime = read("src/kernel.rt");
  const probe = links(read("bend2rattle.manifest.json"), runtime).rows.find((r) => r.bend_name === "probe");
  if (!probe) throw new TypeError("no exported probe");
  const { antt_name: name, rust_name: rust } = probe;
  const lines = read("specs/Lib.antt").split("\n");
  const rows = lines.map((s, i) => ({ s, i })).filter(({ s }) => s.startsWith(name + " ") && s.includes(" = "));
  const result = new RegExp(`pub fn ${rust}\\([^)]*\\) -> (\\w+)`).exec(runtime)?.[1];
  const literal = /\b(true|false|\d+)\b(?!\s*↦)/;
  const picked = rows.find(({ s }) => literal.test(s.slice(s.indexOf(" = ") + 3))) ?? rows[0];
  if (!picked) throw new TypeError("no probe equation");
  const { i } = picked;
  let stop = i + 1;
  while (stop < lines.length && /^\s+\S/.test(lines[stop]!)) stop++;
  const s = lines.slice(i, stop).join("\n");
  lines.splice(i, stop - i, s);
  const start = s.indexOf(" = ") + 3;
  const body = s.slice(start);
  const resume = lines.findIndex((l) => /^resume_.* = .*↦ \(Emit(?:Nat|U32) \(b2r_answer\)\) \]\)$/.test(l));
  const change = alter(body, result);
  let kind: string;
  if (resume >= 0 && /^\(IO\w+ \(After\w+\)\)$/.test(body)) {
    kind = "IO answer";
    lines[resume] = lines[resume]!.replace("(b2r_answer)", "(0)");
  } else if (change) {
    kind = change[0];
    lines[i] = s.slice(0, start) + change[1];
  } else if (/^lit_\w+$/.test(body) && lines.some((l) => l.startsWith(`${body} = `) && literal.test(l))) {
    kind = "pooled literal";
    const part = lines.findIndex((l) => l.startsWith(`${body} = `));
    lines[part] = lines[part]!.replace(literal, (x) => x === "0" ? "1" : "0");
  } else if (result?.startsWith("Step") && lines.some((l) => l.trim() === `Exit${result.slice(4)} : ℕ → ${result}`)) {
    kind = "step";
    lines[i] = s.slice(0, start) + `(Exit${result.slice(4)} (7))`;
  } else if (result && result !== "Unit" && lines.some((l) => new RegExp(`^  [a-zA-Z_]\\w* : ${result}$`).test(l) && !l.includes(`  ${body} :`))) {
    kind = "constructor";
    const ctor = lines.find((l) => new RegExp(`^  [a-zA-Z_]\\w* : ${result}$`).test(l) && !l.includes(`  ${body} :`))!;
    lines[i] = s.slice(0, start) + ctor.trim().split(" ")[0];
  } else {
    kind = "deleted clause";
    lines.splice(i, 1);
  }
  // The whole crate, so that a copy can only be refused for its specification.
  const crate = readdirSync(out).filter((f) => !["unchanged", "mutant", "omission", "roundtrip"].includes(f));
  async function check(folder: string, spec: string) {
    const changed = join(out, folder);
    for (const f of crate) cpSync(join(out, f), join(changed, f), { recursive: true });
    writeFileSync(join(changed, "specs/Lib.antt"), spec);
    return runCheck(kernel, changed);
  }
  // A copy without a change has to be read like the original. If not, a refusal below says nothing.
  const same = await check("unchanged", read("specs/Lib.antt"));
  if (same.unread.length !== unread) throw new Error(`the unchanged copy is refused: ${same.unread[0]?.name}: ${same.unread[0]?.reason}`);
  const report = await check("mutant", lines.join("\n"));
  const rejected = report.unread.length !== 0;
  // Changing a field nobody reads can preserve the result. Keep that
  // outcome and separately check a missing equation on the same input.
  if (!rejected && kind !== "deleted clause") {
    const original = read("specs/Lib.antt").split("\n");
    original.splice(i, stop - i);
    lines.splice(0, lines.length, ...original);
    const missing = await check("omission", lines.join("\n"));
    return { kind, rejected, omissionRejected: missing.unread.length !== 0 };
  }
  return { kind, rejected, reason: report.unread[0]?.reason.slice(0, 260) };
}
