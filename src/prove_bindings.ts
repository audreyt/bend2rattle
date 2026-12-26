import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import type { ProveOptions } from "./prove.ts";
import { isRecord } from "./prove_input.ts";
import { classifyDeclaration, reportHasAxiomsOrHoles, type AnTTReport, type TaintInfo } from "./prove_report.ts";
import type { ExpectedBendSource, ExpectedLawSpec } from "./prove_source.ts";
import { ownerLawOfDecl, type StrippedProofs } from "./prove_strip.ts";
import type { UserTheoremFile } from "./prove_theorems.ts";

type BoundLaw = {
  readonly law: ExpectedLawSpec;
  readonly client: UserTheoremFile;
  readonly theorem: string;
};

export function resolveBindings(
  options: ProveOptions,
  files: readonly UserTheoremFile[],
  source: ExpectedBendSource,
) {
  const paths = (options.proofs ?? []).map(path => resolve(path));
  const explicit = new Set(paths);
  if (explicit.size !== paths.length) throw new TypeError("Duplicate proof file in law bindings.");
  const modules = new Set(["lib"]);
  const clients = new Map<string, UserTheoremFile>();
  for (const client of files) {
    const key = client.moduleName.toLowerCase();
    if (modules.has(key) || clients.has(client.label)) {
      throw new TypeError(`Ambiguous binding file: ${client.label}`);
    }
    modules.add(key);
    clients.set(client.label, client);
  }

  const laws = new Map(source.laws.map(law => [law.displayName, law]));
  const byDecl = new Map<string, BoundLaw>();
  for (const row of options.bindings ?? []) {
    if (!isRecord(row)) throw new TypeError("Invalid law binding.");
    const { file, theorem, law } = row;
    const client = clients.get(file);
    if (!client || !explicit.has(client.path) || file !== `${client.moduleName}.antt` ||
        /^(?:con|prn|aux|nul|com[1-9]|lpt[1-9])\./i.test(file)) {
      throw new TypeError(`Expected an explicit, safe binding file: ${file}`);
    }
    // This is the only client-supplied token inserted into an AnTT expression.
    if (typeof theorem !== "string" || theorem === "_" || !/^[A-Za-z_][\w']*(?:-[\w']+)*$/.test(theorem)) {
      throw new TypeError(`Invalid binding theorem name: ${theorem}`);
    }
    const expected = laws.get(law);
    if (!expected || laws.size !== source.laws.length || byDecl.has(expected.declName)) {
      throw new TypeError(`Unknown or duplicate Bend law binding: ${law}`);
    }
    byDecl.set(expected.declName, { law: expected, client, theorem });
  }
  return {
    byDecl,
    apply(proofs: StrippedProofs, library: string): StrippedProofs {
      const names = new Set(proofs.lawDeclNames);
      if (names.size !== proofs.lawDeclNames.length ||
          source.laws.some(law => !names.delete(law.declName)) || names.size) {
        throw new TypeError("Law binding inventory does not match the fresh Bend source.");
      }
      return bindProofs(proofs, byDecl, library);
    },
  };
}

/** The law imports and the independent per-file reports must see the same bytes. */
export function stageTheorems(
  dir: string,
  project: { readonly name: string; readonly mounts: Readonly<Record<string, string>> },
  files: readonly UserTheoremFile[],
): void {
  mkdirSync(join(dir, "src"), { recursive: true });
  writeFileSync(join(dir, "antt-project.json"), JSON.stringify(project, null, 2));
  writeFileSync(join(dir, "src/Lib.antt"), files.map(f => `pub mod ${f.moduleName}`).join("\n") + "\n");
  for (const file of files) {
    writeFileSync(join(dir, `src/${file.moduleName}.antt`), readFileSync(file.path, "utf8"));
  }
}

function bindProofs(
  proofs: StrippedProofs,
  bindings: ReadonlyMap<string, BoundLaw>,
  library: string,
): StrippedProofs {
  const imports = new Set<string>();
  const pending = new Set(bindings.keys());
  const blocks = proofs.text.trimEnd().split("\n\n").flatMap(block => {
    const [header, ...body] = block.split("\n");
    const name = /^(?:pub )?([\w'-]+) : /.exec(header ?? "")?.[1];
    const binding = name && bindings.get(ownerLawOfDecl(name) ?? "");
    if (!binding) return [block];
    // The emitter separates declarations by blank lines. Never swallow another
    // declaration if a hand edit has removed the separator.
    if (!body.some(line => line.startsWith(`${name} `)) ||
        body.some(line => !line.startsWith(`${name} `) && !line.startsWith("unfolding ") && !line.startsWith("  "))) {
      throw new TypeError(`Malformed generated proof for binding ${binding.law.displayName}`);
    }
    if (name !== binding.law.declName) return []; // Private induction helpers of this law only.
    if (!pending.delete(name)) throw new TypeError(`Duplicate binding declaration: ${name}`);
    const alias = `${library}_${binding.client.moduleName}`;
    imports.add(`use ${library}.${binding.client.moduleName} as ${alias}`);
    // Keep the original declaration for the independent source check. Do not
    // carry over unfolding, tactics or premises from its proof. The kernel also
    // checks the qualified reference directly at the freshly emitted type.
    return [`${header}\n${name} = let witness : ${binding.law.sigType} = ${alias}.${binding.theorem} in witness`];
  });
  if (pending.size) throw new TypeError(`Missing generated declaration for binding: ${[...pending].join(", ")}`);
  return { ...proofs, text: `${[...imports].join("\n")}\n\n${blocks.join("\n\n")}\n` };
}

/** A re-export is not a declaration in the named client's own report. */
export function verifiedTheorem(
  binding: BoundLaw,
  reports: readonly { readonly file: UserTheoremFile; readonly report?: AnTTReport }[],
  tainted: ReadonlyMap<string, TaintInfo>,
): string | undefined {
  const report = reports.find(row => row.file === binding.client)?.report;
  if (!report?.module || report.stopped || report.verdict !== "accepted" || reportHasAxiomsOrHoles(report)) return;
  const matches = report.declarations.filter(decl => decl.name === binding.theorem);
  const [decl] = matches;
  if (matches.length !== 1 || decl?.kind !== "definition") return;
  if (classifyDeclaration(decl.name, report, decl, tainted, true, "theorem").status === "proved") {
    return `${report.module}.${decl.name}`;
  }
}
