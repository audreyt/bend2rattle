// Prepare generated specs/Lib.antt and proofs/Lib.antt for standalone AnTT checking.

export interface StrippedProofs {
  readonly text: string;
  readonly lawDeclNames: readonly string[];
  readonly goalToLaw: ReadonlyMap<string, string>;
}

export interface PublicSpecNames {
  readonly plain: readonly string[];
  readonly unfoldable: readonly string[];
}

/**
 * Extract every public type, constructor and definition name from `specs/Lib.antt`
 * so alias shim libraries can re-export them with identical types and unfoldability.
 */
export function extractPublicNames(specText: string): PublicSpecNames {
  const plain: string[] = [];
  const unfoldable: string[] = [];
  const seen = new Set<string>();
  const add = (list: string[], name: string) => {
    if (!seen.has(name)) {
      seen.add(name);
      list.push(name);
    }
  };
  let dataIndent = -1;
  for (const line of specText.split("\n")) {
    const trimmed = line.trim();
    if (trimmed === "" || trimmed.startsWith("--")) {
      if (trimmed === "") dataIndent = -1;
      continue;
    }
    const indent = line.length - line.trimStart().length;
    if (dataIndent >= 0) {
      if (indent > dataIndent) {
        const cm = /^([A-Za-z0-9_'-]+)\s*:/.exec(trimmed);
        if (cm) add(plain, cm[1]!);
        continue;
      }
      dataIndent = -1;
    }
    const dm = /^(?:unfoldable\s+|abbrev\s+)?pub\s+data\s+([A-Za-z0-9_'-]+)\b/.exec(trimmed);
    if (dm) {
      add(plain, dm[1]!);
      dataIndent = indent;
      continue;
    }
    const unf = /^unfoldable\s+pub\s+([A-Za-z0-9_'-]+)\s*(?:\{[^}]*\}\s*)?:/.exec(trimmed);
    if (unf) {
      add(unfoldable, unf[1]!);
      continue;
    }
    const pub = /^(?:abbrev\s+)?pub\s+([A-Za-z0-9_'-]+)\s*(?:\{[^}]*\}\s*)?:/.exec(trimmed);
    if (pub) add(plain, pub[1]!);
  }
  return { plain, unfoldable };
}

/**
 * Strip Rattle's `ThisTarget` / `mod proofs` / `crate.needs` wrappers from `proofs/Lib.antt`,
 * keeping all `law-*` declarations, `default_tactic`, float helpers and any user edits verbatim.
 */
export function stripProofsForAnTT(
  proofsText: string,
  crateName: string,
  specsModule = "specs",
): StrippedProofs {
  const out: string[] = [];
  const lawDeclNames: string[] = [];
  const goalToLaw = new Map<string, string>();
  let skipNeedsGoal: string | undefined;
  const specsUse = `use Rattle.${crateName}.specs as specs`;
  const needsUse = `use Rattle.${crateName}.crate.needs as needs`;

  for (const line of proofsText.split("\n")) {
    if (line.startsWith("from RattleGenerated.Prelude use ThisTarget")) continue;
    if (line.startsWith("mod proofs ")) continue;
    if (line.trim() === needsUse || line.includes(".crate.needs as needs")) continue;
    const nm = /^pub\s+([A-Za-z0-9_'-]+)(?:\s+\{[^}]*\})?\s*:\s*needs\./.exec(line);
    if (nm) {
      skipNeedsGoal = nm[1]!;
      continue;
    }
    if (skipNeedsGoal) {
      if (line.trim() === "") {
        skipNeedsGoal = undefined;
      } else {
        const ref = /\b(law-[A-Za-z0-9_'-]+)\b/.exec(line);
        if (ref) goalToLaw.set(skipNeedsGoal, ref[1]!);
      }
      continue;
    }
    const rewritten = line.trim() === specsUse
      ? `use ${specsModule} as specs`
      : line.replace(/use Rattle\.[A-Za-z0-9_]+\.specs as specs\b/, `use ${specsModule} as specs`);
    const lm = /^((?:unfoldable\s+|abbrev\s+)?)(pub\s+)?(law-[A-Za-z0-9_'-]+)\s*:/.exec(rewritten);
    if (lm) {
      lawDeclNames.push(lm[3]!);
      out.push(lm[2] ? rewritten : `${lm[1]!}pub ${rewritten.slice(lm[1]!.length)}`);
    } else {
      out.push(rewritten);
    }
  }

  return {
    text: `${out.join("\n").replace(/^\n+/, "").replace(/\n{3,}/g, "\n\n").trimEnd()}\n`,
    lawDeclNames,
    goalToLaw,
  };
}

/**
 * Extract the type signature (everything after `:`) for each top-level `law-*` declaration.
 */
export function extractLawSignatures(strippedText: string): Map<string, string> {
  const sigs = new Map<string, string>();
  const lines = strippedText.split("\n");
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i]!;
    const m = /^(?:(?:unfoldable|abbrev|pub)\s+)*(law-[A-Za-z0-9_'-]+)\s*:(.*)$/.exec(line);
    if (!m) continue;
    const name = m[1]!;
    const parts = [m[2]!.trim()];
    for (let j = i + 1; j < lines.length; j++) {
      const next = lines[j]!;
      if (next.trim() === "" || !/^\s/.test(next)) break;
      const t = next.trim();
      if (t.startsWith("unfolding ") || t.startsWith("where")) break;
      parts.push(t);
    }
    sigs.set(name, parts.filter(Boolean).join(" "));
  }
  return sigs;
}

/**
 * Parse leading explicit `(x : T)` / `(x y : T)` binder names from an AnTT type signature.
 * Stops at the first parenthesized expression without a top-level `:` (e.g. `(true ≡ false)`).
 */
export function parseLeadingBinderNames(sig: string): string[] {
  const names: string[] = [];
  let i = 0;
  const skipWs = () => {
    while (i < sig.length && /\s/.test(sig[i]!)) i++;
  };
  for (;;) {
    skipWs();
    if (sig[i] !== "(") break;
    let depth = 0;
    let colonPos = -1;
    let end = -1;
    for (let j = i; j < sig.length; j++) {
      const ch = sig[j]!;
      if (ch === "(") depth++;
      else if (ch === ")") {
        depth--;
        if (depth === 0) {
          end = j;
          break;
        }
      } else if (ch === ":" && depth === 1 && colonPos === -1) {
        colonPos = j;
      }
    }
    if (end === -1 || colonPos === -1) break;
    const lhs = sig.slice(i + 1, colonPos).trim();
    const parts = lhs.split(/\s+/).filter(Boolean);
    if (parts.length === 0 || !parts.every((p) => /^[A-Za-z_][A-Za-z0-9_'-]*$/.test(p))) break;
    names.push(...parts);
    i = end + 1;
    skipWs();
    if (sig[i] === "→") i++;
    else if (sig.startsWith("->", i)) i += 2;
  }
  return names;
}

interface DeclBlock {
  readonly declName?: string;
  readonly lines: string[];
}

function splitBlocks(text: string): DeclBlock[] {
  const blocks: DeclBlock[] = [];
  let cur: string[] = [];
  const flush = () => {
    while (cur.length > 0 && cur[cur.length - 1] === "") cur.pop();
    if (cur.length === 0) return;
    const sig = cur.find((l) => /^(?:(?:pub|abbrev|unfoldable|axiom)\s+)*[A-Za-z0-9_'-]+\s*(?:\{[^}]*\}\s*)?:/.test(l));
    const m = sig ? /^(?:(?:pub|abbrev|unfoldable|axiom)\s+)*([A-Za-z0-9_'-]+)\s*(?:\{[^}]*\}\s*)?:/.exec(sig) : null;
    blocks.push({ declName: m?.[1], lines: cur });
    cur = [];
  };
  for (const line of text.split("\n")) {
    if (line.trim() === "") {
      flush();
    } else {
      cur.push(line);
    }
  }
  flush();
  return blocks;
}

function stripNamesFromGrind(line: string, excluded: ReadonlySet<string>): string {
  const cleaned = line.replace(/grind\s*\(([^()]*)\)/g, (_whole, inner: string) => {
    const parts = inner
      .split(",")
      .map((p) => p.trim())
      .filter((p) => p.length > 0 && !excluded.has(p));
    return parts.length > 0 ? `grind (${parts.join(", ")})` : "grind";
  });
  // Collapse redundant adjacent/identical branches in `first_of (...)` after stripping.
  return cleaned.replace(/first_of\s*\(([^()]+(?:\([^()]*\)[^()]*)*)\)/g, (whole, inner: string) => {
    const items: string[] = [];
    let depth = 0;
    let start = 0;
    for (let i = 0; i <= inner.length; i++) {
      const ch = inner[i];
      if (ch === "(") depth++;
      else if (ch === ")") depth--;
      else if ((ch === "," && depth === 0) || i === inner.length) {
        const part = inner.slice(start, i).trim();
        if (part && !items.includes(part)) items.push(part);
        start = i + 1;
      }
    }
    if (items.length === 0) return whole;
    return items.length === 1 ? items[0]! : `first_of (${items.join(", ")})`;
  });
}

/**
 * Map a declaration name in proofs/Lib.antt to the owning `law-*` declaration, if any.
 * Private per-law helper declarations are named `b2r_law_<slug>__<tag>` and belong to `law-<slug>`.
 */
export function ownerLawOfDecl(declName: string | undefined): string | undefined {
  if (!declName) return undefined;
  if (declName.startsWith("law-")) return declName;
  const m = /^b2r_law_([A-Za-z0-9_'-]+)__/.exec(declName);
  return m ? `law-${m[1]}` : undefined;
}

/**
 * For every `law-*` declaration block (including its private `b2r_law_<slug>__*` helpers),
 * collect the set of other `law-*` declaration names it mentions (e.g. inside `grind (...)`).
 */
export function collectLawDependencies(strippedText: string): Map<string, Set<string>> {
  const blocks = splitBlocks(strippedText);
  const allLaws = new Set(blocks.map((b) => b.declName).filter((n): n is string => Boolean(n && n.startsWith("law-"))));
  const deps = new Map<string, Set<string>>();
  for (const lawName of allLaws) deps.set(lawName, new Set());
  for (const block of blocks) {
    const owner = ownerLawOfDecl(block.declName);
    if (!owner || !allLaws.has(owner)) continue;
    const found = deps.get(owner)!;
    const body = block.lines.join("\n");
    for (const m of body.matchAll(/\b(law-[A-Za-z0-9_'-]+)\b/g)) {
      const ref = m[1]!;
      if (ref !== owner && allLaws.has(ref)) found.add(ref);
    }
  }
  return deps;
}

/**
 * Build a standalone retry/cache AnTT module keeping all prelude blocks (imports, rulesets,
 * non-law helpers) plus only the `law-*` blocks (and their `b2r_law_<slug>__*` helpers) in
 * `keepLaws`, optionally importing already-proved laws from earlier cached modules and
 * stripping `stripGrind` names from `grind (...)` lists.
 */
export function buildLawSubsetModule(
  strippedText: string,
  opts: {
    readonly keepLaws: ReadonlySet<string>;
    readonly stripGrind: ReadonlySet<string>;
    readonly imports?: readonly { readonly mod: string; readonly names: readonly string[] }[];
  },
): string {
  const importLines = (opts.imports ?? [])
    .filter((g) => g.names.length > 0)
    .map((g) => `from ${g.mod} use ${g.names.join(", ")}`);
  const kept: string[] = [];
  let importsInserted = importLines.length === 0;

  for (const block of splitBlocks(strippedText)) {
    const owner = ownerLawOfDecl(block.declName);
    if (owner && !opts.keepLaws.has(owner)) continue;
    if (!importsInserted && (owner || !block.lines.every((l) => /^(?:pub\s+)?(?:from|use)\s+/.test(l.trim())))) {
      kept.push(importLines.join("\n"));
      importsInserted = true;
    }
    if (owner && opts.stripGrind.size > 0) {
      const localExclude = opts.stripGrind.has(owner)
        ? new Set([...opts.stripGrind].filter((n) => n !== owner))
        : opts.stripGrind;
      kept.push(block.lines.map((l) => stripNamesFromGrind(l, localExclude)).join("\n"));
    } else {
      kept.push(block.lines.join("\n"));
    }
  }
  if (!importsInserted) kept.push(importLines.join("\n"));
  return `${kept.join("\n\n").trimEnd()}\n`;
}

/**
 * Build a retry module removing rejected `law-*` declarations (and their `b2r_law_<slug>__*`
 * helpers) and stripping their names from `grind (...)` lemma lists of the remaining laws,
 * breaking false `DependsOnUnadmitted` cascades.
 */
export function removeFailedLawsForRetry(
  strippedText: string,
  excluded: ReadonlySet<string>,
): string {
  const kept: string[] = [];
  for (const block of splitBlocks(strippedText)) {
    const owner = ownerLawOfDecl(block.declName);
    if (block.declName && (excluded.has(block.declName) || (owner && excluded.has(owner)))) continue;
    kept.push(block.lines.map((l) => stripNamesFromGrind(l, excluded)).join("\n"));
  }
  return `${kept.join("\n\n").trimEnd()}\n`;
}
