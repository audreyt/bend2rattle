// Print every law in one Rattle file, in the order and with the comments of
// LAWS.bend. Each law is a function without a body: its contract is the law.

export type LawStatement = {
  readonly name: string;
  readonly binders: readonly { readonly name: string; readonly type: string }[];
  readonly hypotheses: readonly string[];
  readonly conclusion: string;
};

type Term = string | { readonly open: "(" | "["; readonly items: readonly Term[] };

const WIDTH = 84;
const EQUALS = 3;
const LEVEL: Record<string, number> = { ",": 0, "→": 1, "⊎": 2, "×": 2, "≡": 3, "≢": 3, "&&": 4, "||": 4, "+": 4, "-": 4, "++": 4, "∷": 4 };
// These would change meaning, or clash with Rattle's prelude, without `specs.`.
const PRELUDE = new Set(["Bool", "List", "None", "Option", "Some", "cond", "eqb", "false", "leb", "length",
  "ltb", "max", "min", "not", "true"]);

function parse(text: string): Term[] {
  const stack: { open: "(" | "["; items: Term[] }[] = [{ open: "(", items: [] }];
  for (const token of text.match(/[()[\],]|[^\s()[\],]+/g) ?? []) {
    if (token === "(" || token === "[") {
      stack.push({ open: token, items: [] });
    } else if (token === ")" || token === "]") {
      const group = stack.pop()!;
      if (stack.length === 0 || (token === ")") !== (group.open === "(")) throw new Error("unbalanced law text");
      stack.at(-1)!.items.push(group);
    } else {
      stack.at(-1)!.items.push(token);
    }
  }
  if (stack.length !== 1) throw new Error("unbalanced law text");
  return stack[0]!.items;
}

const level = (t: Term | undefined) => (typeof t === "string" ? LEVEL[t] : undefined);
const binds = (items: readonly Term[]) =>
  items.some((t) => typeof t === "string" && /^(?:let|in|elim|λ.*|:|\||=)$/.test(t));

// The emitter puts parentheses around every operand. Remove those that hold
// one name, the whole text, a function call between operators, or an equation
// inside "or", "and" or "if".
function simplify(items: readonly Term[]): readonly Term[] {
  const inner = items.map((t): Term => (typeof t === "string" ? t : { open: t.open, items: simplify(t.items) }));
  if (inner.length === 1 && typeof inner[0] === "object" && inner[0].open === "(") return inner[0].items;
  return inner.map((t, i): Term => {
    if (typeof t === "string" || t.open === "[" || binds(t.items)) return t;
    if (t.items.length === 1) return t.items[0]!;
    const own = Math.min(...t.items.map((x) => level(x) ?? Infinity));
    const free = (n: Term | undefined) =>
      n === undefined || (level(n) !== undefined && (own === Infinity || (own === EQUALS && level(n)! < EQUALS)));
    return free(inner[i - 1]) && free(inner[i + 1]) ? { open: "(", items: [CALL, ...t.items] } : t;
  }).flatMap((t) => (typeof t === "object" && t.items[0] === CALL ? t.items.slice(1) : [t]));
}
const CALL = "\0call";

function flat(items: readonly Term[]): string {
  return items
    .map((t) => (typeof t === "string" ? t : t.open === "(" ? `(${flat(t.items)})` : t.items.length === 0 ? "[]" : `[ ${flat(t.items)} ]`))
    .join(" ")
    .replaceAll(" ,", ",");
}

function layout(items: readonly Term[], indent: string): string[] {
  const line = flat(items);
  if (indent.length + line.length <= WIDTH || binds(items)) return [indent + line];
  const ops = items.map(level).filter((n) => n !== undefined);
  if (ops.length === 0) {
    const [head, ...args] = items;
    return [...group(head!, indent), ...args.flatMap((a) => group(a, indent + "    "))];
  }
  const loosest = Math.min(...ops);
  const lines: string[] = [];
  let start = 0;
  for (let i = 0; i <= items.length; i++) {
    if (i < items.length && level(items[i]) !== loosest) continue;
    const part = layout(items.slice(start, i), indent);
    if (start > 0) part[0] = `${indent}${items[start - 1]} ${part[0]!.trimStart()}`;
    lines.push(...part);
    start = i + 1;
  }
  return lines;
}

function group(t: Term, indent: string): string[] {
  if (typeof t === "string" || indent.length + flat([t]).length <= WIDTH) return [indent + flat([t])];
  const [open, close] = t.open === "(" ? ["(", ")"] : ["[ ", " ]"];
  const lines = layout(t.items, indent + " ".repeat(open!.length));
  lines[0] = `${indent}${open}${lines[0]!.trimStart()}`;
  lines[lines.length - 1] += close;
  return lines;
}

function wrap(words: readonly string[], indent: string, separator: string): string[] {
  const lines: string[] = [];
  for (const word of words) {
    const last = lines.at(-1);
    if (last !== undefined && last.length + separator.length + word.length <= WIDTH) {
      lines[lines.length - 1] = last + separator + word;
    } else {
      if (last !== undefined) lines[lines.length - 1] = last + separator.trimEnd();
      lines.push(indent + word);
    }
  }
  return lines;
}

function binderGroups(binders: LawStatement["binders"]): string[] {
  const groups: { names: string[]; type: string }[] = [];
  for (const b of binders) {
    const last = groups.at(-1);
    if (last?.type === b.type) last.names.push(b.name);
    else groups.push({ names: [b.name], type: b.type });
  }
  return groups.map((g) => `(${g.names.join(" ")} : ${flat(simplify(parse(g.type)))})`);
}

function printLaw(law: LawStatement, short: (text: string) => string): string[] {
  const indent = "        ";
  const leads = (lines: string[]) => lines.map((line, i) => (i === lines.length - 1 ? `${line} →` : line));
  const hyp = (h: string): string[] => {
    const simplified = simplify(parse(short(h)));
    const items = simplified.includes("→") ? [{ open: "(" as const, items: simplified }] : simplified;
    return leads(layout(items, indent));
  };
  const premises = [
    ...leads(wrap(binderGroups(law.binders).map(short), indent, " → ")),
    ...law.hypotheses.flatMap(hyp),
  ];
  return [
    "#[total]",
    `pub fn ${law.name}()`,
    "    ensures {",
    ...premises,
    ...layout(simplify(parse(short(law.conclusion))), indent),
    "    }",
    "{}",
  ];
}

export function printLawsModule(
  crateName: string,
  laws: ReadonlyMap<string, LawStatement>,
  source: string,
  models: readonly string[],
  skippedLaws?: ReadonlyMap<string, string>,
): string {
  const reserved = new Set([...PRELUDE, ...[...laws.values()].flatMap((l) => l.binders.map((b) => b.name))]);
  const imported = new Set<string>();
  const short = (text: string) =>
    text.replace(/(?<![\w.])specs\.([^\s()[\],]+)/g, (whole, name: string) => {
      if (reserved.has(name)) return whole;
      imported.add(name);
      return name;
    });

  const body: string[] = [];
  // The checker reads one item up to its empty line. LAWS.bend need not have
  // any between two laws, or between a law and the comment of the next one.
  const endLaw = () => {
    if (body.at(-1) === "{}") body.push("");
  };
  const skippedHeader: string[] = [];
  const printed = new Set<string>();
  for (const line of source.split("\n")) {
    const [, word, name = ""] = /^(law|def)\s+([^\s:(]+)/.exec(line) ?? [];
    const law = printed.has(name) ? undefined : laws.get(name);
    if (law) {
      printed.add(name);
      endLaw();
      body.push(...printLaw(law, short));
    } else if (word === "law") {
      if (skippedLaws?.has(name)) {
        skippedHeader.push(`// Skipped Bend-only law ${name}: ${skippedLaws.get(name)!.replace(/\s+/g, " ")}`);
        while (body.at(-1)?.startsWith("//")) body.pop();
      } else {
        throw new Error(`law ${name} is not in the translated module`);
      }
    } else if (line.startsWith("#")) {
      endLaw();
      body.push(`//${line.slice(1)}`);
    } else if (line.trim() === "") {
      if (body.at(-1) !== "") body.push("");
    } else if (/^\S/.test(line) && !line.startsWith("import ")) {
      // A proof, or a function or type that the laws use. Its comment goes with it.
      while (body.at(-1)?.startsWith("//")) body.pop();
    }
    // An indented line belongs to the declaration above it.
  }
  const missing = [...laws.keys()].filter((name) => !printed.has(name));
  if (missing.length > 0) throw new Error(`laws without a header in the source: ${missing.join(", ")}`);

  const first = body.findIndex((line) => !line.startsWith("//"));
  const names = wrap([...imported].sort(), "        ", ", ");
  const code = body.filter((line) => !line.startsWith("//")).join("\n");
  const hasExists = /\([^()]+:\s*[^()]+\)\s*×/.test(code);
  const legend = [
    ["→", "`(x : T) →` means for every x of type T. Any other `p →` means if p."],
    ["≡", "`a ≡ b` means a equals b."],
    ["≢", "`a ≢ b` means a and b differ."],
    ["⊎", "`p ⊎ q` means p or q."],
    ["×", hasExists ? "`p × q` means p and q; `(x : T) × p` means there is an x of type T such that p." : "`p × q` means p and q."],
    ["⊥", "`⊥` means false (impossible)."],
    ["leb", "`leb a b` is true when a ≤ b."],
    ["ltb", "`ltb a b` is true when a < b."],
    ["eqb", "`eqb a b` is true when a equals b."],
  ].filter(([symbol]) => new RegExp(`(?:^|[\\s(])${symbol}(?:$|\\s)`, "m").test(code));
  const use = imported.size === 0 ? [] : ["ghost {", `    from Rattle.${crateName}.specs use`, ...names, "};", ""];
  return [
    "// Generated from LAWS.bend by bend2rattle. Edit that file, not this one.",
    ...(skippedHeader.length ? ["//", ...skippedHeader] : []),
    ...(first > 0 ? ["//", ...body.slice(0, first)] : []),
    "//", ...legend.map(([, meaning]) => `// ${meaning}`), "",
    ...models.map((line) => `ghost { ${line} };`), ...(models.length ? [""] : []), ...use,
    ...body.slice(first),
  ].join("\n").replace(/\n{3,}/g, "\n\n").trimEnd() + "\n";
}
