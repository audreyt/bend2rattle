export interface Change { fn: string; line: number; from: number; to: number; text: string; kind: string }

/** Each place in a specification where one number, truth value, operator, comparison or constructor can become another. */
export function possibleChanges(spec: string): Change[] {
  const lines = spec.split("\n");
  const siblings = new Map<string, string[]>();
  let data: string[] = [];
  for (const l of lines) {
    if (l.startsWith("pub data ")) data = [];
    const nullary = /^  (\w+) : (\w+)$/.exec(l);
    if (nullary) { data.push(nullary[1]!); siblings.set(nullary[1]!, data); }
  }
  const imports = lines.filter((l) => l.startsWith("from ")).join("\n");
  const imported = (operator: string) => imports.includes(`◌${operator.trim()}◌`);
  const operators: Record<string, string> = { " + ": " * ", " * ": " + ", " - ": " + ", " / ": " % ", " % ": " / ", " && ": " || ", " || ": " && " };
  const comparisons: Record<string, string> = { ltb: "leb", leb: "ltb", eqb: "leb", min: "max", max: "min" };
  const found: Change[] = [];
  let fn = "";
  lines.forEach((l, line) => {
    const head = /^(?:(?:abbrev|unfoldable) )?pub (\S+) : /.exec(l);
    if (head) { fn = head[1]!; return; }
    // These only serve the proof that a function ends, or repeat an equation.
    if (!fn || /-step$|-calls$|^b2r_(?:size|any)_|^str_(?:eq|is_empty)$/.test(fn) || !l.startsWith(`${fn} `)) return;
    const start = l.indexOf(" = ") + 3;
    if (start < 3) return;
    const inPattern = (at: number) => /^[^|[\]↦]*↦/.test(l.slice(at));
    const add = (m: RegExpMatchArray, text: string | undefined, kind: string) => {
      const from = start + m.index!;
      if (text !== undefined && text !== m[0] && !inPattern(from)) found.push({ fn, line, from, to: from + m[0].length, text, kind });
    };
    const body = l.slice(start);
    for (const m of body.matchAll(/(?<![\w.'-])\d+(?![\w'])/g)) add(m, String(BigInt(m[0]) + 1n), "number");
    for (const m of body.matchAll(/(?<![\w.'-])(?:true|false)(?![\w'])/g)) add(m, m[0] === "true" ? "false" : "true", "truth value");
    for (const m of body.matchAll(/ (?:\+|\*|-|\/|%|&&|\|\|) /g)) if (imported(operators[m[0]]!)) add(m, operators[m[0]], "operator");
    for (const m of body.matchAll(/(?<![\w.'-])(?:ltb|leb|eqb|min|max)(?![\w'-])/g)) add(m, comparisons[m[0]], "comparison");
    for (const m of body.matchAll(/(?<![\w.'-])[A-Z]\w*(?![\w'])/g)) add(m, siblings.get(m[0])?.find((s) => s !== m[0]), "constructor");
  });
  return found;
}

/** Up to `n` of them, no two of one kind in one function. The same seed gives the same choice. */
export function pickChanges(seed: string, all: Change[], n: number): Change[] {
  let state = Number(Bun.hash(seed) & 0xffffffffn) || 1;
  const next = (below: number) => { state = (Math.imul(state, 1664525) + 1013904223) >>> 0; return Math.floor((state / 2 ** 32) * below); };
  const picked: Change[] = [];
  const left = Map.groupBy(all, (c) => `${c.fn}\0${c.kind}`);
  while (picked.length < n && left.size) {
    const kinds = [...new Set([...left.keys()].map((k) => k.split("\0")[1]!))];
    const kind = kinds[next(kinds.length)]!;
    const keys = [...left.keys()].filter((k) => k.endsWith(`\0${kind}`));
    const key = keys[next(keys.length)]!;
    const group = left.get(key)!;
    picked.push(group[next(group.length)]!);
    left.delete(key);
  }
  return picked;
}

export function change(spec: string, c: Change): { spec: string; shown: string } {
  const lines = spec.split("\n");
  const l = lines[c.line]!;
  lines[c.line] = l.slice(0, c.from) + c.text + l.slice(c.to);
  return { spec: lines.join("\n"), shown: `${l.slice(Math.max(0, c.from - 50), c.from)}<<${l.slice(c.from, c.to)} => ${c.text}>>${l.slice(c.to, c.to + 40)}` };
}
