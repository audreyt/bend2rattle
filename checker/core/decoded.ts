// not Bend: b2r's TypeScript proof generator prepares terms for Bend to check.
/**
 * The arguments that the table decodes in the right side of an equation. For `K.f(e)` the
 * specification gives `K.f(dec(enc(e)))`, and a proof has to rewrite `e` there.
 */
export interface Slot {
  bend: string;
  antt: string;
}

/** What a call has to have at each place: this very text, an argument that the table decodes, or anything (null). */
export type Callee = (string | Slot | null)[];

interface DecodedArgument extends Slot {
  from: number;
  to: number;
  /** Variables of the enclosing lambdas that the argument uses. */
  bound: string[];
}

const squeeze = (s: string) => s.replace(/\s+/g, "");
const isArrow = (s: string, i: number) => s[i] === ">" && (s[i - 1] === "-" || s[i - 1] === "=");

/** The index after the string literal that starts at `i`. */
function skipString(s: string, i: number): number {
  for (let j = i + 1; j < s.length; j++) {
    if (s[j] === "\\") j++;
    else if (s[j] === '"') return j + 1;
  }
  return s.length;
}

/** Fixed template arguments come from the instance, not the enclosing proof.
 * A lambda inside one can bind the same name as a pattern outside it. */
function* templateRanges(text: string): Generator<[number, number]> {
  let depth = 0;
  let start = 0;
  for (let i = 0; i < text.length; i++) {
    if (text[i] === '"') {
      i = skipString(text, i) - 1;
    } else if (text[i] === "(" && (depth || text[i - 1] === "~")) {
      if (depth === 0) start = i - 1;
      depth++;
    } else if (text[i] === ")" && depth > 0) {
      depth--;
      if (depth === 0) yield [start, i + 1];
    }
  }
}

export function insideTilde(text: string, offset: number): boolean {
  if (!text.includes("~(")) return false;
  for (const [start, end] of templateRanges(text)) {
    if (offset < start) return false;
    if (offset < end) return true;
  }
  return false;
}

type Binder = { readonly name: string; readonly type: string; readonly erased: boolean };

/** A back_* law is called positionally. Give its variables a separate namespace
 * in mean_* cases, where names such as run, trans and d_<function> are in scope.
 * A nested case extends its parent's telescope, so use the same prefix throughout. */
export function caseBinders(laws: string) {
  let prefix = "case_arg_";
  while (laws.includes(prefix)) prefix += "_";
  return (params: readonly Binder[], claim: string) => {
    const names = new Map<string, string>();
    // Keep literals, qualified names, constructors and closed template arguments intact.
    const rename = (text: string) => text.replace(/"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*'|[\w.]+/g,
      (word: string, at: number) => {
        const local = names.get(word);
        return local && text[at + word.length] !== "{" && !insideTilde(text, at) ? local : word;
      });
    const binders = params.map((p, i) => {
      const name = `${prefix}${i}`;
      const type = rename(p.type);
      names.set(p.name, name);
      return { ...p, name, type };
    });
    return { binders, equation: rename(claim) };
  };
}

export function substVar(text: string, name: string, rep: string): string {
  const esc = name.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const variable = new RegExp(`\\b${esc}\\b(?!\\{)`, "g");
  if (!text.includes("~(")) return text.replace(variable, rep);
  let result = "";
  let from = 0;
  for (const [start, end] of templateRanges(text)) {
    result += text.slice(from, start).replace(variable, rep) + text.slice(start, end);
    from = end;
  }
  return result + text.slice(from).replace(variable, rep);
}

/** The arguments of the call whose bracket opens at `open`, as ranges. */
function argumentRanges(s: string, open: number): [number, number][] {
  const out: [number, number][] = [];
  let depth = 0;
  let from = open + 1;
  for (let i = open; i < s.length;) {
    const c = s[i]!;
    if (c === '"') { i = skipString(s, i); continue; }
    if ("({[<".includes(c)) depth++;
    else if (")}]>".includes(c) && !isArrow(s, i)) {
      if (--depth === 0) {
        if (s.slice(from, i).trim()) out.push([from, i]);
        return out;
      }
    } else if (c === "," && depth === 1) {
      out.push([from, i]);
      from = i + 1;
    }
    i++;
  }
  return out;
}

/** Width evidence from generated decoder cases, including one-line `open`
 * arms. Only the pattern binds fields; a constructor in the body is not a
 * witness. A projection does not override a narrowing use in another case. */
export function wholeProjections(text: string, inline: ReadonlySet<string> = new Set()) {
  const cases = text.split(/\n(?= {4}case |def |law |type )/).filter(c => c.startsWith("    case "));
  return (head: string, field: number): boolean => {
    let projected = false;
    for (const c of cases) {
      const colon = c.indexOf(":");
      const start = c.indexOf(`${head}{`);
      if (start < 0 || start >= colon) continue;
      const pattern = c.slice(0, colon);
      const span = argumentRanges(pattern, start + head.length)[field];
      if (!span) return false;
      const name = pattern.slice(...span).trim().replace(/^\+/, "");
      const capture = inline.has(head) && pattern.startsWith("    case Ok{");
      if (name === "_" && !capture) continue;
      if (!/^[a-z]\w*$/.test(name) || c.includes(`from_nat(${name})`) || c.includes(`from_bin(${name})`)) return false;
      if (capture) {
        const open = /^: Some\{Open\{"(\w+)", \[(.*)\]\}\}$/.exec(c.slice(colon).split("\n", 1)[0]!);
        if (!open || `M_${open[1]}` !== head) return false;
        const payload = `[${open[2]}]`;
        const slot = argumentRanges(payload, 0)[field];
        if (!slot || payload.slice(...slot).trim() !== `Ok{Num{}, ${name}}`) return false;
        projected = true;
      } else if (!inline.has(head) && c.includes(`Ok{Num{}, ${name}}`, colon)) {
        projected = true;
      }
    }
    return projected;
  };
}

/** Each decoded argument, from left to right, and an outer one before the ones inside it. */
export function decodedArguments(text: string, callees: Map<string, Callee[]>, start = 0): DecodedArgument[] {
  const out: DecodedArgument[] = [];
  // One entry for each open bracket: the variables of the lambdas since its last comma.
  const scopes: string[][] = [[]];
  for (let i = 0; i < text.length;) {
    const c = text[i]!;
    if (c === '"') { i = skipString(text, i); continue; }
    const word = /^[A-Za-z_][\w.]*/.exec(text.slice(i, i + 200))?.[0];
    if (word) {
      const after = i + word.length;
      if (/^ =>/.test(text.slice(after, after + 3))) scopes.at(-1)!.push(word);
      // The text Step decoder also decodes the payload of Emit{...}.
      // Only scan this constructor when a proof explicitly supplies its slot.
      else if (i >= start && (text[after] === "(" || (word === "Emit" && text[after] === "{" && callees.has(word)))) {
        const ranges = argumentRanges(text, after);
        const texts = ranges.map(([a, b]) => squeeze(text.slice(a, b)));
        const shape = callees.get(word)?.find((want) => want.length === texts.length && want.every((w, k) => typeof w !== "string" || squeeze(w) === texts[k]));
        shape?.forEach((want, k) => {
          if (want === null || typeof want === "string") return;
          const [a, to] = ranges[k]!;
          const from = a + /^\s*/.exec(text.slice(a, to))![0].length;
          const used = text.slice(from, to).replace(/"(?:\\.|[^"\\])*"/g, '""');
          const bound = scopes.flat().filter((v) => new RegExp(`(?<![\\w.])${v}(?![\\w.])`).test(used));
          out.push({ ...want, from, to, bound });
        });
      }
      i = after;
      continue;
    }
    if ("({[<".includes(c)) scopes.push([]);
    else if (")}]>".includes(c) && !isArrow(text, i)) scopes.pop();
    else if (c === "," || c === ";") scopes[scopes.length - 1] = [];
    i++;
  }
  return out;
}
